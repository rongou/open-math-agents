import OMAReductions.R_Erdos699_erdos_699_R3_H2_R1
import Mathlib
import Mathlib.Data.Nat.Choose.Lucas

namespace BandCertificate

private theorem digit_dvd (n k p t : ℕ) (hp : p.Prime)
    (h : (n / p^t) % p < (k / p^t) % p) : p ∣ n.choose k := by
  have : Fact p.Prime := ⟨hp⟩
  induction t generalizing n k with
  | zero =>
    have he : (n % p).choose (k % p) = 0 := Nat.choose_eq_zero_of_lt (by simpa using h)
    have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
    rw [he, zero_mul] at hmod
    exact Nat.modEq_zero_iff_dvd.mp hmod
  | succ t ih =>
    have hd : p ∣ (n / p).choose (k / p) := ih (n / p) (k / p) (by
      simpa only [Nat.div_div_eq_div_mul, pow_succ', Nat.succ_eq_add_one] using h)
    have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
    exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd _)))

private theorem interval_digit (n j p r q : ℕ) (hp : 0 < p) (hr : 0 < r)
    (hl : (q*p + (n/r)%p + 1)*r ≤ j) (hu : j < (q*p + p)*r) :
    (n/r)%p < (j/r)%p := by
  have hL : q*p + (n/r)%p + 1 ≤ j/r := (Nat.le_div_iff_mul_le hr).2 hl
  have hU : j/r < q*p + p := (Nat.div_lt_iff_lt_mul hr).2 hu
  have hQ : j/r / p = q := by
    apply Nat.le_antisymm
    · have hlt : j/r / p < q+1 := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [Nat.add_mul] using hU)
      omega
    · exact (Nat.le_div_iff_mul_le hp).2 (by omega)
  have he := Nat.mod_add_div (j/r) p
  rw [hQ, mul_comm p q] at he
  omega

private theorem interval_dvd (n j p t q : ℕ) (hp : p.Prime)
    (hl : (q*p + (n/p^t)%p + 1)*p^t ≤ j) (hu : j < (q*p + p)*p^t) :
    p ∣ n.choose j :=
  digit_dvd n j p t hp (interval_digit n j p (p^t) q hp.pos (pow_pos hp.pos _) hl hu)

private theorem logCert (u a b c : ℕ) (hb : 0 < b) (hu : 1 ≤ u)
    (hpow : u ^ b ≤ 2 ^ a)
    (hc : a^2 * 6931471808^2 ≤ c * b^2 * 10000000000^2)
    {i : ℕ} (hi : 1 ≤ i) (hiu : i ≤ u) : Real.log i ^ 2 ≤ c := by
  have hiR : (1:ℝ) ≤ i := by exact_mod_cast hi
  have huR : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hm : Real.log i ≤ Real.log u := Real.log_le_log (by linarith) (by exact_mod_cast hiu)
  have hp := Real.log_le_log (show 0 < (u:ℝ)^b from pow_pos (by linarith) _) (show (u:ℝ)^b ≤ (2:ℝ)^a by exact_mod_cast hpow)
  rw [Real.log_pow, Real.log_pow] at hp
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have haR : (0:ℝ) ≤ a := by positivity
  have hl : 0 ≤ Real.log i := Real.log_nonneg hiR
  have hl2 : Real.log 2 ≤ (6931471808 / 10000000000 : ℝ) :=
    Real.log_two_lt_d9.le.trans (by norm_num)
  have hlim : (b:ℝ) * Real.log i ≤ (a:ℝ) * (6931471808 / 10000000000 : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hm hbR.le) (le_trans hp
      (mul_le_mul_of_nonneg_left hl2 haR))
  have hcR : (a:ℝ)^2 * 6931471808^2 ≤ (c:ℝ) * (b:ℝ)^2 * 10000000000^2 := by exact_mod_cast hc
  have hq := pow_le_pow_left₀ (mul_nonneg hbR.le hl) hlim 2
  rw [mul_pow, mul_pow, div_pow, ← mul_div_assoc] at hq
  have hScaled := (le_div_iff₀ (show (0:ℝ) < 10000000000^2 by norm_num)).mp hq
  have hFull : (b:ℝ)^2 * Real.log i^2 * 10000000000^2 ≤ (b:ℝ)^2 * (c:ℝ) * 10000000000^2 := by
    calc
      _ ≤ (a:ℝ)^2 * 6931471808^2 := by linarith only [hScaled]
      _ ≤ _ := by linarith only [hcR]
  exact (le_of_mul_le_mul_left ((le_of_mul_le_mul_right hFull (by norm_num))) (pow_pos hbR 2))

private def wheel630 : ℕ := 5995704383924438159901811144365907215231959178390270540460680330525969794909740203946160411475589657450801617900320087280171512867215820344269376348987707453210839709918285965073512143447199311652609277597308923699313787824145636619022237099670081750062553847453631084916844362193385335473664078459239410950579500526151850009928640889103991711421522729031118206367203285498022242986734182126820025075143803547679909852849531614116652582261513453272053180469122570173481779861771009278686826840808321355853276974283025602627785927194084164923637539641144726681141226132786932923851469264833660855732660881761093694969999440682143631711128751391697395510755829303508520093002922051841042375333513444733569211297955820272165101213697891436971175286562326949729076933752682010950583521749063259972739962486817747513964836389964312492555793175222399059941899449984332038770119592063237986827747173059789766763549901385690069413535750058647622915507314649414988497087603660877316255846716315318995185465400866104716248294665601678379200727812091208044196103284531359873748118246699939422059779836110885494574859473329643366254465993135134223574419561702771162464486406596412986497175186507505631237435292880988862274121035377382275531356427550979530956199707288920380523764367478798766000498308428843702368973894568524286112916743942748241920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem wheel630_eq : (630:ℕ).factorial = wheel630 := by decide +kernel

private def primeBool (n : ℕ) : Bool :=
  if n ≤ 630 then decide n.Prime
  else decide (n < 398161 ∧ n.Coprime wheel630)

private theorem primeBool_sound {n : ℕ} (h : primeBool n = true) : n.Prime := by
  unfold primeBool at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hn
    obtain ⟨hb,hg⟩ := of_decide_eq_true h
    by_contra hp
    have hs : n.minFac ≤ n.sqrt := Nat.le_sqrt.mpr (by simpa only [pow_two] using (Nat.minFac_sq_le_self (by omega) hp))
    have ht : n.sqrt < 631 := (Nat.sqrt_lt).mpr (by simpa using hb)
    have hm := Nat.minFac_prime (n := n) (by omega)
    have hd := Nat.dvd_factorial hm.pos (by omega : n.minFac ≤ 630)
    have hd' : n.minFac ∣ wheel630 := wheel630_eq ▸ hd
    exact hm.not_dvd_one (hg ▸ Nat.dvd_gcd (Nat.minFac_dvd n) hd')

private def gapOK (q finish : ℕ) : List ℕ → Bool
  | [] => decide (finish ≤ q)
  | p :: ps => (primeBool p && decide (q < p ∧ p ≤ q + 112)) && gapOK p finish ps

private theorem gapSound {q finish : ℕ} {chain : List ℕ} (h : gapOK q finish chain = true)
    {x : ℕ} (hlo : q ≤ x) (hhi : x < finish) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + 112 := by
  induction chain generalizing q with
  | nil =>
    have he : finish ≤ q := of_decide_eq_true h
    omega
  | cons p ps ih =>
    change ((primeBool p && decide (q < p ∧ p ≤ q + 112)) && gapOK p finish ps) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨hl,hr⟩
    obtain ⟨hp, hx⟩ := Bool.and_eq_true_iff.mp hl
    obtain ⟨_, hpu⟩ := of_decide_eq_true hx
    have hp := primeBool_sound hp
    by_cases hxp : x < p
    · exact ⟨p,hp,hxp,by omega⟩
    · exact ih hr (by omega)

private def answer (i n j : ℕ) : Prop :=
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

private structure Window where
  p : ℕ
  di : ℕ
  dj : ℕ
  qj : ℕ
  stopJ : ℕ

private def windowOK (i n j : ℕ) (w : Window) : Bool :=
  primeBool w.p && decide (i ≤ w.p ∧ (n/w.p^w.di)%w.p < (i/w.p^w.di)%w.p ∧
    (w.qj*w.p + (n/w.p^w.dj)%w.p + 1)*w.p^w.dj ≤ j ∧ j < w.stopJ ∧
    w.stopJ ≤ (w.qj*w.p + w.p)*w.p^w.dj)

private theorem windowSound {i n j x : ℕ} {w : Window} (hb : windowOK i n j w = true)
    (hlo : j ≤ x) (hhi : x < w.stopJ) : answer i n x := by
  unfold windowOK at hb
  obtain ⟨hp, hb⟩ := Bool.and_eq_true_iff.mp hb
  have hp := primeBool_sound hp
  obtain ⟨hi, hdi, hleft, _, hright⟩ := of_decide_eq_true hb
  exact ⟨w.p,hp,hi,Nat.dvd_gcd (digit_dvd n i w.p w.di hp hdi)
    (interval_dvd n x w.p w.dj w.qj hp (hleft.trans hlo) (hhi.trans_le hright))⟩

private def coverJ (i n j stop : ℕ) : List Window → Bool
  | [] => decide (stop ≤ j)
  | w :: ws => windowOK i n j w && coverJ i n w.stopJ stop ws

private theorem coverJSound {i n j stop : ℕ} {ws : List Window} (hb : coverJ i n j stop ws = true)
    {x : ℕ} (hlo : j ≤ x) (hhi : x < stop) : answer i n x := by
  induction ws generalizing j with
  | nil =>
    have he : stop ≤ j := of_decide_eq_true hb
    omega
  | cons w ws ih =>
    change (windowOK i n j w && coverJ i n w.stopJ stop ws) = true at hb
    rcases Bool.and_eq_true_iff.mp hb with ⟨hw,ht⟩
    by_cases h : x < w.stopJ
    · exact windowSound hw hlo h
    · exact ih ht (by omega)

private def coverN (i jBound n stop : ℕ) : List (List Window) → Bool
  | [] => decide (stop ≤ n)
  | ws :: rest => coverJ i n (i+1) (min jBound (n/2)+1) ws && coverN i jBound (n+1) stop rest

private theorem coverNSound {i jBound n stop : ℕ} {cs : List (List Window)}
    (hb : coverN i jBound n stop cs = true) {x j : ℕ} (hlo : n ≤ x) (hhi : x < stop)
    (hij : i < j) (hjn : j ≤ x/2) (hj : j ≤ jBound) : answer i x j := by
  induction cs generalizing n with
  | nil =>
    have he : stop ≤ n := of_decide_eq_true hb
    omega
  | cons w ws ih =>
    change (coverJ i n (i+1) (min jBound (n/2)+1) w && coverN i jBound (n+1) stop ws) = true at hb
    rcases Bool.and_eq_true_iff.mp hb with ⟨hw,ht⟩
    by_cases h : x = n
    · subst x
      exact coverJSound hw (by omega) (by omega)
    · exact ih ht (by omega)

private def seqOK (f : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => f start && seqOK f (start+1) k

private theorem seqSound {f : ℕ → Bool} {start k : ℕ} (h : seqOK f start k = true)
    {x : ℕ} (hl : start ≤ x) (hh : x < start + k) : f x = true := by
  induction k generalizing start with
  | zero => omega
  | succ k ih =>
    rw [seqOK, Bool.and_eq_true] at h
    by_cases hx : x = start
    · simpa only [hx] using h.1
    · exact ih h.2 (by omega) (by omega)

private def hardRange (nc : ℕ → ℕ) (q p i : ℕ) : ℕ × ℕ :=
  (max (q+i) (2*(i+1)), min p (nc i+1))

private def rowsOK (jc nc : ℕ → ℕ) (q p i : ℕ) : ℕ → List (List (List Window)) → Bool
  | 0, cs => cs.isEmpty
  | k+1, cs =>
    let (a,b) := hardRange nc q p i
    if b ≤ a then rowsOK jc nc q p (i+1) k cs
    else match cs with
    | [] => false
    | c :: rest => coverN i (jc i) a b c && rowsOK jc nc q p (i+1) k rest

private theorem rowsSound {jc nc : ℕ → ℕ} {q p i k : ℕ} {cs : List (List (List Window))}
    (hb : rowsOK jc nc q p i k cs = true) {a n j : ℕ}
    (hlo : i ≤ a) (hhi : a < i+k) (hn : (hardRange nc q p a).1 ≤ n)
    (hn' : n < (hardRange nc q p a).2) (haj : a < j) (hjn : j ≤ n/2) (hj : j ≤ jc a) : answer a n j := by
  induction k generalizing i cs with
  | zero => omega
  | succ k ih =>
    simp only [rowsOK] at hb
    split at hb
    next he =>
      by_cases ha : a = i
      · subst a
        omega
      · exact ih hb (by omega) (by omega)
    next he =>
      cases cs with
      | nil => simp at hb
      | cons c rest =>
        rw [Bool.and_eq_true] at hb
        by_cases ha : a = i
        · subst a
          exact coverNSound hb.1 hn hn' haj hjn hj
        · exact ih hb.2 (by omega) (by omega)

private structure BandStep where
  nextP : ℕ
  hard : List (List (List Window))

private def bandOK (jc nc pc : ℕ → ℕ) (q stop : ℕ) : List BandStep → Bool
  | [] => decide (stop ≤ q)
  | s :: ss =>
    let p := s.nextP
    let k := p-q-1
    (primeBool p && decide (q < p ∧ p ≤ q+72)) &&
      (if pc k ≤ q then s.hard.isEmpty else rowsOK jc nc q p 1 k s.hard) &&
      bandOK jc nc pc p stop ss

private theorem easyWindow {q i n j : ℕ} (hp : q.Prime) (hij : i < j) (hjn : j ≤ n/2)
    (hlo : q ≤ n) (hhi : n < q+i) : answer i n j := by
  have hjp : j < q := by omega
  exact ⟨q,hp,by omega,Nat.dvd_gcd (hp.dvd_choose (by omega) (by omega) hlo)
    (hp.dvd_choose hjp (by omega) hlo)⟩

private theorem bandSound {jc nc pc : ℕ → ℕ} {q stop : ℕ} {ss : List BandStep}
    (hpc : ∀ a k : ℕ, 1 ≤ a → a ≤ k → k ≤ 71 → nc a ≤ pc k)
    (hq : q.Prime) (hb : bandOK jc nc pc q stop ss = true)
    {i n j : ℕ} (hi : 1 ≤ i) (hlo : q ≤ n) (hhi : n < stop) (hn : n ≤ nc i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jc i) : answer i n j := by
  induction ss generalizing q with
  | nil =>
    have he : stop ≤ q := of_decide_eq_true hb
    omega
  | cons s ss ih =>
    simp only [bandOK, Bool.and_eq_true] at hb
    obtain ⟨⟨⟨hp, hs⟩, hc⟩, ht⟩ := hb
    have hp := primeBool_sound hp
    obtain ⟨hqp, hp72⟩ := of_decide_eq_true hs
    by_cases hnp : n < s.nextP
    · by_cases hwin : n < q+i
      · exact easyWindow hq hij hjn hlo hwin
      · have hk : i ≤ s.nextP-q-1 := by omega
        have hk' : s.nextP-q-1 ≤ 71 := by omega
        split at hc
        next hprune =>
          have hnc := hpc i _ hi hk hk'
          omega
        next _ =>
          apply rowsSound hc hi (by omega) _ _ hij hjn hj
          · unfold hardRange
            dsimp only
            omega
          · unfold hardRange
            dsimp only
            omega
    · exact ih hp ht (by omega)


private def nCap (i : ℕ) : ℕ := (if i ≤ 55 then (if i ≤ 27 then (if i ≤ 13 then (if i ≤ 6 then (if i ≤ 3 then (if i ≤ 1 then 6 else (if i ≤ 2 then 12 else 76)) else (if i ≤ 4 then 576 else (if i ≤ 5 then 289 else 1296))) else (if i ≤ 9 then (if i ≤ 7 then 692 else (if i ≤ 8 then 2304 else 1313)) else (if i ≤ 11 then (if i ≤ 10 then 919 else 723) else (if i ≤ 12 then 3061 else 2295)))) else (if i ≤ 20 then (if i ≤ 16 then (if i ≤ 14 then 4738 else (if i ≤ 15 then 3552 else 2840)) else (if i ≤ 18 then (if i ≤ 17 then 2378 else 4126) else (if i ≤ 19 then 3432 else 5738))) else (if i ≤ 23 then (if i ≤ 21 then 8616 else (if i ≤ 22 then 7244 else 6252)) else (if i ≤ 25 then (if i ≤ 24 then 9786 else 8410) else (if i ≤ 26 then 7374 else 6575))))) else (if i ≤ 41 then (if i ≤ 34 then (if i ≤ 30 then (if i ≤ 28 then 5946 else (if i ≤ 29 then 5441 else 7701)) else (if i ≤ 32 then (if i ≤ 31 then 7013 else 9794) else (if i ≤ 33 then 8885 else 11064))) else (if i ≤ 37 then (if i ≤ 35 then 10180 else (if i ≤ 36 then 9440 else 8815)) else (if i ≤ 39 then (if i ≤ 38 then 11716 else 10901) else (if i ≤ 40 then 10205 else 9605)))) else (if i ≤ 48 then (if i ≤ 44 then (if i ≤ 42 then 12439 else (if i ≤ 43 then 11673 else 15012)) else (if i ≤ 46 then (if i ≤ 45 then 14052 else 13217) else (if i ≤ 47 then 12486 else 15735))) else (if i ≤ 51 then (if i ≤ 49 then 14832 else (if i ≤ 50 then 14036 else 13331)) else (if i ≤ 53 then (if i ≤ 52 then 12704 else 12143) else (if i ≤ 54 then 14891 else 18102)))))) else (if i ≤ 83 then (if i ≤ 69 then (if i ≤ 62 then (if i ≤ 58 then (if i ≤ 56 then 17286 else (if i ≤ 57 then 16552 else 15889)) else (if i ≤ 60 then (if i ≤ 59 then 15287 else 18426) else (if i ≤ 61 then 17698 else 21258))) else (if i ≤ 65 then (if i ≤ 63 then 20385 else (if i ≤ 64 then 19592 else 18867)) else (if i ≤ 67 then (if i ≤ 66 then 18203 else 17594) else (if i ≤ 68 then 20781 else 20058)))) else (if i ≤ 76 then (if i ≤ 72 then (if i ≤ 70 then 19392 else (if i ≤ 71 then 18778 else 21992)) else (if i ≤ 74 then (if i ≤ 73 then 21269 else 24848) else (if i ≤ 75 then 31299 else 30241))) else (if i ≤ 79 then (if i ≤ 77 then 29261 else (if i ≤ 78 then 28353 else 27508)) else (if i ≤ 81 then (if i ≤ 80 then 31856 else 30875) else (if i ≤ 82 then 29962 else 29110))))) else (if i ≤ 97 then (if i ≤ 90 then (if i ≤ 86 then (if i ≤ 84 then 33496 else (if i ≤ 85 then 32512 else 31594)) else (if i ≤ 88 then (if i ≤ 87 then 30734 else 29929) else (if i ≤ 89 then 29173 else 33248))) else (if i ≤ 93 then (if i ≤ 91 then 32381 else (if i ≤ 92 then 31566 else 30799)) else (if i ≤ 95 then (if i ≤ 94 then 30077 else 29395) else (if i ≤ 96 then 28751 else 28143)))) else (if i ≤ 104 then (if i ≤ 100 then (if i ≤ 98 then 31712 else (if i ≤ 99 then 31017 else 30360)) else (if i ≤ 102 then (if i ≤ 101 then 29737 else 33368) else (if i ≤ 103 then 32660 else 36603))) else (if i ≤ 107 then (if i ≤ 105 then 35803 else (if i ≤ 106 then 35045 else 34325)) else (if i ≤ 109 then (if i ≤ 108 then 38322 else 37512) else (if i ≤ 110 then 41833 else 40924)))))))

private def pref (i : ℕ) : ℕ := (if i ≤ 35 then (if i ≤ 17 then (if i ≤ 8 then (if i ≤ 3 then (if i ≤ 1 then (if i ≤ 0 then 0 else 6) else (if i ≤ 2 then 12 else 76)) else (if i ≤ 5 then (if i ≤ 4 then 576 else 576) else (if i ≤ 6 then 1296 else (if i ≤ 7 then 1296 else 2304)))) else (if i ≤ 12 then (if i ≤ 10 then (if i ≤ 9 then 2304 else 2304) else (if i ≤ 11 then 2304 else 3061)) else (if i ≤ 14 then (if i ≤ 13 then 3061 else 4738) else (if i ≤ 15 then 4738 else (if i ≤ 16 then 4738 else 4738))))) else (if i ≤ 26 then (if i ≤ 21 then (if i ≤ 19 then (if i ≤ 18 then 4738 else 4738) else (if i ≤ 20 then 5738 else 8616)) else (if i ≤ 23 then (if i ≤ 22 then 8616 else 8616) else (if i ≤ 24 then 9786 else (if i ≤ 25 then 9786 else 9786)))) else (if i ≤ 30 then (if i ≤ 28 then (if i ≤ 27 then 9786 else 9786) else (if i ≤ 29 then 9786 else 9786)) else (if i ≤ 32 then (if i ≤ 31 then 9786 else 9794) else (if i ≤ 33 then 9794 else (if i ≤ 34 then 11064 else 11064)))))) else (if i ≤ 53 then (if i ≤ 44 then (if i ≤ 39 then (if i ≤ 37 then (if i ≤ 36 then 11064 else 11064) else (if i ≤ 38 then 11716 else 11716)) else (if i ≤ 41 then (if i ≤ 40 then 11716 else 11716) else (if i ≤ 42 then 12439 else (if i ≤ 43 then 12439 else 15012)))) else (if i ≤ 48 then (if i ≤ 46 then (if i ≤ 45 then 15012 else 15012) else (if i ≤ 47 then 15012 else 15735)) else (if i ≤ 50 then (if i ≤ 49 then 15735 else 15735) else (if i ≤ 51 then 15735 else (if i ≤ 52 then 15735 else 15735))))) else (if i ≤ 62 then (if i ≤ 57 then (if i ≤ 55 then (if i ≤ 54 then 15735 else 18102) else (if i ≤ 56 then 18102 else 18102)) else (if i ≤ 59 then (if i ≤ 58 then 18102 else 18102) else (if i ≤ 60 then 18426 else (if i ≤ 61 then 18426 else 21258)))) else (if i ≤ 66 then (if i ≤ 64 then (if i ≤ 63 then 21258 else 21258) else (if i ≤ 65 then 21258 else 21258)) else (if i ≤ 68 then (if i ≤ 67 then 21258 else 21258) else (if i ≤ 69 then 21258 else (if i ≤ 70 then 21258 else 21258)))))))

private def bandC (i : ℕ) : ℕ :=
  if i ≤ 11 then 6 else if i ≤ 20 then 9 else if i ≤ 33 then 13
  else if i ≤ 54 then 16 else if i ≤ 74 then 19 else 23

private def jCap (i : ℕ) : ℕ := i * bandC i

private theorem jCapSound {i j : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 111)
    (hj : (j:ℝ) ≤ i * max 6 (Real.log i^2)) : j ≤ jCap i := by
  have hC : (6:ℝ) ≤ bandC i := by unfold bandC; split_ifs <;> norm_num
  have hlog : Real.log i^2 ≤ bandC i := by
    unfold bandC
    split_ifs with h11 h20 h33 h54 h74
    · exact logCert 11 7 2 6 (by decide) (by decide) (by decide +kernel) (by decide +kernel) hi h11
    · exact logCert 20 134 31 9 (by decide) (by decide) (by decide +kernel) (by decide +kernel) hi h20
    · exact logCert 33 26 5 13 (by decide) (by decide) (by decide +kernel) (by decide +kernel) hi h33
    · exact logCert 54 75 13 16 (by decide) (by decide) (by decide +kernel) (by decide +kernel) hi h54
    · exact logCert 74 25 4 19 (by decide) (by decide) (by decide +kernel) (by decide +kernel) hi h74
    · exact logCert 111 34 5 23 (by decide) (by decide) (by decide +kernel) (by decide +kernel) hi hi'
  have hR : (j:ℝ) ≤ (i:ℝ) * (bandC i:ℝ) :=
    hj.trans (mul_le_mul_of_nonneg_left (max_le hC hlog) (by positivity))
  unfold jCap
  exact_mod_cast hR

private def prefOK (k : ℕ) : Bool := seqOK (fun i => decide (nCap i ≤ pref k)) 1 k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefixSound (i k : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) (hk : k ≤ 71) : nCap i ≤ pref k := by
  have hb : seqOK prefOK 1 71 = true := by decide +kernel
  have hc : prefOK k = true := seqSound hb (by omega) (by omega)
  exact of_decide_eq_true (seqSound hc hi (by omega))

private def capOK (i : ℕ) : Bool := decide
  (Nat.primeCounting' i ≤ i ∧ jCap i ^ i < (nCap i+1) ^ (i - Nat.primeCounting' i) ∧ nCap i < 41843)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem nCapSound {i n j : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 111) (hn : 0 < n)
    (hcount : n^i ≤ n^Nat.primeCounting' i * j^i) (hj : j ≤ jCap i) : n ≤ nCap i ∧ n < 41843 := by
  have hb : seqOK capOK 1 111 = true := by decide +kernel
  have hc : capOK i = true := seqSound hb hi (by omega)
  obtain ⟨ht,hq,hmax⟩ := of_decide_eq_true hc
  have he : n^i = n^Nat.primeCounting' i * n^(i - Nat.primeCounting' i) := by
    rw [← pow_add, Nat.add_sub_of_le ht]
  rw [he] at hcount
  have hu : n^(i - Nat.primeCounting' i) ≤ jCap i ^ i :=
    (Nat.le_of_mul_le_mul_left hcount (pow_pos hn _)).trans (Nat.pow_le_pow_left hj _)
  have hb' : n ≤ nCap i := by
    by_contra! hbig
    exact (not_le_of_gt hq) ((Nat.pow_le_pow_left (by omega : nCap i+1 ≤ n) _).trans hu)
  exact ⟨hb', hb'.trans_lt hmax⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk0 : ∀ x : ℕ, 3 ≤ x → x < 10181 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [113,223,331,443,547,659,769,881,991,1103,1213,1321,1433,1543,1637,1747,1847,1951,2063,2161,2273,2383,2477,2579,2689,2801,2909,3019,3121,3229,3331,3433,3541,3643,3739,3851,3947,4057,4159,4271,4373,4483,4591,4703,4813,4919,5023,5119,5231,5333,5443,5531,5641,5749,5861,5953,6053,6163,6271,6379,6491,6599,6709,6803,6911,7019,7129,7237,7349,7459,7561,7673,7759,7867,7963,8069,8179,8291,8389,8501,8609,8719,8831,8941,9049,9161,9257,9349,9461,9551,9661,9769,9871,9973,10079,10181]) (q := 3) (finish := 10181) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk96 : ∀ x : ℕ, 10181 ≤ x → x < 20341 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [10289,10399,10501,10613,10723,10831,10939,11047,11159,11261,11369,11471,11579,11689,11801,11909,12011,12119,12227,12329,12437,12547,12659,12763,12853,12959,13063,13171,13267,13367,13477,13577,13687,13799,13907,14011,14107,14207,14303,14411,14519,14629,14741,14851,14957,15061,15173,15277,15383,15493,15601,15683,15791,15901,16007,16111,16223,16333,16433,16529,16633,16741,16843,16943,17053,17159,17257,17359,17471,17581,17683,17791,17903,18013,18121,18233,18341,18451,18553,18661,18773,18869,18979,19087,19183,19289,19391,19501,19609,19717,19819,19927,20029,20129,20233,20341]) (q := 10181) (finish := 20341) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk192 : ∀ x : ℕ, 20341 ≤ x → x < 30509 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [20443,20551,20663,20773,20879,20983,21089,21193,21283,21391,21503,21613,21713,21821,21929,22039,22147,22259,22369,22481,22573,22679,22787,22877,22973,23081,23189,23297,23399,23509,23609,23719,23831,23929,24029,24137,24247,24359,24469,24571,24683,24793,24889,24989,25097,25189,25301,25411,25523,25633,25741,25849,25951,26053,26161,26267,26371,26479,26591,26701,26813,26921,27031,27143,27253,27361,27457,27551,27653,27763,27851,27961,28069,28181,28289,28393,28499,28607,28711,28817,28927,29033,29137,29243,29347,29453,29537,29641,29753,29863,29959,30071,30181,30293,30403,30509]) (q := 20341) (finish := 30509) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk288 : ∀ x : ℕ, 30509 ≤ x → x < 40499 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [30593,30703,30809,30911,31019,31123,31231,31337,31397,31489,31601,31699,31799,31907,32009,32119,32213,32323,32429,32537,32647,32749,32843,32941,33053,33161,33247,33359,33469,33581,33679,33791,33893,33997,34061,34171,34283,34381,34487,34591,34703,34807,34919,35027,35129,35227,35339,35449,35543,35617,35729,35839,35951,36061,36161,36269,36373,36479,36587,36697,36809,36919,37021,37123,37223,37321,37423,37529,37633,37717,37813,37907,38011,38119,38231,38333,38431,38543,38653,38749,38861,38971,39079,39191,39301,39409,39521,39631,39733,39841,39953,40063,40169,40277,40387,40499]) (q := 30509) (finish := 40499) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk384 : ∀ x : ℕ, 40499 ≤ x → x < 50599 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [40609,40709,40819,40927,41039,41149,41257,41357,41467,41579,41687,41777,41887,41999,42101,42209,42307,42409,42509,42611,42719,42829,42937,43049,43159,43271,43331,43441,43543,43651,43759,43867,43973,44071,44179,44281,44389,44501,44587,44699,44809,44917,45013,45121,45233,45343,45439,45541,45641,45751,45863,45971,46073,46183,46279,46381,46489,46601,46703,46811,46919,47017,47129,47237,47339,47441,47543,47653,47743,47843,47951,48049,48157,48259,48371,48481,48593,48679,48787,48889,48991,49103,49211,49307,49417,49529,49639,49747,49853,49957,50069,50177,50287,50387,50497,50599]) (q := 40499) (finish := 50599) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk480 : ∀ x : ℕ, 50599 ≤ x → x < 60539 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [50707,50789,50893,51001,51109,51217,51329,51439,51551,51659,51769,51871,51977,52081,52189,52301,52391,52501,52609,52721,52817,52919,53017,53129,53239,53327,53437,53549,53657,53759,53861,53959,54059,54167,54277,54377,54469,54581,54679,54787,54881,54983,55079,55171,55259,55351,55457,55547,55639,55733,55843,55949,56053,56149,56249,56359,56467,56569,56681,56783,56893,56999,57107,57203,57301,57413,57503,57601,57713,57809,57917,58027,58129,58237,58337,58441,58549,58661,58771,58831,58943,59053,59159,59263,59369,59473,59581,59693,59797,59887,59999,60107,60217,60317,60427,60539]) (q := 50599) (finish := 60539) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk576 : ∀ x : ℕ, 60539 ≤ x → x < 70459 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [60649,60761,60869,60961,61057,61169,61261,61363,61471,61583,61687,61781,61879,61991,62099,62207,62311,62423,62533,62639,62743,62851,62939,63031,63131,63241,63353,63463,63559,63671,63781,63863,63949,64037,64123,64231,64333,64439,64513,64621,64717,64817,64927,65033,65141,65239,65327,65437,65543,65651,65761,65867,65963,66071,66179,66271,66383,66491,66601,66713,66821,66931,67043,67153,67261,67369,67481,67589,67699,67807,67901,67993,68099,68209,68311,68399,68507,68611,68713,68821,68927,69031,69143,69247,69341,69439,69539,69623,69709,69821,69931,70039,70141,70249,70351,70459]) (q := 60539) (finish := 70459) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk672 : ∀ x : ℕ, 70459 ≤ x → x < 80429 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [70571,70667,70769,70879,70991,71089,71191,71293,71399,71503,71597,71707,71809,71917,72019,72109,72221,72313,72421,72533,72643,72739,72823,72931,73043,73141,73243,73351,73459,73571,73681,73783,73883,73973,74077,74189,74297,74383,74489,74597,74707,74797,74903,75013,75109,75217,75329,75437,75541,75653,75743,75853,75941,76039,76147,76259,76369,76481,76579,76679,76781,76883,76991,77101,77213,77323,77431,77543,77647,77747,77849,77951,78059,78167,78277,78367,78479,78583,78691,78803,78901,78989,79087,79193,79301,79411,79493,79601,79699,79811,79907,79999,80111,80221,80329,80429]) (q := 70459) (finish := 80429) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk768 : ∀ x : ℕ, 80429 ≤ x → x < 90313 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [80537,80629,80737,80849,80953,81049,81157,81239,81349,81457,81569,81677,81773,81883,81973,82073,82183,82279,82387,82499,82609,82721,82813,82913,83023,83117,83227,83339,83449,83561,83663,83773,83873,83983,84089,84199,84307,84407,84509,84589,84701,84811,84919,85027,85133,85243,85333,85439,85549,85661,85751,85853,85933,86029,86137,86249,86357,86467,86579,86689,86783,86869,86981,87083,87187,87299,87407,87517,87629,87739,87833,87943,88037,88129,88241,88339,88427,88523,88609,88721,88819,88919,89021,89123,89231,89329,89431,89533,89633,89689,89797,89909,90019,90127,90239,90313]) (q := 80429) (finish := 90313) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk864 : ∀ x : ℕ, 90313 ≤ x → x < 100313 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [90407,90511,90619,90731,90841,90947,91033,91141,91253,91331,91433,91541,91639,91733,91841,91951,92051,92153,92251,92363,92467,92569,92681,92791,92899,93001,93113,93199,93307,93419,93529,93637,93739,93851,93949,94057,94169,94273,94379,94483,94583,94693,94793,94903,95009,95111,95219,95327,95429,95539,95651,95747,95857,95959,96059,96167,96269,96377,96487,96589,96697,96799,96911,97021,97127,97231,97327,97429,97523,97613,97711,97813,97919,98017,98129,98227,98327,98429,98533,98641,98737,98849,98953,99053,99149,99259,99371,99469,99581,99689,99793,99901,100003,100109,100213,100313]) (q := 90313) (finish := 100313) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk960 : ∀ x : ℕ, 100313 ≤ x → x < 110161 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [100417,100523,100621,100733,100829,100937,101027,101119,101221,101333,101429,101537,101641,101749,101839,101939,102043,102149,102259,102367,102461,102563,102673,102769,102881,102983,103093,103183,103291,103399,103511,103619,103723,103813,103919,104021,104123,104233,104327,104417,104527,104639,104743,104851,104959,105071,105173,105277,105389,105499,105607,105701,105769,105871,105983,106087,106189,106297,106397,106501,106591,106703,106801,106907,106993,107101,107209,107309,107377,107473,107581,107693,107791,107903,108013,108109,108217,108301,108413,108517,108587,108677,108769,108881,108991,109103,109211,109321,109433,109541,109639,109751,109859,109961,110069,110161]) (q := 100313) (finish := 110161) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk1056 : ∀ x : ℕ, 110161 ≤ x → x < 120157 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [110273,110359,110459,110569,110681,110777,110881,110989,111091,111191,111301,111409,111521,111623,111733,111833,111919,112031,112139,112249,112361,112459,112571,112663,112771,112877,112979,113089,113189,113287,113383,113489,113591,113683,113783,113891,114001,114113,114221,114329,114419,114493,114601,114713,114809,114913,115021,115133,115237,115343,115429,115523,115631,115741,115853,115963,116047,116159,116269,116381,116491,116593,116689,116797,116903,116993,117101,117209,117319,117431,117541,117643,117751,117851,117959,118061,118171,118277,118387,118493,118603,118709,118819,118931,119039,119131,119243,119321,119429,119533,119633,119737,119849,119953,120049,120157]) (q := 110161) (finish := 120157) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk1152 : ∀ x : ℕ, 120157 ≤ x → x < 130069 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [120247,120349,120431,120539,120647,120749,120851,120947,121039,121151,121259,121369,121469,121579,121687,121789,121889,121997,122099,122209,122321,122401,122509,122611,122719,122827,122939,123049,123143,123239,123341,123449,123553,123661,123757,123863,123973,124067,124171,124277,124367,124477,124577,124679,124783,124853,124951,125063,125149,125261,125371,125471,125551,125659,125753,125863,125963,126067,126173,126271,126359,126461,126551,126653,126761,126859,126967,127079,127189,127301,127403,127507,127609,127717,127819,127931,128033,128119,128221,128327,128437,128549,128659,128767,128879,128987,129097,129209,129313,129419,129529,129641,129749,129853,129959,130069]) (q := 120157) (finish := 130069) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk1248 : ∀ x : ℕ, 130069 ≤ x → x < 140053 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [130171,130279,130379,130489,130589,130699,130811,130873,130981,131071,131171,131267,131371,131479,131591,131701,131797,131909,132019,132113,132199,132299,132409,132511,132623,132721,132833,132929,133039,133121,133213,133321,133417,133519,133631,133733,133843,133949,134059,134171,134269,134371,134471,134581,134683,134789,134887,134999,135101,135211,135319,135431,135533,135637,135743,135851,135937,136043,136139,136247,136351,136463,136573,136657,136769,136879,136991,137089,137201,137303,137413,137519,137623,137723,137831,137941,138053,138163,138251,138349,138461,138571,138683,138793,138899,138977,139079,139187,139297,139409,139511,139619,139729,139837,139943,140053]) (q := 130069) (finish := 140053) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk1344 : ∀ x : ℕ, 140053 ≤ x → x < 149939 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [140159,140269,140381,140477,140587,140689,140797,140909,140989,141101,141209,141319,141413,141511,141623,141731,141833,141941,142049,142159,142271,142381,142469,142573,142673,142771,142873,142981,143093,143197,143291,143401,143513,143617,143729,143833,143909,144013,144103,144203,144311,144413,144511,144611,144719,144829,144941,145043,145139,145219,145307,145417,145517,145603,145709,145819,145931,146033,146141,146249,146359,146449,146543,146647,146749,146857,146953,147047,147151,147263,147353,147457,147557,147661,147773,147881,147977,148079,148171,148279,148387,148483,148579,148691,148793,148891,148997,149101,149213,149323,149423,149533,149629,149731,149839,149939]) (q := 140053) (finish := 149939) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk1440 : ∀ x : ℕ, 149939 ≤ x → x < 159839 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [150041,150151,150247,150343,150439,150551,150659,150769,150881,150991,151091,151201,151303,151397,151507,151609,151717,151817,151909,152017,152123,152231,152311,152423,152533,152641,152753,152857,152959,153071,153151,153259,153371,153469,153563,153649,153757,153841,153953,154061,154159,154267,154373,154459,154571,154681,154789,154897,155009,155119,155231,155333,155443,155539,155627,155731,155833,155921,156019,156131,156241,156353,156437,156539,156641,156749,156841,156943,157051,157163,157273,157363,157457,157561,157669,157771,157877,157951,158047,158143,158243,158351,158449,158551,158663,158771,158881,158993,159097,159209,159319,159431,159541,159631,159739,159839]) (q := 149939) (finish := 159839) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk1536 : ∀ x : ℕ, 159839 ≤ x → x < 169751 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [159937,160049,160159,160253,160357,160453,160553,160663,160757,160861,160969,161071,161167,161267,161377,161471,161573,161683,161783,161881,161983,162091,162143,162251,162359,162457,162563,162671,162779,162889,162997,163109,163211,163321,163433,163543,163643,163753,163861,163973,164071,164183,164291,164387,164477,164587,164683,164789,164893,165001,165103,165211,165317,165397,165479,165589,165701,165811,165901,166013,166099,166207,166319,166429,166541,166643,166741,166853,166949,167051,167159,167269,167381,167491,167597,167683,167779,167891,167987,168089,168197,168293,168391,168499,168601,168713,168803,168913,169019,169129,169241,169343,169427,169531,169639,169751]) (q := 159839) (finish := 169751) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk1632 : ∀ x : ℕ, 169751 ≤ x → x < 179633 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [169859,169957,170063,170167,170279,170389,170497,170609,170711,170813,170921,171029,171131,171233,171341,171449,171559,171671,171763,171869,171947,172049,172157,172259,172357,172441,172553,172663,172759,172871,172981,173087,173191,173297,173359,173431,173543,173651,173743,173851,173933,174019,174121,174221,174331,174443,174533,174637,174749,174859,174959,175069,175141,175229,175333,175433,175543,175649,175759,175859,175963,176063,176161,176261,176369,176467,176573,176677,176789,176899,177011,177113,177223,177323,177433,177539,177647,177743,177841,177953,178039,178151,178261,178361,178469,178571,178681,178793,178903,178987,179099,179209,179321,179429,179533,179633]) (q := 169751) (finish := 179633) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk1728 : ∀ x : ℕ, 179633 ≤ x → x < 189377 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [179743,179849,179957,180053,180161,180263,180371,180473,180569,180679,180779,180883,180959,181063,181157,181253,181361,181459,181553,181639,181751,181837,181943,182047,182159,182261,182353,182453,182561,182659,182747,182857,182969,183067,183167,183263,183373,183479,183587,183697,183809,183919,184031,184133,184241,184351,184463,184571,184669,184777,184879,184969,185077,185189,185299,185401,185491,185599,185711,185821,185923,186023,186119,186229,186317,186419,186481,186587,186689,186799,186889,186959,187069,187181,187277,187387,187477,187573,187669,187763,187871,187973,188029,188137,188249,188359,188459,188563,188653,188753,188863,188957,189067,189169,189271,189377]) (q := 179633) (finish := 189377) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk1824 : ∀ x : ℕ, 189377 ≤ x → x < 199261 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [189479,189583,189691,189799,189901,189997,190097,190207,190313,190409,190507,190613,190717,190829,190921,191033,191143,191251,191353,191461,191563,191671,191783,191861,191969,192053,192161,192271,192383,192463,192571,192677,192781,192889,192991,193093,193201,193301,193393,193493,193603,193703,193813,193891,194003,194113,194203,194309,194413,194521,194609,194717,194827,194933,195043,195137,195241,195353,195457,195541,195599,195709,195817,195929,196039,196139,196247,196337,196439,196549,196661,196771,196879,196991,197101,197207,197311,197423,197521,197621,197713,197807,197909,198017,198127,198223,198323,198427,198533,198641,198733,198841,198953,199049,199153,199261]) (q := 189377) (finish := 199261) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk1920 : ∀ x : ℕ, 199261 ≤ x → x < 209147 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [199373,199483,199583,199687,199799,199909,200017,200117,200227,200329,200437,200513,200609,200713,200807,200909,201011,201121,201233,201337,201449,201557,201667,201769,201881,201979,202087,202187,202291,202403,202493,202591,202693,202799,202907,203017,203117,203227,203339,203449,203549,203659,203771,203873,203977,204067,204173,204251,204361,204461,204563,204667,204751,204859,204947,205043,205151,205253,205357,205463,205559,205663,205763,205847,205957,206069,206179,206291,206399,206501,206603,206699,206807,206917,207029,207139,207241,207343,207443,207551,207661,207769,207877,207973,208073,208147,208253,208337,208441,208553,208657,208759,208843,208933,209039,209147]) (q := 199261) (finish := 209147) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk2016 : ∀ x : ℕ, 209147 ≤ x → x < 219083 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [209257,209359,209471,209581,209687,209789,209887,209987,210097,210209,210319,210421,210533,210643,210739,210839,210943,211051,211153,211247,211349,211457,211559,211663,211747,211859,211969,212081,212183,212293,212383,212479,212587,212683,212791,212903,212999,213097,213209,213319,213407,213491,213599,213659,213751,213859,213953,214063,214163,214259,214363,214469,214561,214673,214783,214891,214993,215087,215197,215309,215417,215521,215617,215723,215833,215939,216037,216149,216259,216371,216481,216577,216679,216791,216901,217003,217111,217223,217333,217439,217519,217619,217727,217829,217937,218047,218149,218249,218357,218461,218551,218657,218761,218873,218971,219083]) (q := 209147) (finish := 219083) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk2112 : ∀ x : ℕ, 219083 ≤ x → x < 228841 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [219187,219293,219389,219491,219599,219707,219809,219917,220021,220123,220217,220327,220421,220529,220613,220721,220811,220919,221021,221101,221209,221317,221413,221509,221621,221729,221831,221941,222043,222151,222247,222349,222461,222557,222659,222731,222841,222953,223063,223151,223259,223367,223469,223577,223681,223781,223849,223939,224047,224153,224261,224363,224473,224579,224683,224771,224881,224993,225089,225167,225263,225373,225479,225583,225689,225781,225889,226001,226103,226201,226313,226409,226511,226621,226697,226799,226907,227011,227113,227219,227303,227407,227519,227629,227729,227827,227893,227993,228103,228211,228311,228421,228523,228619,228731,228841]) (q := 219083) (finish := 228841) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk2208 : ∀ x : ℕ, 228841 ≤ x → x < 238859 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [228953,229037,229139,229249,229351,229459,229561,229639,229751,229849,229961,230063,230149,230257,230369,230479,230567,230663,230773,230873,230977,231079,231169,231277,231379,231481,231589,231701,231809,231919,232013,232117,232217,232307,232417,232523,232633,232741,232853,232963,233071,233183,233293,233371,233477,233557,233669,233777,233881,233993,234103,234211,234323,234431,234541,234653,234749,234851,234961,235069,235181,235289,235397,235493,235601,235699,235811,235919,236021,236129,236231,236339,236449,236549,236659,236771,236881,236993,237091,237203,237313,237409,237509,237619,237707,237791,237901,238009,238109,238213,238321,238423,238531,238639,238747,238859]) (q := 228841) (finish := 238859) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk2304 : ∀ x : ℕ, 238859 ≤ x → x < 248813 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [238967,239069,239179,239287,239389,239489,239597,239699,239807,239893,239999,240109,240209,240319,240421,240517,240623,240733,240841,240953,241061,241169,241271,241363,241469,241567,241679,241783,241883,241993,242101,242201,242309,242419,242521,242633,242731,242819,242927,243031,243137,243239,243343,243437,243539,243647,243709,243809,243917,244021,244129,244219,244313,244423,244529,244639,244747,244859,244957,245039,245149,245261,245339,245437,245533,245639,245747,245851,245963,246073,246173,246277,246371,246473,246577,246689,246793,246899,247007,247099,247201,247309,247421,247531,247633,247739,247847,247957,248063,248167,248267,248371,248483,248593,248701,248813]) (q := 238859) (finish := 248813) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk2400 : ∀ x : ℕ, 248813 ≤ x → x < 258763 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [248909,249017,249127,249233,249341,249449,249541,249647,249749,249859,249971,250073,250169,250279,250361,250451,250543,250643,250753,250853,250963,251071,251179,251291,251393,251501,251611,251707,251809,251917,252029,252139,252233,252341,252449,252559,252667,252779,252887,252983,253081,253159,253247,253349,253447,253553,253661,253769,253879,253987,254083,254179,254291,254389,254491,254593,254699,254803,254911,255023,255133,255239,255349,255457,255551,255659,255767,255877,255989,256093,256199,256307,256393,256499,256609,256721,256831,256939,257017,257123,257221,257321,257407,257519,257627,257731,257837,257947,258031,258143,258253,258353,258449,258551,258659,258763]) (q := 248813) (finish := 258763) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk2496 : ∀ x : ℕ, 258763 ≤ x → x < 268343 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [258871,258983,259033,259123,259229,259339,259451,259547,259657,259751,259841,259949,260047,260137,260231,260339,260441,260551,260651,260761,260873,260983,261089,261169,261281,261389,261467,261577,261673,261773,261881,261983,262079,262187,262271,262369,262469,262567,262657,262747,262853,262957,263063,263171,263273,263383,263491,263597,263677,263761,263869,263957,264059,264169,264269,264371,264463,264559,264659,264769,264881,264991,265093,265193,265277,265381,265493,265579,265621,265729,265841,265921,266029,266137,266239,266351,266449,266549,266647,266759,266867,266977,267049,267143,267233,267341,267451,267557,267667,267763,267863,267961,268069,268171,268283,268343]) (q := 258763) (finish := 268343) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk2592 : ∀ x : ℕ, 268343 ≤ x → x < 278111 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [268439,268547,268643,268747,268843,268937,269041,269141,269251,269351,269461,269573,269683,269791,269897,270001,270097,270209,270311,270421,270527,270631,270737,270841,270953,271057,271169,271279,271367,271471,271573,271657,271769,271879,271981,272093,272203,272299,272411,272507,272603,272693,272777,272887,272999,273107,273193,273289,273367,273473,273569,273653,273739,273827,273929,274033,274139,274243,274349,274457,274529,274627,274739,274847,274957,275059,275167,275269,275371,275461,275573,275677,275783,275881,275987,276091,276191,276293,276401,276503,276599,276707,276817,276929,277021,277099,277183,277279,277373,277483,277579,277691,277793,277903,277999,278111]) (q := 268343) (finish := 278111) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk2688 : ∀ x : ℕ, 278111 ≤ x → x < 287933 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [278219,278329,278437,278549,278651,278753,278849,278947,279047,279143,279221,279329,279431,279541,279649,279761,279863,279967,280069,280139,280249,280351,280463,280561,280673,280771,280883,280979,281081,281191,281297,281381,281431,281539,281651,281761,281867,281971,282071,282167,282253,282349,282461,282571,282683,282773,282881,282991,283099,283211,283303,283411,283519,283631,283741,283837,283949,284059,284161,284269,284377,284489,284593,284701,284813,284917,285023,285121,285227,285317,285421,285533,285643,285749,285841,285953,286063,286171,286249,286333,286427,286519,286619,286721,286831,286927,287003,287107,287219,287327,287437,287549,287629,287731,287821,287933]) (q := 278111) (finish := 287933) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk2784 : ∀ x : ℕ, 287933 ≤ x → x < 297727 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [288023,288109,288209,288317,288427,288539,288649,288751,288853,288947,289049,289151,289253,289361,289469,289577,289669,289771,289871,289973,290083,290189,290249,290359,290471,290557,290669,290767,290879,290987,291089,291199,291299,291377,291481,291569,291677,291779,291887,291997,292093,292183,292283,292393,292493,292601,292711,292819,292921,293021,293129,293221,293329,293441,293543,293651,293749,293861,293957,294067,294179,294289,294397,294509,294563,294673,294781,294893,294997,295081,295187,295291,295387,295459,295571,295663,295769,295879,295973,296083,296183,296287,296377,296489,296591,296693,296801,296911,297023,297133,297233,297317,297421,297533,297641,297727]) (q := 287933) (finish := 297727) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk2880 : ∀ x : ℕ, 297727 ≤ x → x < 307609 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [297833,297931,298043,298153,298261,298373,298483,298589,298693,298801,298897,298999,299107,299213,299317,299419,299527,299623,299731,299843,299951,300043,300151,300247,300347,300439,300511,300623,300733,300823,300931,301039,301141,301247,301349,301459,301531,301643,301753,301843,301949,302053,302143,302227,302329,302429,302513,302609,302711,302801,302909,303019,303119,303217,303323,303431,303539,303649,303749,303859,303959,304069,304169,304279,304391,304501,304609,304709,304813,304907,305017,305119,305231,305339,305449,305551,305663,305771,305873,305971,306083,306193,306301,306407,306517,306589,306701,306809,306919,307031,307129,307201,307301,307409,307511,307609]) (q := 297727) (finish := 307609) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk2976 : ∀ x : ℕ, 307609 ≤ x → x < 317437 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [307711,307823,307919,308027,308137,308249,308359,308467,308573,308681,308773,308857,308951,309059,309167,309277,309371,309481,309583,309677,309781,309877,309989,310091,310187,310291,310397,310507,310591,310697,310801,310901,311009,311111,311203,311303,311407,311473,311569,311681,311791,311897,312007,312107,312217,312313,312413,312517,312623,312727,312839,312943,313037,313147,313249,313351,313409,313517,313619,313727,313829,313933,314021,314129,314239,314351,314453,314549,314651,314761,314851,314957,315067,315179,315281,315389,315493,315599,315703,315811,315907,316003,316109,316219,316321,316429,316531,316637,316717,316819,316919,317029,317123,317227,317333,317437]) (q := 307609) (finish := 317437) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk3072 : ∀ x : ℕ, 317437 ≤ x → x < 327289 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [317539,317651,317743,317839,317923,318023,318127,318233,318337,318443,318523,318629,318737,318841,318949,319061,319169,319279,319391,319499,319607,319699,319811,319919,320027,320119,320219,320329,320431,320539,320647,320759,320867,320953,321053,321163,321247,321359,321469,321577,321679,321779,321889,322001,322111,322213,322319,322429,322537,322649,322757,322859,322969,323077,323149,323251,323359,323471,323581,323651,323759,323837,323933,324031,324143,324251,324361,324473,324557,324661,324773,324871,324983,325093,325201,325309,325421,325517,325627,325729,325813,325921,326023,326119,326219,326323,326369,326479,326581,326693,326779,326881,326993,327079,327179,327289]) (q := 317437) (finish := 327289) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk3168 : ∀ x : ℕ, 327289 ≤ x → x < 337223 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [327401,327511,327619,327721,327829,327941,328051,328129,328213,328303,328411,328519,328621,328721,328829,328931,329027,329123,329233,329333,329431,329533,329639,329729,329803,329899,329999,330103,330203,330313,330413,330509,330611,330721,330823,330917,331027,331127,331231,331339,331451,331553,331663,331769,331871,331973,332081,332191,332303,332411,332513,332623,332729,332837,332947,333049,333161,333271,333383,333493,333589,333701,333803,333911,334021,334133,334231,334333,334429,334541,334651,334759,334861,334973,335081,335173,335281,335383,335477,335579,335689,335771,335879,335957,336059,336163,336263,336373,336463,336571,336683,336793,336901,337013,337121,337223]) (q := 327289) (finish := 337223) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk3264 : ∀ x : ℕ, 337223 ≤ x → x < 347183 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [337327,337427,337537,337639,337751,337861,337973,338033,338141,338251,338347,338449,338543,338609,338717,338803,338909,338999,339107,339211,339323,339433,339539,339649,339761,339863,339959,340063,340169,340267,340369,340481,340591,340693,340801,340913,341017,341123,341233,341339,341447,341557,341659,341771,341879,341983,342077,342187,342299,342389,342497,342607,342697,342803,342899,342989,343087,343199,343309,343411,343517,343627,343727,343831,343943,344053,344161,344273,344371,344483,344587,344693,344801,344909,345019,345109,345221,345329,345431,345533,345643,345749,345853,345953,346051,346147,346259,346369,346469,346561,346669,346763,346873,346963,347071,347183]) (q := 337223) (finish := 347183) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk3360 : ∀ x : ℕ, 347183 ≤ x → x < 357139 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [347287,347359,347443,347539,347651,347759,347849,347959,348053,348163,348269,348367,348463,348571,348671,348779,348889,348991,349099,349211,349313,349423,349529,349637,349729,349841,349949,350039,350137,350249,350351,350459,350563,350663,350771,350881,350989,351097,351179,351289,351401,351503,351599,351707,351811,351919,352021,352133,352237,352349,352459,352549,352661,352771,352883,352991,353099,353203,353293,353401,353501,353611,353711,353819,353929,354041,354149,354259,354371,354479,354587,354689,354799,354911,355009,355111,355211,355321,355427,355529,355633,355723,355819,355913,356023,356129,356219,356327,356399,356509,356621,356731,356831,356933,357031,357139]) (q := 347183) (finish := 357139) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk3456 : ∀ x : ℕ, 357139 ≤ x → x < 367049 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [357241,357353,357437,357517,357619,357727,357839,357913,357997,358109,358219,358331,358441,358541,358637,358747,358859,358951,359063,359171,359279,359389,359501,359599,359701,359783,359869,359981,360091,360197,360307,360407,360511,360611,360653,360749,360853,360959,361069,361159,361271,361373,361481,361577,361687,361799,361909,362003,362107,362213,362309,362419,362521,362633,362743,362851,362953,363061,363173,363277,363379,363491,363589,363691,363799,363911,363989,364079,364187,364291,364393,364499,364607,364717,364829,364937,365039,365147,365257,365369,365479,365591,365699,365809,365903,366013,366103,366211,366313,366419,366521,366631,366733,366841,366953,367049]) (q := 357139) (finish := 367049) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk3552 : ∀ x : ℕ, 367049 ≤ x → x < 376933 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [367139,367243,367321,367427,367531,367637,367739,367849,367957,368059,368171,368279,368369,368471,368579,368689,368801,368911,369023,369133,369211,369319,369419,369491,369581,369673,369751,369851,369961,370067,370169,370261,370373,370483,370571,370679,370759,370871,370949,371057,371153,371257,371359,371471,371573,371669,371779,371873,371981,372067,372179,372289,372401,372511,372613,372719,372829,372941,373049,373157,373231,373343,373453,373561,373669,373777,373861,373969,374069,374177,374287,374399,374501,374603,374713,374819,374929,375029,375127,375233,375341,375451,375563,375673,375779,375857,375967,376063,376171,376283,376393,376501,376609,376721,376823,376933]) (q := 367049) (finish := 376933) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk3648 : ∀ x : ℕ, 376933 ≤ x → x < 386569 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [377021,377129,377231,377339,377393,377491,377599,377711,377809,377911,378023,378127,378239,378317,378407,378509,378619,378713,378823,378929,379039,379147,379207,379319,379417,379513,379607,379703,379811,379913,379999,380071,380179,380291,380383,380483,380591,380657,380753,380843,380951,381061,381169,381253,381347,381443,381541,381637,381749,381859,381949,382061,382171,382271,382373,382463,382567,382663,382769,382873,382979,383083,383179,383291,383399,383489,383587,383693,383797,383909,384017,384113,384203,384301,384407,384509,384619,384719,384827,384919,385027,385139,385249,385351,385433,385537,385639,385741,385843,385943,386051,386161,386263,386371,386471,386569]) (q := 376933) (finish := 386569) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk3744 : ∀ x : ℕ, 386569 ≤ x → x < 396533 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [386677,386777,386887,386993,387089,387199,387307,387403,387509,387613,387721,387799,387911,388009,388117,388211,388319,388403,388499,388573,388673,388781,388891,389003,389111,389219,389303,389401,389513,389621,389723,389819,389927,390001,390113,390223,390323,390433,390539,390647,390751,390851,390961,391073,391177,391283,391393,391487,391579,391691,391801,391907,392011,392113,392221,392333,392443,392549,392647,392759,392857,392969,393079,393191,393301,393413,393521,393629,393739,393847,393947,394049,394157,394259,394369,394481,394579,394673,394759,394861,394969,395069,395173,395273,395383,395491,395597,395701,395803,395909,396001,396107,396217,396323,396427,396533]) (q := 386569) (finish := 396533) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem gapChunk3840 : ∀ x : ℕ, 396533 ≤ x → x < 396833 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  intro x hl hh
  exact gapSound (chain := [396637,396733,396833]) (q := 396533) (finish := 396833) (by decide +kernel) hl hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk0 {i n j : ℕ} (hi : 1 ≤ i) (hl : 2 ≤ n) (hu : n < 509) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨3,[]⟩,⟨5,[[[⟨2,0,1,0,3⟩]]]⟩,⟨7,[[[⟨3,0,0,0,3⟩,⟨2,0,0,1,4⟩]]]⟩,⟨11,[[[⟨3,0,1,0,5⟩],[⟨3,0,1,0,6⟩]],[[⟨3,1,1,0,6⟩]]]⟩,⟨13,[]⟩,⟨17,[[[⟨7,0,0,0,7⟩,⟨5,0,0,1,9⟩]]]⟩,⟨19,[]⟩,⟨23,[[[⟨11,0,0,0,11⟩,⟨7,0,0,1,12⟩]]]⟩,⟨29,[[[⟨13,0,0,0,13⟩,⟨5,0,1,0,14⟩],[⟨13,0,0,0,13⟩,⟨3,1,2,0,14⟩],[⟨13,0,0,0,13⟩,⟨3,1,2,0,15⟩]],[[⟨5,0,1,0,14⟩],[⟨5,0,1,0,15⟩]],[[⟨5,1,1,0,15⟩]]]⟩,⟨31,[]⟩,⟨37,[[[⟨17,0,0,0,17⟩,⟨11,0,0,1,18⟩],[⟨17,0,0,0,17⟩,⟨5,0,1,0,18⟩],[⟨17,0,0,0,17⟩,⟨5,0,1,0,19⟩]],[[⟨17,0,0,0,17⟩,⟨5,0,1,0,18⟩],[⟨17,0,0,0,17⟩,⟨5,0,1,0,19⟩]],[[⟨17,0,0,0,17⟩,⟨11,0,0,1,19⟩]]]⟩,⟨41,[[[⟨19,0,0,0,19⟩]]]⟩,⟨43,[]⟩,⟨47,[[[⟨23,0,0,0,19⟩]]]⟩,⟨53,[[[⟨7,0,0,0,7⟩,⟨7,0,1,0,19⟩],[⟨17,0,0,0,17⟩,⟨7,0,1,0,19⟩],[⟨17,0,0,0,17⟩,⟨13,0,0,1,19⟩]],[[⟨5,0,1,0,25⟩],[⟨5,0,1,0,25⟩]],[[⟨5,1,1,0,25⟩,⟨7,0,1,0,27⟩]]]⟩,⟨59,[[[⟨11,0,0,0,11⟩,⟨3,1,2,0,19⟩],[⟨19,0,0,0,19⟩],[⟨29,0,0,0,19⟩]],[[⟨19,0,0,0,19⟩,⟨7,0,1,0,25⟩],[⟨29,0,0,0,25⟩]],[[⟨29,0,0,0,29⟩,⟨7,0,1,0,30⟩]]]⟩,⟨61,[]⟩,⟨67,[[[⟨31,0,0,0,19⟩],[⟨13,0,0,0,13⟩,⟨3,1,1,1,18⟩,⟨3,1,2,0,19⟩],[⟨13,0,0,0,13⟩,⟨11,0,0,1,19⟩]],[[⟨31,0,0,0,25⟩],[⟨13,0,0,0,13⟩,⟨11,0,0,1,22⟩,⟨7,0,1,0,25⟩]],[[⟨31,0,0,0,31⟩]]]⟩,⟨71,[[[⟨23,0,0,0,19⟩]]]⟩,⟨73,[]⟩,⟨79,[[[⟨37,0,0,0,19⟩]],[[⟨37,0,0,0,25⟩],[⟨5,0,1,0,25⟩]],[[⟨37,0,0,0,31⟩]]]⟩,⟨83,[]⟩,⟨89,[[[⟨43,0,0,0,25⟩],[⟨43,0,0,0,25⟩]],[[⟨43,0,0,0,31⟩]]]⟩,⟨97,[[[⟨31,0,0,0,25⟩],[⟨47,0,0,0,25⟩],[⟨47,0,0,0,25⟩],[⟨47,0,0,0,25⟩]],[[⟨47,0,0,0,31⟩],[⟨47,0,0,0,31⟩],[⟨47,0,0,0,31⟩]],[[⟨47,0,0,0,37⟩],[⟨47,0,0,0,37⟩]],[[⟨47,0,0,0,43⟩]]]⟩,⟨101,[]⟩,⟨103,[]⟩,⟨107,[]⟩,⟨109,[]⟩,⟨113,[]⟩,⟨127,[[[⟨29,0,0,0,25⟩],[⟨59,0,0,0,25⟩],[⟨59,0,0,0,25⟩],[⟨59,0,0,0,25⟩],[⟨59,0,0,0,25⟩],[⟨61,0,0,0,25⟩],[⟨61,0,0,0,25⟩],[⟨61,0,0,0,25⟩],[⟨61,0,0,0,25⟩],[⟨41,0,0,0,25⟩]],[[⟨59,0,0,0,31⟩],[⟨59,0,0,0,31⟩],[⟨59,0,0,0,31⟩],[⟨59,0,0,0,31⟩],[⟨61,0,0,0,31⟩],[⟨61,0,0,0,31⟩],[⟨61,0,0,0,31⟩],[⟨61,0,0,0,31⟩],[⟨61,0,0,0,31⟩]],[[⟨59,0,0,0,37⟩],[⟨59,0,0,0,37⟩],[⟨59,0,0,0,37⟩],[⟨61,0,0,0,37⟩],[⟨61,0,0,0,37⟩],[⟨61,0,0,0,37⟩],[⟨61,0,0,0,37⟩],[⟨61,0,0,0,37⟩]],[[⟨59,0,0,0,43⟩],[⟨59,0,0,0,43⟩],[⟨61,0,0,0,43⟩],[⟨61,0,0,0,43⟩],[⟨61,0,0,0,43⟩],[⟨61,0,0,0,43⟩],[⟨61,0,0,0,43⟩]],[[⟨59,0,0,0,49⟩],[⟨61,0,0,0,49⟩],[⟨61,0,0,0,49⟩],[⟨61,0,0,0,49⟩],[⟨61,0,0,0,49⟩],[⟨61,0,0,0,49⟩]],[[⟨61,0,0,0,55⟩],[⟨61,0,0,0,55⟩],[⟨61,0,0,0,55⟩],[⟨61,0,0,0,55⟩],[⟨61,0,0,0,55⟩]],[[⟨11,0,1,0,61⟩],[⟨11,0,1,0,61⟩],[⟨11,0,1,0,61⟩],[⟨11,0,1,0,61⟩]],[[⟨11,1,1,0,63⟩],[⟨11,1,1,0,63⟩],[⟨11,1,1,0,64⟩]],[[⟨61,0,0,0,61⟩,⟨41,0,0,1,63⟩],[⟨61,0,0,0,61⟩,⟨41,0,0,1,64⟩]],[[⟨61,0,0,0,61⟩,⟨41,0,0,1,64⟩]]]⟩,⟨131,[]⟩,⟨137,[[[⟨67,0,0,0,25⟩],[⟨67,0,0,0,25⟩]],[[⟨67,0,0,0,31⟩]]]⟩,⟨139,[]⟩,⟨149,[[[⟨71,0,0,0,25⟩],[⟨71,0,0,0,25⟩],[⟨71,0,0,0,25⟩],[⟨73,0,0,0,25⟩],[⟨73,0,0,0,25⟩],[⟨73,0,0,0,25⟩]],[[⟨71,0,0,0,31⟩],[⟨71,0,0,0,31⟩],[⟨73,0,0,0,31⟩],[⟨73,0,0,0,31⟩],[⟨73,0,0,0,31⟩]],[[⟨71,0,0,0,37⟩],[⟨73,0,0,0,37⟩],[⟨73,0,0,0,37⟩],[⟨73,0,0,0,37⟩]],[[⟨73,0,0,0,43⟩],[⟨73,0,0,0,43⟩],[⟨73,0,0,0,43⟩]],[[⟨73,0,0,0,49⟩],[⟨73,0,0,0,49⟩]],[[⟨73,0,0,0,55⟩]]]⟩,⟨151,[]⟩,⟨157,[[[⟨31,0,0,0,25⟩],[⟨31,0,0,0,25⟩]],[[⟨31,0,0,0,31⟩]]]⟩,⟨163,[[[⟨79,0,0,0,25⟩],[⟨53,0,0,0,25⟩]],[[⟨79,0,0,0,31⟩]]]⟩,⟨167,[]⟩,⟨173,[[[⟨19,0,0,0,19⟩,⟨13,0,1,0,25⟩],[⟨43,0,0,0,25⟩]],[[⟨43,0,0,0,31⟩]]]⟩,⟨179,[[[⟨59,0,0,0,25⟩],[⟨89,0,0,0,25⟩]],[[⟨89,0,0,0,31⟩]]]⟩,⟨181,[]⟩,⟨191,[[[⟨61,0,0,0,25⟩],[⟨61,0,0,0,25⟩],[⟨37,0,0,0,25⟩],[⟨47,0,0,0,25⟩],[⟨47,0,0,0,25⟩],[⟨47,0,0,0,25⟩]],[[⟨61,0,0,0,31⟩],[⟨61,0,0,0,31⟩],[⟨47,0,0,0,31⟩],[⟨47,0,0,0,31⟩],[⟨47,0,0,0,31⟩]],[[⟨61,0,0,0,37⟩],[⟨61,0,0,0,37⟩],[⟨47,0,0,0,37⟩],[⟨47,0,0,0,37⟩]],[[⟨61,0,0,0,43⟩],[⟨61,0,0,0,43⟩],[⟨47,0,0,0,43⟩]],[[⟨61,0,0,0,49⟩],[⟨61,0,0,0,49⟩]],[[⟨61,0,0,0,55⟩]]]⟩,⟨193,[]⟩,⟨197,[]⟩,⟨199,[]⟩,⟨211,[[[⟨101,0,0,0,25⟩],[⟨101,0,0,0,25⟩],[⟨101,0,0,0,25⟩],[⟨103,0,0,0,25⟩],[⟨103,0,0,0,25⟩],[⟨103,0,0,0,25⟩],[⟨103,0,0,0,25⟩],[⟨23,0,0,0,23⟩,⟨7,0,1,0,25⟩]],[[⟨101,0,0,0,31⟩],[⟨101,0,0,0,31⟩],[⟨103,0,0,0,31⟩],[⟨103,0,0,0,31⟩],[⟨103,0,0,0,31⟩],[⟨103,0,0,0,31⟩],[⟨103,0,0,0,31⟩]],[[⟨101,0,0,0,37⟩],[⟨103,0,0,0,37⟩],[⟨103,0,0,0,37⟩],[⟨103,0,0,0,37⟩],[⟨103,0,0,0,37⟩],[⟨103,0,0,0,37⟩]],[[⟨103,0,0,0,43⟩],[⟨103,0,0,0,43⟩],[⟨103,0,0,0,43⟩],[⟨103,0,0,0,43⟩],[⟨103,0,0,0,43⟩]],[[⟨103,0,0,0,49⟩],[⟨103,0,0,0,49⟩],[⟨103,0,0,0,49⟩],[⟨103,0,0,0,49⟩]],[[⟨103,0,0,0,55⟩],[⟨103,0,0,0,55⟩],[⟨103,0,0,0,55⟩]],[[⟨103,0,0,0,61⟩],[⟨103,0,0,0,61⟩]],[[⟨103,0,0,0,67⟩]]]⟩,⟨223,[[[⟨107,0,0,0,25⟩],[⟨107,0,0,0,25⟩],[⟨107,0,0,0,25⟩],[⟨109,0,0,0,25⟩],[⟨109,0,0,0,25⟩],[⟨109,0,0,0,25⟩],[⟨109,0,0,0,25⟩],[⟨73,0,0,0,25⟩]],[[⟨107,0,0,0,31⟩],[⟨107,0,0,0,31⟩],[⟨109,0,0,0,31⟩],[⟨109,0,0,0,31⟩],[⟨109,0,0,0,31⟩],[⟨109,0,0,0,31⟩],[⟨109,0,0,0,31⟩]],[[⟨107,0,0,0,37⟩],[⟨109,0,0,0,37⟩],[⟨109,0,0,0,37⟩],[⟨109,0,0,0,37⟩],[⟨109,0,0,0,37⟩],[⟨109,0,0,0,37⟩]],[[⟨109,0,0,0,43⟩],[⟨109,0,0,0,43⟩],[⟨109,0,0,0,43⟩],[⟨109,0,0,0,43⟩],[⟨109,0,0,0,43⟩]],[[⟨109,0,0,0,49⟩],[⟨109,0,0,0,49⟩],[⟨109,0,0,0,49⟩],[⟨109,0,0,0,49⟩]],[[⟨109,0,0,0,55⟩],[⟨109,0,0,0,55⟩],[⟨109,0,0,0,55⟩]],[[⟨109,0,0,0,61⟩],[⟨109,0,0,0,61⟩]],[[⟨109,0,0,0,67⟩]]]⟩,⟨227,[]⟩,⟨229,[]⟩,⟨233,[]⟩,⟨239,[[[⟨79,0,0,0,25⟩],[⟨79,0,0,0,25⟩]],[[⟨79,0,0,0,31⟩]]]⟩,⟨241,[]⟩,⟨251,[[[⟨61,0,0,0,25⟩],[⟨61,0,0,0,25⟩],[⟨61,0,0,0,25⟩],[⟨41,0,0,0,25⟩],[⟨83,0,0,0,25⟩],[⟨83,0,0,0,25⟩]],[[⟨61,0,0,0,31⟩],[⟨61,0,0,0,31⟩],[⟨61,0,0,0,31⟩],[⟨83,0,0,0,31⟩],[⟨83,0,0,0,31⟩]],[[⟨61,0,0,0,37⟩],[⟨61,0,0,0,37⟩],[⟨83,0,0,0,37⟩],[⟨83,0,0,0,37⟩]],[[⟨61,0,0,0,43⟩],[⟨83,0,0,0,43⟩],[⟨83,0,0,0,43⟩]],[[⟨83,0,0,0,49⟩],[⟨83,0,0,0,49⟩]],[[⟨83,0,0,0,55⟩]]]⟩,⟨257,[[[⟨127,0,0,0,25⟩],[⟨127,0,0,0,25⟩]],[[⟨127,0,0,0,31⟩]]]⟩,⟨263,[[[⟨43,0,0,0,25⟩],[⟨131,0,0,0,25⟩]],[[⟨131,0,0,0,31⟩]]]⟩,⟨269,[[[⟨89,0,0,0,25⟩],[⟨89,0,0,0,25⟩]],[[⟨89,0,0,0,31⟩]]]⟩,⟨271,[]⟩,⟨277,[[[⟨137,0,0,0,25⟩],[⟨137,0,0,0,25⟩]],[[⟨137,0,0,0,31⟩]]]⟩,⟨281,[]⟩,⟨283,[]⟩,⟨293,[[[⟨71,0,0,0,25⟩],[⟨41,0,0,0,25⟩],[⟨41,0,0,0,25⟩],[⟨41,0,0,0,25⟩],[⟨97,0,0,0,25⟩],[⟨97,0,0,0,25⟩]],[[⟨71,0,0,0,31⟩],[⟨41,0,0,0,31⟩]],[[⟨71,0,0,0,37⟩],[⟨41,0,0,0,37⟩],[⟨97,0,0,0,37⟩],[⟨97,0,0,0,37⟩]],[[⟨71,0,0,0,43⟩],[⟨97,0,0,0,43⟩],[⟨97,0,0,0,43⟩]],[[⟨97,0,0,0,49⟩],[⟨97,0,0,0,49⟩]],[[⟨97,0,0,0,55⟩]]]⟩,⟨307,[[[⟨59,0,0,0,25⟩],[⟨149,0,0,0,25⟩],[⟨149,0,0,0,25⟩],[⟨149,0,0,0,25⟩],[⟨149,0,0,0,25⟩],[⟨151,0,0,0,25⟩],[⟨151,0,0,0,25⟩],[⟨151,0,0,0,25⟩],[⟨151,0,0,0,25⟩],[⟨101,0,0,0,25⟩]],[[⟨149,0,0,0,37⟩],[⟨149,0,0,0,37⟩],[⟨149,0,0,0,37⟩],[⟨151,0,0,0,37⟩],[⟨151,0,0,0,37⟩],[⟨151,0,0,0,37⟩],[⟨151,0,0,0,37⟩],[⟨151,0,0,0,37⟩]],[[⟨149,0,0,0,43⟩],[⟨149,0,0,0,43⟩],[⟨151,0,0,0,43⟩],[⟨151,0,0,0,43⟩],[⟨151,0,0,0,43⟩],[⟨151,0,0,0,43⟩],[⟨151,0,0,0,43⟩]],[[⟨149,0,0,0,49⟩],[⟨151,0,0,0,49⟩],[⟨151,0,0,0,49⟩],[⟨151,0,0,0,49⟩],[⟨151,0,0,0,49⟩],[⟨151,0,0,0,49⟩]],[[⟨151,0,0,0,55⟩],[⟨151,0,0,0,55⟩],[⟨151,0,0,0,55⟩],[⟨151,0,0,0,55⟩],[⟨151,0,0,0,55⟩]],[[⟨151,0,0,0,61⟩],[⟨151,0,0,0,61⟩],[⟨151,0,0,0,61⟩],[⟨151,0,0,0,61⟩]],[[⟨151,0,0,0,67⟩],[⟨151,0,0,0,67⟩],[⟨151,0,0,0,67⟩]],[[⟨151,0,0,0,109⟩],[⟨151,0,0,0,109⟩]],[[⟨151,0,0,0,118⟩]]]⟩,⟨311,[]⟩,⟨313,[]⟩,⟨317,[]⟩,⟨331,[[[⟨107,0,0,0,25⟩],[⟨107,0,0,0,25⟩],[⟨107,0,0,0,25⟩],[⟨107,0,0,0,25⟩],[⟨5,0,1,0,25⟩],[⟨163,0,0,0,25⟩],[⟨163,0,0,0,25⟩],[⟨163,0,0,0,25⟩],[⟨163,0,0,0,25⟩],[⟨109,0,0,0,25⟩]],[[⟨107,0,0,0,37⟩],[⟨107,0,0,0,37⟩],[⟨107,0,0,0,37⟩],[⟨163,0,0,0,37⟩],[⟨163,0,0,0,37⟩],[⟨163,0,0,0,37⟩],[⟨163,0,0,0,37⟩],[⟨163,0,0,0,37⟩]],[[⟨107,0,0,0,43⟩],[⟨107,0,0,0,43⟩],[⟨163,0,0,0,43⟩],[⟨163,0,0,0,43⟩],[⟨163,0,0,0,43⟩],[⟨163,0,0,0,43⟩],[⟨163,0,0,0,43⟩]],[[⟨107,0,0,0,49⟩],[⟨163,0,0,0,49⟩],[⟨163,0,0,0,49⟩],[⟨163,0,0,0,49⟩],[⟨163,0,0,0,49⟩],[⟨163,0,0,0,49⟩]],[[⟨163,0,0,0,55⟩],[⟨163,0,0,0,55⟩],[⟨163,0,0,0,55⟩],[⟨163,0,0,0,55⟩],[⟨163,0,0,0,55⟩]],[[⟨163,0,0,0,61⟩],[⟨163,0,0,0,61⟩],[⟨163,0,0,0,61⟩],[⟨163,0,0,0,61⟩]],[[⟨163,0,0,0,67⟩],[⟨163,0,0,0,67⟩],[⟨163,0,0,0,67⟩]],[[⟨163,0,0,0,109⟩],[⟨163,0,0,0,109⟩]],[[⟨163,0,0,0,118⟩]]]⟩,⟨337,[[[⟨167,0,0,0,25⟩],[⟨167,0,0,0,25⟩]]]⟩,⟨347,[[[⟨113,0,0,0,25⟩],[⟨113,0,0,0,25⟩],[⟨31,0,0,0,25⟩],[⟨43,0,0,0,25⟩],[⟨43,0,0,0,25⟩],[⟨173,0,0,0,25⟩]],[[⟨113,0,0,0,37⟩],[⟨113,0,0,0,37⟩],[⟨7,0,1,0,37⟩],[⟨173,0,0,0,37⟩]],[[⟨113,0,0,0,43⟩],[⟨113,0,0,0,43⟩],[⟨173,0,0,0,43⟩]],[[⟨113,0,0,0,49⟩],[⟨173,0,0,0,49⟩]],[[⟨173,0,0,0,55⟩]]]⟩,⟨349,[]⟩,⟨353,[]⟩,⟨359,[[[⟨89,0,0,0,25⟩],[⟨179,0,0,0,25⟩]]]⟩,⟨367,[[[⟨181,0,0,0,25⟩],[⟨181,0,0,0,25⟩],[⟨181,0,0,0,25⟩],[⟨73,0,0,0,25⟩]],[[⟨181,0,0,0,37⟩],[⟨181,0,0,0,37⟩]],[[⟨181,0,0,0,43⟩]]]⟩,⟨373,[[[⟨53,0,0,0,25⟩],[⟨53,0,0,0,25⟩]]]⟩,⟨379,[[[⟨47,0,0,0,25⟩],[⟨47,0,0,0,25⟩]]]⟩,⟨383,[]⟩,⟨389,[[[⟨193,0,0,0,25⟩],[⟨193,0,0,0,25⟩]]]⟩,⟨397,[[[⟨131,0,0,0,25⟩],[⟨197,0,0,0,25⟩],[⟨197,0,0,0,25⟩],[⟨197,0,0,0,25⟩]],[[⟨197,0,0,0,37⟩],[⟨197,0,0,0,37⟩]],[[⟨197,0,0,0,43⟩]]]⟩,⟨401,[]⟩,⟨409,[[[⟨101,0,0,0,25⟩],[⟨101,0,0,0,25⟩],[⟨101,0,0,0,25⟩],[⟨37,0,0,0,25⟩]],[[⟨101,0,0,0,37⟩],[⟨101,0,0,0,37⟩]],[[⟨101,0,0,0,43⟩]]]⟩,⟨419,[[[⟨137,0,0,0,25⟩],[⟨137,0,0,0,25⟩],[⟨103,0,0,0,25⟩],[⟨83,0,0,0,25⟩],[⟨139,0,0,0,25⟩],[⟨139,0,0,0,25⟩]],[[⟨137,0,0,0,37⟩],[⟨137,0,0,0,37⟩],[⟨139,0,0,0,37⟩],[⟨139,0,0,0,37⟩]],[[⟨137,0,0,0,43⟩],[⟨139,0,0,0,43⟩],[⟨139,0,0,0,43⟩]],[[⟨139,0,0,0,49⟩],[⟨139,0,0,0,49⟩]],[[⟨139,0,0,0,55⟩]]]⟩,⟨421,[]⟩,⟨431,[[[⟨211,0,0,0,25⟩],[⟨71,0,0,0,25⟩],[⟨71,0,0,0,25⟩],[⟨107,0,0,0,25⟩],[⟨107,0,0,0,25⟩],[⟨107,0,0,0,25⟩]],[[⟨211,0,0,0,37⟩],[⟨107,0,0,0,37⟩],[⟨107,0,0,0,37⟩],[⟨107,0,0,0,37⟩]],[[⟨211,0,0,0,43⟩],[⟨107,0,0,0,43⟩],[⟨107,0,0,0,43⟩]],[[⟨211,0,0,0,49⟩],[⟨107,0,0,0,49⟩]],[[⟨211,0,0,0,55⟩]]]⟩,⟨433,[]⟩,⟨439,[[[⟨109,0,0,0,25⟩],[⟨109,0,0,0,25⟩]]]⟩,⟨443,[]⟩,⟨449,[[[⟨223,0,0,0,25⟩],[⟨223,0,0,0,25⟩]]]⟩,⟨457,[[[⟨151,0,0,0,25⟩],[⟨227,0,0,0,25⟩],[⟨227,0,0,0,25⟩],[⟨227,0,0,0,25⟩]],[[⟨227,0,0,0,37⟩],[⟨227,0,0,0,37⟩]],[[⟨227,0,0,0,43⟩]]]⟩,⟨461,[]⟩,⟨463,[]⟩,⟨467,[]⟩,⟨479,[[[⟨157,0,0,0,25⟩],[⟨157,0,0,0,25⟩],[⟨157,0,0,0,25⟩],[⟨157,0,0,0,25⟩],[⟨79,0,0,0,25⟩],[⟨79,0,0,0,25⟩],[⟨79,0,0,0,25⟩],[⟨239,0,0,0,25⟩]],[[⟨157,0,0,0,37⟩],[⟨157,0,0,0,37⟩],[⟨157,0,0,0,37⟩],[⟨157,0,0,0,37⟩],[⟨79,0,0,0,37⟩],[⟨239,0,0,0,37⟩]],[[⟨157,0,0,0,43⟩],[⟨157,0,0,0,43⟩],[⟨157,0,0,0,43⟩],[⟨157,0,0,0,43⟩],[⟨239,0,0,0,43⟩]],[[⟨157,0,0,0,49⟩],[⟨157,0,0,0,49⟩],[⟨157,0,0,0,49⟩],[⟨239,0,0,0,49⟩]],[[⟨157,0,0,0,55⟩],[⟨157,0,0,0,55⟩],[⟨239,0,0,0,55⟩]],[[⟨157,0,0,0,61⟩],[⟨239,0,0,0,61⟩]],[[⟨239,0,0,0,67⟩]]]⟩,⟨487,[[[⟨241,0,0,0,25⟩],[⟨241,0,0,0,25⟩],[⟨241,0,0,0,25⟩],[⟨97,0,0,0,25⟩]],[[⟨241,0,0,0,37⟩],[⟨241,0,0,0,37⟩]],[[⟨241,0,0,0,43⟩]]]⟩,⟨491,[]⟩,⟨499,[[[⟨41,0,0,0,25⟩],[⟨31,0,0,0,25⟩],[⟨71,0,0,0,25⟩],[⟨83,0,0,0,25⟩]],[[⟨71,0,0,0,37⟩],[⟨83,0,0,0,37⟩]],[[⟨83,0,0,0,43⟩]]]⟩,⟨503,[]⟩,⟨509,[[[⟨101,0,0,0,25⟩],[⟨127,0,0,0,25⟩]]]⟩]) (q := 2) (stop := 509) (primeBool_sound (n := 2) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk96 {i n j : ℕ} (hi : 1 ≤ i) (hl : 509 ≤ n) (hu : n < 1171) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨521,[[[⟨73,0,0,0,25⟩],[⟨257,0,0,0,25⟩],[⟨257,0,0,0,25⟩],[⟨257,0,0,0,25⟩],[⟨257,0,0,0,25⟩],[⟨103,0,0,0,25⟩],[⟨173,0,0,0,25⟩],[⟨173,0,0,0,25⟩]],[[⟨257,0,0,0,37⟩],[⟨257,0,0,0,37⟩],[⟨257,0,0,0,37⟩],[⟨257,0,0,0,37⟩],[⟨257,0,0,0,37⟩],[⟨173,0,0,0,37⟩]],[[⟨257,0,0,0,43⟩],[⟨257,0,0,0,43⟩],[⟨257,0,0,0,43⟩],[⟨257,0,0,0,43⟩],[⟨257,0,0,0,43⟩]],[[⟨257,0,0,0,49⟩],[⟨257,0,0,0,49⟩],[⟨257,0,0,0,49⟩],[⟨257,0,0,0,49⟩]],[[⟨257,0,0,0,55⟩],[⟨257,0,0,0,55⟩],[⟨257,0,0,0,55⟩]],[[⟨257,0,0,0,61⟩],[⟨257,0,0,0,61⟩]],[[⟨257,0,0,0,67⟩]]]⟩,⟨523,[]⟩,⟨541,[[[⟨263,0,0,0,25⟩],[⟨263,0,0,0,25⟩],[⟨263,0,0,0,25⟩],[⟨53,0,0,0,25⟩],[⟨59,0,0,0,25⟩],[⟨59,0,0,0,25⟩],[⟨59,0,0,0,25⟩],[⟨89,0,0,0,25⟩],[⟨107,0,0,0,25⟩],[⟨107,0,0,0,25⟩],[⟨179,0,0,0,25⟩],[⟨269,0,0,0,25⟩],[⟨269,0,0,0,25⟩],[⟨269,0,0,0,25⟩]],[[⟨263,0,0,0,37⟩],[⟨263,0,0,0,37⟩],[⟨263,0,0,0,37⟩],[⟨59,0,0,0,37⟩],[⟨59,0,0,0,37⟩],[⟨89,0,0,0,37⟩],[⟨107,0,0,0,37⟩],[⟨107,0,0,0,37⟩],[⟨179,0,0,0,37⟩],[⟨269,0,0,0,37⟩],[⟨269,0,0,0,37⟩],[⟨269,0,0,0,37⟩]],[[⟨263,0,0,0,43⟩],[⟨263,0,0,0,43⟩],[⟨263,0,0,0,43⟩],[⟨59,0,0,0,43⟩],[⟨89,0,0,0,43⟩],[⟨107,0,0,0,43⟩],[⟨107,0,0,0,43⟩],[⟨179,0,0,0,43⟩],[⟨269,0,0,0,43⟩],[⟨269,0,0,0,43⟩],[⟨269,0,0,0,43⟩]],[[⟨263,0,0,0,49⟩],[⟨263,0,0,0,49⟩],[⟨263,0,0,0,49⟩],[⟨89,0,0,0,49⟩],[⟨107,0,0,0,49⟩],[⟨107,0,0,0,49⟩],[⟨179,0,0,0,49⟩],[⟨269,0,0,0,49⟩],[⟨269,0,0,0,49⟩],[⟨269,0,0,0,49⟩]],[[⟨263,0,0,0,55⟩],[⟨263,0,0,0,55⟩],[⟨263,0,0,0,55⟩],[⟨107,0,0,0,55⟩],[⟨107,0,0,0,55⟩],[⟨179,0,0,0,55⟩],[⟨269,0,0,0,55⟩],[⟨269,0,0,0,55⟩],[⟨269,0,0,0,55⟩]],[[⟨263,0,0,0,61⟩],[⟨263,0,0,0,61⟩],[⟨263,0,0,0,61⟩],[⟨107,0,0,0,61⟩],[⟨179,0,0,0,61⟩],[⟨269,0,0,0,61⟩],[⟨269,0,0,0,61⟩],[⟨269,0,0,0,61⟩]],[[⟨263,0,0,0,67⟩],[⟨263,0,0,0,67⟩],[⟨263,0,0,0,67⟩],[⟨179,0,0,0,67⟩],[⟨269,0,0,0,67⟩],[⟨269,0,0,0,67⟩],[⟨269,0,0,0,67⟩]],[[⟨263,0,0,0,109⟩],[⟨263,0,0,0,109⟩],[⟨263,0,0,0,109⟩],[⟨269,0,0,0,109⟩],[⟨269,0,0,0,109⟩],[⟨269,0,0,0,109⟩]],[[⟨263,0,0,0,118⟩],[⟨263,0,0,0,118⟩],[⟨269,0,0,0,118⟩],[⟨269,0,0,0,118⟩],[⟨269,0,0,0,118⟩]],[[⟨263,0,0,0,127⟩],[⟨269,0,0,0,127⟩],[⟨269,0,0,0,127⟩],[⟨269,0,0,0,127⟩]],[[⟨269,0,0,0,136⟩],[⟨269,0,0,0,136⟩],[⟨269,0,0,0,136⟩]],[[⟨269,0,0,0,145⟩],[⟨269,0,0,0,145⟩]],[[⟨269,0,0,0,154⟩]]]⟩,⟨547,[[[⟨271,0,0,0,25⟩],[⟨181,0,0,0,25⟩]]]⟩,⟨557,[[[⟨137,0,0,0,25⟩],[⟨61,0,0,0,25⟩],[⟨79,0,0,0,25⟩],[⟨277,0,0,0,25⟩],[⟨277,0,0,0,25⟩],[⟨277,0,0,0,25⟩]],[[⟨137,0,0,0,37⟩],[⟨277,0,0,0,37⟩],[⟨277,0,0,0,37⟩],[⟨277,0,0,0,37⟩]],[[⟨277,0,0,0,43⟩],[⟨277,0,0,0,43⟩],[⟨277,0,0,0,43⟩]],[[⟨277,0,0,0,49⟩],[⟨277,0,0,0,49⟩]],[[⟨277,0,0,0,55⟩]]]⟩,⟨563,[[[⟨43,0,0,0,25⟩],[⟨281,0,0,0,25⟩]]]⟩,⟨569,[[[⟨283,0,0,0,25⟩],[⟨283,0,0,0,25⟩]]]⟩,⟨571,[]⟩,⟨577,[[[⟨191,0,0,0,25⟩],[⟨191,0,0,0,25⟩]]]⟩,⟨587,[[[⟨193,0,0,0,37⟩],[⟨193,0,0,0,37⟩],[⟨97,0,0,0,37⟩],[⟨293,0,0,0,37⟩]],[[⟨193,0,0,0,43⟩],[⟨193,0,0,0,43⟩],[⟨293,0,0,0,43⟩]],[[⟨193,0,0,0,49⟩],[⟨293,0,0,0,49⟩]],[[⟨293,0,0,0,55⟩]]]⟩,⟨593,[]⟩,⟨599,[]⟩,⟨601,[]⟩,⟨607,[]⟩,⟨613,[]⟩,⟨617,[]⟩,⟨619,[]⟩,⟨631,[[[⟨311,0,0,0,37⟩],[⟨313,0,0,0,37⟩],[⟨313,0,0,0,37⟩],[⟨313,0,0,0,37⟩],[⟨313,0,0,0,37⟩],[⟨313,0,0,0,37⟩]],[[⟨313,0,0,0,43⟩],[⟨313,0,0,0,43⟩],[⟨313,0,0,0,43⟩],[⟨313,0,0,0,43⟩],[⟨313,0,0,0,43⟩]],[[⟨313,0,0,0,49⟩],[⟨313,0,0,0,49⟩],[⟨313,0,0,0,49⟩],[⟨313,0,0,0,49⟩]],[[⟨313,0,0,0,55⟩],[⟨313,0,0,0,55⟩],[⟨313,0,0,0,55⟩]],[[⟨313,0,0,0,61⟩],[⟨313,0,0,0,61⟩]],[[⟨313,0,0,0,67⟩]]]⟩,⟨641,[[[⟨317,0,0,0,37⟩],[⟨317,0,0,0,37⟩],[⟨317,0,0,0,37⟩],[⟨127,0,0,0,37⟩]],[[⟨317,0,0,0,43⟩],[⟨317,0,0,0,43⟩],[⟨317,0,0,0,43⟩]],[[⟨317,0,0,0,49⟩],[⟨317,0,0,0,49⟩]],[[⟨317,0,0,0,55⟩]]]⟩,⟨643,[]⟩,⟨647,[]⟩,⟨653,[]⟩,⟨659,[]⟩,⟨661,[]⟩,⟨673,[[[⟨331,0,0,0,37⟩],[⟨167,0,0,0,37⟩],[⟨223,0,0,0,37⟩],[⟨223,0,0,0,37⟩],[⟨223,0,0,0,37⟩],[⟨223,0,0,0,37⟩]],[[⟨331,0,0,0,43⟩],[⟨223,0,0,0,43⟩],[⟨223,0,0,0,43⟩],[⟨223,0,0,0,43⟩],[⟨223,0,0,0,43⟩]],[[⟨331,0,0,0,49⟩],[⟨223,0,0,0,49⟩],[⟨223,0,0,0,49⟩],[⟨223,0,0,0,49⟩]],[[⟨331,0,0,0,55⟩],[⟨223,0,0,0,55⟩],[⟨223,0,0,0,55⟩]],[[⟨331,0,0,0,61⟩],[⟨223,0,0,0,61⟩]],[[⟨331,0,0,0,67⟩]]]⟩,⟨677,[]⟩,⟨683,[]⟩,⟨691,[[[⟨229,0,0,0,37⟩],[⟨229,0,0,0,37⟩]],[[⟨229,0,0,0,43⟩]]]⟩,⟨701,[[[⟨347,0,0,0,37⟩],[⟨349,0,0,0,37⟩],[⟨349,0,0,0,37⟩],[⟨349,0,0,0,37⟩]],[[⟨349,0,0,0,49⟩],[⟨349,0,0,0,49⟩]],[[⟨349,0,0,0,55⟩]]]⟩,⟨709,[[[⟨353,0,0,0,37⟩],[⟨353,0,0,0,37⟩]]]⟩,⟨719,[[[⟨89,0,0,0,37⟩],[⟨179,0,0,0,37⟩],[⟨239,0,0,0,37⟩],[⟨359,0,0,0,37⟩]],[[⟨239,0,0,0,49⟩],[⟨359,0,0,0,49⟩]],[[⟨359,0,0,0,55⟩]]]⟩,⟨727,[[[⟨241,0,0,0,37⟩],[⟨241,0,0,0,37⟩]]]⟩,⟨733,[]⟩,⟨739,[]⟩,⟨743,[]⟩,⟨751,[[[⟨373,0,0,0,37⟩],[⟨373,0,0,0,37⟩]]]⟩,⟨757,[]⟩,⟨761,[]⟩,⟨769,[[[⟨383,0,0,0,37⟩],[⟨383,0,0,0,37⟩]]]⟩,⟨773,[]⟩,⟨787,[[[⟨389,0,0,0,37⟩],[⟨389,0,0,0,37⟩],[⟨389,0,0,0,37⟩],[⟨389,0,0,0,37⟩],[⟨389,0,0,0,37⟩],[⟨71,0,0,0,37⟩],[⟨157,0,0,0,37⟩],[⟨157,0,0,0,37⟩]],[[⟨389,0,0,0,49⟩],[⟨389,0,0,0,49⟩],[⟨389,0,0,0,49⟩],[⟨389,0,0,0,49⟩],[⟨389,0,0,0,49⟩],[⟨157,0,0,0,49⟩]],[[⟨389,0,0,0,55⟩],[⟨389,0,0,0,55⟩],[⟨389,0,0,0,55⟩],[⟨389,0,0,0,55⟩],[⟨389,0,0,0,55⟩]],[[⟨389,0,0,0,61⟩],[⟨389,0,0,0,61⟩],[⟨389,0,0,0,61⟩],[⟨389,0,0,0,61⟩]],[[⟨389,0,0,0,109⟩],[⟨389,0,0,0,109⟩]],[[⟨389,0,0,0,118⟩]]]⟩,⟨797,[[[⟨263,0,0,0,37⟩],[⟨397,0,0,0,37⟩],[⟨397,0,0,0,37⟩],[⟨397,0,0,0,37⟩]],[[⟨397,0,0,0,49⟩],[⟨397,0,0,0,49⟩]],[[⟨397,0,0,0,55⟩]]]⟩,⟨809,[[[⟨401,0,0,0,37⟩],[⟨401,0,0,0,37⟩],[⟨401,0,0,0,37⟩],[⟨401,0,0,0,37⟩],[⟨401,0,0,0,37⟩],[⟨269,0,0,0,37⟩]],[[⟨401,0,0,0,49⟩],[⟨401,0,0,0,49⟩],[⟨401,0,0,0,49⟩],[⟨401,0,0,0,49⟩]],[[⟨401,0,0,0,55⟩],[⟨401,0,0,0,55⟩],[⟨401,0,0,0,55⟩]],[[⟨401,0,0,0,61⟩],[⟨401,0,0,0,61⟩]]]⟩,⟨811,[]⟩,⟨821,[[[⟨271,0,0,0,37⟩],[⟨409,0,0,0,37⟩],[⟨409,0,0,0,37⟩],[⟨409,0,0,0,37⟩]],[[⟨409,0,0,0,49⟩],[⟨409,0,0,0,49⟩]],[[⟨409,0,0,0,55⟩]]]⟩,⟨823,[]⟩,⟨827,[]⟩,⟨829,[]⟩,⟨839,[[[⟨277,0,0,0,37⟩],[⟨277,0,0,0,37⟩],[⟨167,0,0,0,37⟩],[⟨419,0,0,0,37⟩]],[[⟨277,0,0,0,49⟩],[⟨419,0,0,0,49⟩]],[[⟨419,0,0,0,55⟩]]]⟩,⟨853,[[[⟨421,0,0,0,37⟩],[⟨421,0,0,0,37⟩],[⟨421,0,0,0,37⟩],[⟨281,0,0,0,37⟩],[⟨283,0,0,0,37⟩],[⟨283,0,0,0,37⟩],[⟨283,0,0,0,37⟩],[⟨283,0,0,0,37⟩]],[[⟨421,0,0,0,49⟩],[⟨421,0,0,0,49⟩],[⟨421,0,0,0,49⟩],[⟨283,0,0,0,49⟩],[⟨283,0,0,0,49⟩],[⟨283,0,0,0,49⟩]],[[⟨421,0,0,0,55⟩],[⟨421,0,0,0,55⟩],[⟨421,0,0,0,55⟩],[⟨283,0,0,0,55⟩],[⟨283,0,0,0,55⟩]],[[⟨421,0,0,0,61⟩],[⟨421,0,0,0,61⟩],[⟨421,0,0,0,61⟩],[⟨283,0,0,0,61⟩]],[[⟨421,0,0,0,109⟩],[⟨421,0,0,0,109⟩]],[[⟨421,0,0,0,118⟩]]]⟩,⟨857,[]⟩,⟨859,[]⟩,⟨863,[]⟩,⟨877,[[[⟨433,0,0,0,37⟩],[⟨433,0,0,0,37⟩],[⟨433,0,0,0,37⟩],[⟨109,0,0,0,37⟩],[⟨109,0,0,0,37⟩],[⟨109,0,0,0,37⟩],[⟨109,0,0,0,37⟩],[⟨109,0,0,0,37⟩]],[[⟨433,0,0,0,49⟩],[⟨433,0,0,0,49⟩],[⟨433,0,0,0,49⟩],[⟨109,0,0,0,49⟩],[⟨109,0,0,0,49⟩],[⟨109,0,0,0,49⟩]],[[⟨433,0,0,0,55⟩],[⟨433,0,0,0,55⟩],[⟨433,0,0,0,55⟩],[⟨109,0,0,0,55⟩],[⟨109,0,0,0,55⟩]],[[⟨433,0,0,0,61⟩],[⟨433,0,0,0,61⟩],[⟨433,0,0,0,61⟩],[⟨109,0,0,0,61⟩]],[[⟨433,0,0,0,109⟩],[⟨433,0,0,0,109⟩]],[[⟨433,0,0,0,118⟩]]]⟩,⟨881,[]⟩,⟨883,[]⟩,⟨887,[]⟩,⟨907,[[[⟨223,0,0,0,37⟩],[⟨223,0,0,0,37⟩],[⟨223,0,0,0,37⟩],[⟨223,0,0,0,37⟩],[⟨223,0,0,0,37⟩],[⟨449,0,0,0,37⟩],[⟨449,0,0,0,37⟩],[⟨449,0,0,0,37⟩],[⟨449,0,0,0,37⟩],[⟨449,0,0,0,37⟩],[⟨449,0,0,0,37⟩],[⟨113,0,0,0,37⟩],[⟨181,0,0,0,37⟩],[⟨181,0,0,0,37⟩]],[[⟨223,0,0,0,49⟩],[⟨223,0,0,0,49⟩],[⟨223,0,0,0,49⟩],[⟨449,0,0,0,49⟩],[⟨449,0,0,0,49⟩],[⟨449,0,0,0,49⟩],[⟨449,0,0,0,49⟩],[⟨449,0,0,0,49⟩],[⟨449,0,0,0,49⟩],[⟨449,0,0,0,49⟩],[⟨449,0,0,0,49⟩],[⟨181,0,0,0,49⟩]],[[⟨223,0,0,0,55⟩],[⟨223,0,0,0,55⟩],[⟨449,0,0,0,55⟩],[⟨449,0,0,0,55⟩],[⟨449,0,0,0,55⟩],[⟨449,0,0,0,55⟩],[⟨449,0,0,0,55⟩],[⟨449,0,0,0,55⟩],[⟨449,0,0,0,55⟩],[⟨449,0,0,0,55⟩],[⟨449,0,0,0,55⟩]],[[⟨223,0,0,0,61⟩],[⟨449,0,0,0,61⟩],[⟨449,0,0,0,61⟩],[⟨449,0,0,0,61⟩],[⟨449,0,0,0,61⟩],[⟨449,0,0,0,61⟩],[⟨449,0,0,0,61⟩],[⟨449,0,0,0,61⟩],[⟨449,0,0,0,61⟩],[⟨449,0,0,0,61⟩]],[[⟨449,0,0,0,109⟩],[⟨449,0,0,0,109⟩],[⟨449,0,0,0,109⟩],[⟨449,0,0,0,109⟩],[⟨449,0,0,0,109⟩],[⟨449,0,0,0,109⟩],[⟨449,0,0,0,109⟩],[⟨449,0,0,0,109⟩]],[[⟨449,0,0,0,118⟩],[⟨449,0,0,0,118⟩],[⟨449,0,0,0,118⟩],[⟨449,0,0,0,118⟩],[⟨449,0,0,0,118⟩],[⟨449,0,0,0,118⟩],[⟨449,0,0,0,118⟩]],[[⟨449,0,0,0,127⟩],[⟨449,0,0,0,127⟩],[⟨449,0,0,0,127⟩],[⟨449,0,0,0,127⟩],[⟨449,0,0,0,127⟩],[⟨449,0,0,0,127⟩]],[[⟨449,0,0,0,136⟩],[⟨449,0,0,0,136⟩],[⟨449,0,0,0,136⟩],[⟨449,0,0,0,136⟩],[⟨449,0,0,0,136⟩]],[[⟨449,0,0,0,145⟩],[⟨449,0,0,0,145⟩],[⟨449,0,0,0,145⟩],[⟨449,0,0,0,145⟩]],[[⟨449,0,0,0,154⟩],[⟨449,0,0,0,154⟩],[⟨449,0,0,0,154⟩]],[[⟨449,0,0,0,163⟩],[⟨449,0,0,0,163⟩]],[[⟨449,0,0,0,172⟩]]]⟩,⟨911,[]⟩,⟨919,[[[⟨457,0,0,0,37⟩],[⟨457,0,0,0,37⟩]]]⟩,⟨929,[[[⟨461,0,0,0,37⟩],[⟨463,0,0,0,37⟩],[⟨463,0,0,0,37⟩],[⟨463,0,0,0,37⟩]],[[⟨463,0,0,0,49⟩],[⟨463,0,0,0,49⟩]],[[⟨463,0,0,0,55⟩]]]⟩,⟨937,[[[⟨467,0,0,0,37⟩],[⟨467,0,0,0,37⟩]]]⟩,⟨941,[]⟩,⟨947,[]⟩,⟨953,[]⟩,⟨967,[[[⟨479,0,0,0,37⟩],[⟨479,0,0,0,37⟩],[⟨479,0,0,0,37⟩],[⟨479,0,0,0,37⟩],[⟨479,0,0,0,37⟩],[⟨241,0,0,0,37⟩],[⟨241,0,0,0,37⟩],[⟨241,0,0,0,37⟩]],[[⟨479,0,0,0,49⟩],[⟨479,0,0,0,49⟩],[⟨479,0,0,0,49⟩],[⟨479,0,0,0,49⟩],[⟨479,0,0,0,49⟩],[⟨241,0,0,0,49⟩]],[[⟨479,0,0,0,55⟩],[⟨479,0,0,0,55⟩],[⟨479,0,0,0,55⟩],[⟨479,0,0,0,55⟩],[⟨479,0,0,0,55⟩]],[[⟨479,0,0,0,109⟩],[⟨479,0,0,0,109⟩]],[[⟨479,0,0,0,118⟩]]]⟩,⟨971,[]⟩,⟨977,[]⟩,⟨983,[]⟩,⟨991,[[[⟨197,0,0,0,37⟩],[⟨197,0,0,0,37⟩]]]⟩,⟨997,[]⟩,⟨1009,[[[⟨499,0,0,0,37⟩],[⟨251,0,0,0,37⟩],[⟨251,0,0,0,37⟩],[⟨503,0,0,0,37⟩],[⟨503,0,0,0,37⟩],[⟨503,0,0,0,37⟩]],[[⟨499,0,0,0,49⟩],[⟨503,0,0,0,49⟩],[⟨503,0,0,0,49⟩],[⟨503,0,0,0,49⟩]],[[⟨503,0,0,0,55⟩],[⟨503,0,0,0,55⟩],[⟨503,0,0,0,55⟩]]]⟩,⟨1013,[]⟩,⟨1019,[]⟩,⟨1021,[]⟩,⟨1031,[[[⟨79,0,0,0,37⟩],[⟨257,0,0,0,37⟩],[⟨257,0,0,0,37⟩],[⟨257,0,0,0,37⟩]],[[⟨257,0,0,0,49⟩],[⟨257,0,0,0,49⟩]],[[⟨257,0,0,0,55⟩]]]⟩,⟨1033,[]⟩,⟨1039,[]⟩,⟨1049,[[[⟨521,0,0,0,37⟩],[⟨523,0,0,0,37⟩],[⟨523,0,0,0,37⟩],[⟨523,0,0,0,37⟩]],[[⟨523,0,0,0,49⟩],[⟨523,0,0,0,49⟩]],[[⟨523,0,0,0,55⟩]]]⟩,⟨1051,[]⟩,⟨1061,[[[⟨263,0,0,0,37⟩],[⟨211,0,0,0,37⟩],[⟨353,0,0,0,37⟩],[⟨353,0,0,0,37⟩]],[[⟨353,0,0,0,49⟩],[⟨353,0,0,0,49⟩]],[[⟨353,0,0,0,55⟩]]]⟩,⟨1063,[]⟩,⟨1069,[]⟩,⟨1087,[[[⟨179,0,0,0,37⟩],[⟨269,0,0,0,37⟩],[⟨359,0,0,0,37⟩],[⟨359,0,0,0,37⟩],[⟨359,0,0,0,37⟩],[⟨359,0,0,0,37⟩],[⟨359,0,0,0,37⟩],[⟨541,0,0,0,37⟩],[⟨541,0,0,0,37⟩],[⟨541,0,0,0,37⟩],[⟨541,0,0,0,37⟩],[⟨541,0,0,0,37⟩]],[[⟨359,0,0,0,49⟩],[⟨359,0,0,0,49⟩],[⟨359,0,0,0,49⟩],[⟨359,0,0,0,49⟩],[⟨359,0,0,0,49⟩],[⟨541,0,0,0,49⟩],[⟨541,0,0,0,49⟩],[⟨541,0,0,0,49⟩],[⟨541,0,0,0,49⟩],[⟨541,0,0,0,49⟩]],[[⟨359,0,0,0,55⟩],[⟨359,0,0,0,55⟩],[⟨359,0,0,0,55⟩],[⟨359,0,0,0,55⟩],[⟨541,0,0,0,55⟩],[⟨541,0,0,0,55⟩],[⟨541,0,0,0,55⟩],[⟨541,0,0,0,55⟩],[⟨541,0,0,0,55⟩]],[[⟨359,0,0,0,109⟩],[⟨541,0,0,0,109⟩],[⟨541,0,0,0,109⟩],[⟨541,0,0,0,109⟩],[⟨541,0,0,0,109⟩],[⟨541,0,0,0,109⟩]],[[⟨541,0,0,0,118⟩],[⟨541,0,0,0,118⟩],[⟨541,0,0,0,118⟩],[⟨541,0,0,0,118⟩],[⟨541,0,0,0,118⟩]],[[⟨541,0,0,0,127⟩],[⟨541,0,0,0,127⟩],[⟨541,0,0,0,127⟩],[⟨541,0,0,0,127⟩]],[[⟨541,0,0,0,136⟩],[⟨541,0,0,0,136⟩],[⟨541,0,0,0,136⟩]],[[⟨541,0,0,0,145⟩],[⟨541,0,0,0,145⟩]],[[⟨541,0,0,0,154⟩]]]⟩,⟨1091,[]⟩,⟨1093,[]⟩,⟨1097,[]⟩,⟨1103,[]⟩,⟨1109,[]⟩,⟨1117,[[[⟨557,0,0,0,37⟩],[⟨557,0,0,0,37⟩]]]⟩,⟨1123,[]⟩,⟨1129,[]⟩,⟨1151,[[[⟨283,0,0,0,37⟩],[⟨283,0,0,0,37⟩],[⟨379,0,0,0,37⟩],[⟨569,0,0,0,37⟩],[⟨569,0,0,0,37⟩],[⟨569,0,0,0,37⟩],[⟨569,0,0,0,37⟩],[⟨571,0,0,0,37⟩],[⟨571,0,0,0,37⟩],[⟨571,0,0,0,37⟩],[⟨571,0,0,0,37⟩],[⟨571,0,0,0,37⟩],[⟨571,0,0,0,37⟩],[⟨229,0,0,0,37⟩],[⟨383,0,0,0,37⟩],[⟨383,0,0,0,37⟩]],[[⟨379,0,0,0,49⟩],[⟨569,0,0,0,49⟩],[⟨569,0,0,0,49⟩],[⟨569,0,0,0,49⟩],[⟨569,0,0,0,49⟩],[⟨571,0,0,0,49⟩],[⟨571,0,0,0,49⟩],[⟨571,0,0,0,49⟩],[⟨571,0,0,0,49⟩],[⟨571,0,0,0,49⟩],[⟨571,0,0,0,49⟩],[⟨571,0,0,0,49⟩],[⟨571,0,0,0,49⟩],[⟨383,0,0,0,49⟩]],[[⟨569,0,0,0,55⟩],[⟨569,0,0,0,55⟩],[⟨569,0,0,0,55⟩],[⟨569,0,0,0,55⟩],[⟨571,0,0,0,55⟩],[⟨571,0,0,0,55⟩],[⟨571,0,0,0,55⟩],[⟨571,0,0,0,55⟩],[⟨571,0,0,0,55⟩],[⟨571,0,0,0,55⟩],[⟨571,0,0,0,55⟩],[⟨571,0,0,0,55⟩],[⟨571,0,0,0,55⟩]],[[⟨569,0,0,0,109⟩],[⟨571,0,0,0,109⟩],[⟨571,0,0,0,109⟩],[⟨571,0,0,0,109⟩],[⟨571,0,0,0,109⟩],[⟨571,0,0,0,109⟩],[⟨571,0,0,0,109⟩],[⟨571,0,0,0,109⟩],[⟨571,0,0,0,109⟩],[⟨571,0,0,0,109⟩]],[[⟨571,0,0,0,118⟩],[⟨571,0,0,0,118⟩],[⟨571,0,0,0,118⟩],[⟨571,0,0,0,118⟩],[⟨571,0,0,0,118⟩],[⟨571,0,0,0,118⟩],[⟨571,0,0,0,118⟩],[⟨571,0,0,0,118⟩],[⟨571,0,0,0,118⟩]],[[⟨571,0,0,0,127⟩],[⟨571,0,0,0,127⟩],[⟨571,0,0,0,127⟩],[⟨571,0,0,0,127⟩],[⟨571,0,0,0,127⟩],[⟨571,0,0,0,127⟩],[⟨571,0,0,0,127⟩],[⟨571,0,0,0,127⟩]],[[⟨571,0,0,0,136⟩],[⟨571,0,0,0,136⟩],[⟨571,0,0,0,136⟩],[⟨571,0,0,0,136⟩],[⟨571,0,0,0,136⟩],[⟨571,0,0,0,136⟩],[⟨571,0,0,0,136⟩]],[[⟨571,0,0,0,145⟩],[⟨571,0,0,0,145⟩],[⟨571,0,0,0,145⟩],[⟨571,0,0,0,145⟩],[⟨571,0,0,0,145⟩],[⟨571,0,0,0,145⟩]],[[⟨571,0,0,0,154⟩],[⟨571,0,0,0,154⟩],[⟨571,0,0,0,154⟩],[⟨571,0,0,0,154⟩],[⟨571,0,0,0,154⟩]],[[⟨571,0,0,0,163⟩],[⟨571,0,0,0,163⟩],[⟨571,0,0,0,163⟩],[⟨571,0,0,0,163⟩]],[[⟨571,0,0,0,172⟩],[⟨571,0,0,0,172⟩],[⟨571,0,0,0,172⟩]],[[⟨571,0,0,0,181⟩],[⟨571,0,0,0,181⟩]],[[⟨571,0,0,0,274⟩]]]⟩,⟨1153,[]⟩,⟨1163,[[[⟨577,0,0,0,37⟩],[⟨193,0,0,0,37⟩],[⟨193,0,0,0,37⟩],[⟨193,0,0,0,37⟩]],[[⟨577,0,0,0,49⟩],[⟨193,0,0,0,49⟩]],[[⟨577,0,0,0,55⟩]]]⟩,⟨1171,[[[⟨389,0,0,0,37⟩],[⟨389,0,0,0,37⟩]]]⟩]) (q := 509) (stop := 1171) (primeBool_sound (n := 509) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk192 {i n j : ℕ} (hi : 1 ≤ i) (hl : 1171 ≤ n) (hu : n < 1879) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨1181,[[[⟨587,0,0,0,37⟩],[⟨587,0,0,0,37⟩],[⟨587,0,0,0,37⟩],[⟨131,0,0,0,37⟩]],[[⟨587,0,0,0,49⟩],[⟨587,0,0,0,49⟩]],[[⟨587,0,0,0,55⟩]]]⟩,⟨1187,[]⟩,⟨1193,[]⟩,⟨1201,[[[⟨599,0,0,0,37⟩],[⟨599,0,0,0,37⟩]]]⟩,⟨1213,[[[⟨601,0,0,0,37⟩],[⟨401,0,0,0,37⟩],[⟨241,0,0,0,37⟩],[⟨241,0,0,0,37⟩],[⟨173,0,0,0,37⟩],[⟨173,0,0,0,37⟩]],[[⟨601,0,0,0,49⟩],[⟨401,0,0,0,49⟩],[⟨241,0,0,0,49⟩],[⟨241,0,0,0,49⟩]],[[⟨601,0,0,0,55⟩],[⟨401,0,0,0,55⟩],[⟨241,0,0,0,55⟩]]]⟩,⟨1217,[]⟩,⟨1223,[]⟩,⟨1229,[]⟩,⟨1231,[]⟩,⟨1237,[]⟩,⟨1249,[[[⟨619,0,0,0,37⟩],[⟨311,0,0,0,37⟩],[⟨311,0,0,0,37⟩],[⟨311,0,0,0,37⟩],[⟨311,0,0,0,37⟩],[⟨311,0,0,0,37⟩]],[[⟨619,0,0,0,49⟩],[⟨311,0,0,0,49⟩],[⟨311,0,0,0,49⟩],[⟨311,0,0,0,49⟩]],[[⟨619,0,0,0,55⟩],[⟨311,0,0,0,55⟩],[⟨311,0,0,0,55⟩]]]⟩,⟨1259,[[[⟨313,0,0,0,37⟩],[⟨313,0,0,0,37⟩],[⟨419,0,0,0,37⟩],[⟨419,0,0,0,37⟩]],[[⟨419,0,0,0,49⟩],[⟨419,0,0,0,49⟩]],[[⟨419,0,0,0,55⟩]]]⟩,⟨1277,[[[⟨631,0,0,0,37⟩],[⟨631,0,0,0,37⟩],[⟨631,0,0,0,37⟩],[⟨421,0,0,0,37⟩],[⟨317,0,0,0,37⟩],[⟨317,0,0,0,37⟩],[⟨317,0,0,0,37⟩],[⟨317,0,0,0,37⟩],[⟨317,0,0,0,37⟩],[⟨127,0,0,0,37⟩],[⟨127,0,0,0,37⟩],[⟨67,0,0,0,37⟩]],[[⟨631,0,0,0,49⟩],[⟨631,0,0,0,49⟩],[⟨631,0,0,0,49⟩],[⟨421,0,0,0,49⟩],[⟨317,0,0,0,49⟩],[⟨317,0,0,0,49⟩],[⟨317,0,0,0,49⟩],[⟨317,0,0,0,49⟩],[⟨317,0,0,0,49⟩],[⟨127,0,0,0,49⟩]],[[⟨631,0,0,0,55⟩],[⟨631,0,0,0,55⟩],[⟨631,0,0,0,55⟩],[⟨421,0,0,0,55⟩],[⟨317,0,0,0,55⟩],[⟨317,0,0,0,55⟩],[⟨317,0,0,0,55⟩],[⟨317,0,0,0,55⟩],[⟨317,0,0,0,55⟩]],[[⟨631,0,0,0,109⟩],[⟨631,0,0,0,109⟩],[⟨631,0,0,0,109⟩],[⟨421,0,0,0,109⟩],[⟨317,0,0,0,109⟩],[⟨317,0,0,0,109⟩]],[[⟨631,0,0,0,118⟩],[⟨631,0,0,0,118⟩],[⟨631,0,0,0,118⟩],[⟨421,0,0,0,118⟩],[⟨317,0,0,0,118⟩]],[[⟨631,0,0,0,127⟩],[⟨631,0,0,0,127⟩],[⟨631,0,0,0,127⟩],[⟨421,0,0,0,127⟩]],[[⟨631,0,0,0,136⟩],[⟨631,0,0,0,136⟩],[⟨631,0,0,0,136⟩]],[[⟨631,0,0,0,145⟩],[⟨631,0,0,0,145⟩]],[[⟨631,0,0,0,154⟩]]]⟩,⟨1279,[]⟩,⟨1283,[]⟩,⟨1289,[]⟩,⟨1291,[]⟩,⟨1297,[]⟩,⟨1301,[]⟩,⟨1303,[]⟩,⟨1307,[]⟩,⟨1319,[[[⟨263,0,0,0,49⟩],[⟨263,0,0,0,49⟩],[⟨439,0,0,0,49⟩],[⟨659,0,0,0,49⟩]]]⟩,⟨1321,[]⟩,⟨1327,[]⟩,⟨1361,[[[⟨443,0,0,0,49⟩],[⟨443,0,0,0,49⟩],[⟨191,0,0,0,49⟩],[⟨223,0,0,0,49⟩],[⟨223,0,0,0,49⟩],[⟨223,0,0,0,49⟩],[⟨223,0,0,0,49⟩],[⟨223,0,0,0,49⟩],[⟨223,0,0,0,49⟩],[⟨223,0,0,0,49⟩],[⟨269,0,0,0,49⟩],[⟨673,0,0,0,49⟩],[⟨673,0,0,0,49⟩],[⟨673,0,0,0,49⟩],[⟨673,0,0,0,49⟩],[⟨673,0,0,0,49⟩],[⟨673,0,0,0,49⟩],[⟨673,0,0,0,49⟩],[⟨673,0,0,0,49⟩],[⟨677,0,0,0,49⟩],[⟨677,0,0,0,49⟩],[⟨677,0,0,0,49⟩],[⟨677,0,0,0,49⟩],[⟨677,0,0,0,49⟩],[⟨677,0,0,0,49⟩],[⟨677,0,0,0,49⟩]],[[⟨443,0,0,0,109⟩],[⟨443,0,0,0,109⟩],[⟨223,0,0,0,109⟩],[⟨223,0,0,0,109⟩],[⟨223,0,0,0,109⟩],[⟨223,0,0,0,109⟩],[⟨269,0,0,0,109⟩],[⟨673,0,0,0,109⟩],[⟨673,0,0,0,109⟩],[⟨673,0,0,0,109⟩],[⟨673,0,0,0,109⟩],[⟨673,0,0,0,109⟩],[⟨673,0,0,0,109⟩],[⟨673,0,0,0,109⟩],[⟨673,0,0,0,109⟩],[⟨677,0,0,0,109⟩],[⟨677,0,0,0,109⟩],[⟨677,0,0,0,109⟩],[⟨677,0,0,0,109⟩],[⟨677,0,0,0,109⟩],[⟨677,0,0,0,109⟩],[⟨677,0,0,0,109⟩]],[[⟨443,0,0,0,118⟩],[⟨443,0,0,0,118⟩],[⟨223,0,0,0,118⟩],[⟨223,0,0,0,118⟩],[⟨223,0,0,0,118⟩],[⟨269,0,0,0,118⟩],[⟨673,0,0,0,118⟩],[⟨673,0,0,0,118⟩],[⟨673,0,0,0,118⟩],[⟨673,0,0,0,118⟩],[⟨673,0,0,0,118⟩],[⟨673,0,0,0,118⟩],[⟨673,0,0,0,118⟩],[⟨673,0,0,0,118⟩],[⟨677,0,0,0,118⟩],[⟨677,0,0,0,118⟩],[⟨677,0,0,0,118⟩],[⟨677,0,0,0,118⟩],[⟨677,0,0,0,118⟩],[⟨677,0,0,0,118⟩],[⟨677,0,0,0,118⟩]],[[⟨443,0,0,0,127⟩],[⟨443,0,0,0,127⟩],[⟨223,0,0,0,127⟩],[⟨223,0,0,0,127⟩],[⟨269,0,0,0,127⟩],[⟨673,0,0,0,127⟩],[⟨673,0,0,0,127⟩],[⟨673,0,0,0,127⟩],[⟨673,0,0,0,127⟩],[⟨673,0,0,0,127⟩],[⟨673,0,0,0,127⟩],[⟨673,0,0,0,127⟩],[⟨673,0,0,0,127⟩],[⟨677,0,0,0,127⟩],[⟨677,0,0,0,127⟩],[⟨677,0,0,0,127⟩],[⟨677,0,0,0,127⟩],[⟨677,0,0,0,127⟩],[⟨677,0,0,0,127⟩],[⟨677,0,0,0,127⟩]],[[⟨443,0,0,0,136⟩],[⟨443,0,0,0,136⟩],[⟨223,0,0,0,136⟩],[⟨269,0,0,0,136⟩],[⟨673,0,0,0,136⟩],[⟨673,0,0,0,136⟩],[⟨673,0,0,0,136⟩],[⟨673,0,0,0,136⟩],[⟨673,0,0,0,136⟩],[⟨673,0,0,0,136⟩],[⟨673,0,0,0,136⟩],[⟨673,0,0,0,136⟩],[⟨677,0,0,0,136⟩],[⟨677,0,0,0,136⟩],[⟨677,0,0,0,136⟩],[⟨677,0,0,0,136⟩],[⟨677,0,0,0,136⟩],[⟨677,0,0,0,136⟩],[⟨677,0,0,0,136⟩]],[[⟨443,0,0,0,145⟩],[⟨443,0,0,0,145⟩],[⟨269,0,0,0,145⟩],[⟨673,0,0,0,145⟩],[⟨673,0,0,0,145⟩],[⟨673,0,0,0,145⟩],[⟨673,0,0,0,145⟩],[⟨673,0,0,0,145⟩],[⟨673,0,0,0,145⟩],[⟨673,0,0,0,145⟩],[⟨673,0,0,0,145⟩],[⟨677,0,0,0,145⟩],[⟨677,0,0,0,145⟩],[⟨677,0,0,0,145⟩],[⟨677,0,0,0,145⟩],[⟨677,0,0,0,145⟩],[⟨677,0,0,0,145⟩],[⟨677,0,0,0,145⟩]],[[⟨443,0,0,0,154⟩],[⟨443,0,0,0,154⟩],[⟨673,0,0,0,154⟩],[⟨673,0,0,0,154⟩],[⟨673,0,0,0,154⟩],[⟨673,0,0,0,154⟩],[⟨673,0,0,0,154⟩],[⟨673,0,0,0,154⟩],[⟨673,0,0,0,154⟩],[⟨673,0,0,0,154⟩],[⟨677,0,0,0,154⟩],[⟨677,0,0,0,154⟩],[⟨677,0,0,0,154⟩],[⟨677,0,0,0,154⟩],[⟨677,0,0,0,154⟩],[⟨677,0,0,0,154⟩],[⟨677,0,0,0,154⟩]],[[⟨443,0,0,0,163⟩],[⟨673,0,0,0,163⟩],[⟨673,0,0,0,163⟩],[⟨673,0,0,0,163⟩],[⟨673,0,0,0,163⟩],[⟨673,0,0,0,163⟩],[⟨673,0,0,0,163⟩],[⟨673,0,0,0,163⟩],[⟨673,0,0,0,163⟩],[⟨677,0,0,0,163⟩],[⟨677,0,0,0,163⟩],[⟨677,0,0,0,163⟩],[⟨677,0,0,0,163⟩],[⟨677,0,0,0,163⟩],[⟨677,0,0,0,163⟩],[⟨677,0,0,0,163⟩]],[[⟨673,0,0,0,172⟩],[⟨673,0,0,0,172⟩],[⟨673,0,0,0,172⟩],[⟨673,0,0,0,172⟩],[⟨673,0,0,0,172⟩],[⟨673,0,0,0,172⟩],[⟨673,0,0,0,172⟩],[⟨673,0,0,0,172⟩],[⟨677,0,0,0,172⟩],[⟨677,0,0,0,172⟩],[⟨677,0,0,0,172⟩],[⟨677,0,0,0,172⟩],[⟨677,0,0,0,172⟩],[⟨677,0,0,0,172⟩],[⟨677,0,0,0,172⟩]],[[⟨673,0,0,0,181⟩],[⟨673,0,0,0,181⟩],[⟨673,0,0,0,181⟩],[⟨673,0,0,0,181⟩],[⟨673,0,0,0,181⟩],[⟨673,0,0,0,181⟩],[⟨673,0,0,0,181⟩],[⟨677,0,0,0,181⟩],[⟨677,0,0,0,181⟩],[⟨677,0,0,0,181⟩],[⟨677,0,0,0,181⟩],[⟨677,0,0,0,181⟩],[⟨677,0,0,0,181⟩],[⟨677,0,0,0,181⟩]],[[⟨673,0,0,0,274⟩],[⟨673,0,0,0,274⟩],[⟨673,0,0,0,274⟩],[⟨673,0,0,0,274⟩],[⟨673,0,0,0,274⟩],[⟨673,0,0,0,274⟩],[⟨677,0,0,0,274⟩],[⟨677,0,0,0,274⟩],[⟨677,0,0,0,274⟩],[⟨677,0,0,0,274⟩],[⟨677,0,0,0,274⟩],[⟨677,0,0,0,274⟩],[⟨677,0,0,0,274⟩]],[[⟨673,0,0,0,287⟩],[⟨673,0,0,0,287⟩],[⟨673,0,0,0,287⟩],[⟨673,0,0,0,287⟩],[⟨673,0,0,0,287⟩],[⟨677,0,0,0,287⟩],[⟨677,0,0,0,287⟩],[⟨677,0,0,0,287⟩],[⟨677,0,0,0,287⟩],[⟨677,0,0,0,287⟩],[⟨677,0,0,0,287⟩],[⟨677,0,0,0,287⟩]],[[⟨673,0,0,0,300⟩],[⟨673,0,0,0,300⟩],[⟨673,0,0,0,300⟩],[⟨673,0,0,0,300⟩],[⟨677,0,0,0,300⟩],[⟨677,0,0,0,300⟩],[⟨677,0,0,0,300⟩],[⟨677,0,0,0,300⟩],[⟨677,0,0,0,300⟩],[⟨677,0,0,0,300⟩],[⟨677,0,0,0,300⟩]],[[⟨673,0,0,0,313⟩],[⟨673,0,0,0,313⟩],[⟨673,0,0,0,313⟩],[⟨677,0,0,0,313⟩],[⟨677,0,0,0,313⟩],[⟨677,0,0,0,313⟩],[⟨677,0,0,0,313⟩],[⟨677,0,0,0,313⟩],[⟨677,0,0,0,313⟩],[⟨677,0,0,0,313⟩]],[[⟨673,0,0,0,326⟩],[⟨673,0,0,0,326⟩],[⟨677,0,0,0,326⟩],[⟨677,0,0,0,326⟩],[⟨677,0,0,0,326⟩],[⟨677,0,0,0,326⟩],[⟨677,0,0,0,326⟩],[⟨677,0,0,0,326⟩],[⟨677,0,0,0,326⟩]],[[⟨673,0,0,0,339⟩],[⟨677,0,0,0,339⟩],[⟨677,0,0,0,339⟩],[⟨677,0,0,0,339⟩],[⟨677,0,0,0,339⟩],[⟨677,0,0,0,339⟩],[⟨677,0,0,0,339⟩],[⟨677,0,0,0,339⟩]],[[⟨677,0,0,0,352⟩],[⟨677,0,0,0,352⟩],[⟨677,0,0,0,352⟩],[⟨677,0,0,0,352⟩],[⟨677,0,0,0,352⟩],[⟨677,0,0,0,352⟩],[⟨677,0,0,0,352⟩]],[[⟨677,0,0,0,365⟩],[⟨677,0,0,0,365⟩],[⟨677,0,0,0,365⟩],[⟨677,0,0,0,365⟩],[⟨677,0,0,0,365⟩],[⟨677,0,0,0,365⟩]],[[⟨677,0,0,0,378⟩],[⟨677,0,0,0,378⟩],[⟨677,0,0,0,378⟩],[⟨677,0,0,0,378⟩],[⟨677,0,0,0,378⟩]],[[⟨677,0,0,0,391⟩],[⟨677,0,0,0,391⟩],[⟨677,0,0,0,391⟩],[⟨677,0,0,0,391⟩]],[[⟨677,0,0,0,404⟩],[⟨677,0,0,0,404⟩],[⟨677,0,0,0,404⟩]],[[⟨677,0,0,0,417⟩],[⟨677,0,0,0,417⟩]],[[⟨677,0,0,0,430⟩]]]⟩,⟨1367,[]⟩,⟨1373,[]⟩,⟨1381,[]⟩,⟨1399,[[[⟨691,0,0,0,49⟩],[⟨463,0,0,0,49⟩],[⟨463,0,0,0,49⟩],[⟨463,0,0,0,49⟩],[⟨463,0,0,0,49⟩],[⟨463,0,0,0,49⟩],[⟨463,0,0,0,49⟩],[⟨463,0,0,0,49⟩],[⟨349,0,0,0,49⟩],[⟨349,0,0,0,49⟩]],[[⟨691,0,0,0,109⟩],[⟨463,0,0,0,109⟩],[⟨463,0,0,0,109⟩],[⟨463,0,0,0,109⟩],[⟨463,0,0,0,109⟩],[⟨463,0,0,0,109⟩]],[[⟨691,0,0,0,118⟩],[⟨463,0,0,0,118⟩],[⟨463,0,0,0,118⟩],[⟨463,0,0,0,118⟩],[⟨463,0,0,0,118⟩]],[[⟨691,0,0,0,127⟩],[⟨463,0,0,0,127⟩],[⟨463,0,0,0,127⟩],[⟨463,0,0,0,127⟩]],[[⟨691,0,0,0,136⟩],[⟨463,0,0,0,136⟩],[⟨463,0,0,0,136⟩]],[[⟨691,0,0,0,145⟩],[⟨463,0,0,0,145⟩]],[[⟨691,0,0,0,154⟩]]]⟩,⟨1409,[[[⟨701,0,0,0,49⟩],[⟨701,0,0,0,49⟩]]]⟩,⟨1423,[[[⟨353,0,0,0,49⟩],[⟨709,0,0,0,49⟩],[⟨709,0,0,0,49⟩],[⟨709,0,0,0,49⟩],[⟨709,0,0,0,49⟩],[⟨709,0,0,0,49⟩]],[[⟨709,0,0,0,109⟩],[⟨709,0,0,0,109⟩]],[[⟨709,0,0,0,118⟩]]]⟩,⟨1427,[]⟩,⟨1429,[]⟩,⟨1433,[]⟩,⟨1439,[]⟩,⟨1447,[]⟩,⟨1451,[]⟩,⟨1453,[]⟩,⟨1459,[]⟩,⟨1471,[[[⟨733,0,0,0,49⟩],[⟨733,0,0,0,49⟩],[⟨733,0,0,0,49⟩],[⟨733,0,0,0,49⟩]]]⟩,⟨1481,[[[⟨739,0,0,0,49⟩],[⟨739,0,0,0,49⟩]]]⟩,⟨1483,[]⟩,⟨1487,[]⟩,⟨1489,[]⟩,⟨1493,[]⟩,⟨1499,[]⟩,⟨1511,[[[⟨751,0,0,0,49⟩],[⟨751,0,0,0,49⟩],[⟨751,0,0,0,49⟩],[⟨503,0,0,0,49⟩]]]⟩,⟨1523,[[[⟨757,0,0,0,49⟩],[⟨757,0,0,0,49⟩],[⟨757,0,0,0,49⟩],[⟨761,0,0,0,49⟩]]]⟩,⟨1531,[]⟩,⟨1543,[[[⟨769,0,0,0,49⟩],[⟨769,0,0,0,49⟩],[⟨769,0,0,0,49⟩],[⟨769,0,0,0,49⟩]]]⟩,⟨1549,[]⟩,⟨1553,[]⟩,⟨1559,[]⟩,⟨1567,[]⟩,⟨1571,[]⟩,⟨1579,[]⟩,⟨1583,[]⟩,⟨1597,[[[⟨397,0,0,0,49⟩],[⟨397,0,0,0,49⟩],[⟨397,0,0,0,49⟩],[⟨797,0,0,0,49⟩],[⟨797,0,0,0,49⟩],[⟨797,0,0,0,49⟩]],[[⟨797,0,0,0,109⟩],[⟨797,0,0,0,109⟩]],[[⟨797,0,0,0,118⟩]]]⟩,⟨1601,[]⟩,⟨1607,[]⟩,⟨1609,[]⟩,⟨1613,[]⟩,⟨1619,[]⟩,⟨1621,[]⟩,⟨1627,[]⟩,⟨1637,[[[⟨233,0,0,0,49⟩],[⟨409,0,0,0,49⟩]]]⟩,⟨1657,[[[⟨821,0,0,0,49⟩],[⟨823,0,0,0,49⟩],[⟨823,0,0,0,49⟩],[⟨823,0,0,0,49⟩],[⟨823,0,0,0,49⟩],[⟨823,0,0,0,49⟩],[⟨823,0,0,0,49⟩],[⟨823,0,0,0,49⟩],[⟨823,0,0,0,49⟩],[⟨827,0,0,0,49⟩],[⟨827,0,0,0,49⟩],[⟨827,0,0,0,49⟩]],[[⟨823,0,0,0,109⟩],[⟨823,0,0,0,109⟩],[⟨823,0,0,0,109⟩],[⟨823,0,0,0,109⟩],[⟨823,0,0,0,109⟩],[⟨827,0,0,0,109⟩],[⟨827,0,0,0,109⟩],[⟨827,0,0,0,109⟩]],[[⟨823,0,0,0,118⟩],[⟨823,0,0,0,118⟩],[⟨823,0,0,0,118⟩],[⟨823,0,0,0,118⟩],[⟨827,0,0,0,118⟩],[⟨827,0,0,0,118⟩],[⟨827,0,0,0,118⟩]],[[⟨823,0,0,0,127⟩],[⟨823,0,0,0,127⟩],[⟨823,0,0,0,127⟩],[⟨827,0,0,0,127⟩],[⟨827,0,0,0,127⟩],[⟨827,0,0,0,127⟩]],[[⟨823,0,0,0,136⟩],[⟨823,0,0,0,136⟩],[⟨827,0,0,0,136⟩],[⟨827,0,0,0,136⟩],[⟨827,0,0,0,136⟩]],[[⟨823,0,0,0,145⟩],[⟨827,0,0,0,145⟩],[⟨827,0,0,0,145⟩],[⟨827,0,0,0,145⟩]],[[⟨827,0,0,0,154⟩],[⟨827,0,0,0,154⟩],[⟨827,0,0,0,154⟩]],[[⟨827,0,0,0,163⟩],[⟨827,0,0,0,163⟩]],[[⟨827,0,0,0,172⟩]]]⟩,⟨1663,[]⟩,⟨1667,[]⟩,⟨1669,[]⟩,⟨1693,[[[⟨557,0,0,0,49⟩],[⟨839,0,0,0,49⟩],[⟨839,0,0,0,49⟩],[⟨839,0,0,0,49⟩],[⟨839,0,0,0,49⟩],[⟨839,0,0,0,49⟩],[⟨839,0,0,0,49⟩],[⟨839,0,0,0,49⟩],[⟨839,0,0,0,49⟩],[⟨421,0,0,0,49⟩],[⟨421,0,0,0,49⟩],[⟨421,0,0,0,49⟩],[⟨563,0,0,0,49⟩],[⟨563,0,0,0,49⟩],[⟨563,0,0,0,49⟩],[⟨563,0,0,0,49⟩]],[[⟨839,0,0,0,109⟩],[⟨839,0,0,0,109⟩],[⟨839,0,0,0,109⟩],[⟨839,0,0,0,109⟩],[⟨839,0,0,0,109⟩],[⟨839,0,0,0,109⟩],[⟨839,0,0,0,109⟩],[⟨839,0,0,0,109⟩],[⟨839,0,0,0,109⟩],[⟨563,0,0,0,109⟩],[⟨563,0,0,0,109⟩],[⟨563,0,0,0,109⟩]],[[⟨839,0,0,0,118⟩],[⟨839,0,0,0,118⟩],[⟨839,0,0,0,118⟩],[⟨839,0,0,0,118⟩],[⟨839,0,0,0,118⟩],[⟨839,0,0,0,118⟩],[⟨839,0,0,0,118⟩],[⟨839,0,0,0,118⟩],[⟨839,0,0,0,118⟩],[⟨563,0,0,0,118⟩],[⟨563,0,0,0,118⟩]],[[⟨839,0,0,0,127⟩],[⟨839,0,0,0,127⟩],[⟨839,0,0,0,127⟩],[⟨839,0,0,0,127⟩],[⟨839,0,0,0,127⟩],[⟨839,0,0,0,127⟩],[⟨839,0,0,0,127⟩],[⟨839,0,0,0,127⟩],[⟨839,0,0,0,127⟩],[⟨563,0,0,0,127⟩]],[[⟨839,0,0,0,136⟩],[⟨839,0,0,0,136⟩],[⟨839,0,0,0,136⟩],[⟨839,0,0,0,136⟩],[⟨839,0,0,0,136⟩],[⟨839,0,0,0,136⟩],[⟨839,0,0,0,136⟩],[⟨839,0,0,0,136⟩],[⟨839,0,0,0,136⟩]],[[⟨839,0,0,0,145⟩],[⟨839,0,0,0,145⟩],[⟨839,0,0,0,145⟩],[⟨839,0,0,0,145⟩],[⟨839,0,0,0,145⟩],[⟨839,0,0,0,145⟩],[⟨839,0,0,0,145⟩],[⟨839,0,0,0,145⟩]],[[⟨839,0,0,0,154⟩],[⟨839,0,0,0,154⟩],[⟨839,0,0,0,154⟩],[⟨839,0,0,0,154⟩],[⟨839,0,0,0,154⟩],[⟨839,0,0,0,154⟩],[⟨839,0,0,0,154⟩]],[[⟨839,0,0,0,163⟩],[⟨839,0,0,0,163⟩],[⟨839,0,0,0,163⟩],[⟨839,0,0,0,163⟩],[⟨839,0,0,0,163⟩],[⟨839,0,0,0,163⟩]],[[⟨839,0,0,0,172⟩],[⟨839,0,0,0,172⟩],[⟨839,0,0,0,172⟩],[⟨839,0,0,0,172⟩],[⟨839,0,0,0,172⟩]],[[⟨839,0,0,0,181⟩],[⟨839,0,0,0,181⟩],[⟨839,0,0,0,181⟩],[⟨839,0,0,0,181⟩]],[[⟨839,0,0,0,274⟩],[⟨839,0,0,0,274⟩],[⟨839,0,0,0,274⟩]],[[⟨839,0,0,0,287⟩],[⟨839,0,0,0,287⟩]],[[⟨839,0,0,0,300⟩]]]⟩,⟨1697,[]⟩,⟨1699,[]⟩,⟨1709,[[[⟨853,0,0,0,49⟩],[⟨853,0,0,0,49⟩]]]⟩,⟨1721,[[[⟨857,0,0,0,49⟩],[⟨859,0,0,0,49⟩],[⟨859,0,0,0,49⟩],[⟨859,0,0,0,49⟩]]]⟩,⟨1723,[]⟩,⟨1733,[[[⟨863,0,0,0,49⟩],[⟨863,0,0,0,49⟩]]]⟩,⟨1741,[]⟩,⟨1747,[]⟩,⟨1753,[]⟩,⟨1759,[]⟩,⟨1777,[[[⟨883,0,0,0,49⟩],[⟨883,0,0,0,49⟩],[⟨883,0,0,0,49⟩],[⟨883,0,0,0,49⟩],[⟨883,0,0,0,49⟩],[⟨883,0,0,0,49⟩],[⟨883,0,0,0,49⟩],[⟨887,0,0,0,49⟩],[⟨887,0,0,0,49⟩],[⟨887,0,0,0,49⟩]],[[⟨883,0,0,0,109⟩],[⟨883,0,0,0,109⟩],[⟨883,0,0,0,109⟩],[⟨887,0,0,0,109⟩],[⟨887,0,0,0,109⟩],[⟨887,0,0,0,109⟩]],[[⟨883,0,0,0,118⟩],[⟨883,0,0,0,118⟩],[⟨887,0,0,0,118⟩],[⟨887,0,0,0,118⟩],[⟨887,0,0,0,118⟩]],[[⟨883,0,0,0,127⟩],[⟨887,0,0,0,127⟩],[⟨887,0,0,0,127⟩],[⟨887,0,0,0,127⟩]],[[⟨887,0,0,0,136⟩],[⟨887,0,0,0,136⟩],[⟨887,0,0,0,136⟩]],[[⟨887,0,0,0,145⟩],[⟨887,0,0,0,145⟩]],[[⟨887,0,0,0,154⟩]]]⟩,⟨1783,[]⟩,⟨1787,[]⟩,⟨1789,[]⟩,⟨1801,[[[⟨599,0,0,0,49⟩],[⟨599,0,0,0,49⟩],[⟨599,0,0,0,49⟩],[⟨599,0,0,0,49⟩]]]⟩,⟨1811,[[[⟨601,0,0,0,49⟩],[⟨601,0,0,0,49⟩]]]⟩,⟨1823,[[[⟨907,0,0,0,49⟩],[⟨907,0,0,0,49⟩],[⟨907,0,0,0,49⟩],[⟨911,0,0,0,49⟩]]]⟩,⟨1831,[]⟩,⟨1847,[[[⟨919,0,0,0,49⟩],[⟨919,0,0,0,49⟩],[⟨919,0,0,0,49⟩],[⟨919,0,0,0,49⟩],[⟨919,0,0,0,49⟩],[⟨919,0,0,0,49⟩],[⟨919,0,0,0,49⟩],[⟨613,0,0,0,49⟩]],[[⟨919,0,0,0,109⟩],[⟨919,0,0,0,109⟩],[⟨919,0,0,0,109⟩],[⟨919,0,0,0,109⟩]],[[⟨919,0,0,0,118⟩],[⟨919,0,0,0,118⟩],[⟨919,0,0,0,118⟩]],[[⟨919,0,0,0,127⟩],[⟨919,0,0,0,127⟩]],[[⟨919,0,0,0,136⟩]]]⟩,⟨1861,[[[⟨617,0,0,0,49⟩],[⟨617,0,0,0,49⟩],[⟨619,0,0,0,49⟩],[⟨929,0,0,0,49⟩],[⟨929,0,0,0,49⟩],[⟨929,0,0,0,49⟩]],[[⟨929,0,0,0,109⟩],[⟨929,0,0,0,109⟩]],[[⟨929,0,0,0,118⟩]]]⟩,⟨1867,[]⟩,⟨1871,[]⟩,⟨1873,[]⟩,⟨1877,[]⟩,⟨1879,[]⟩]) (q := 1171) (stop := 1879) (primeBool_sound (n := 1171) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk288 {i n j : ℕ} (hi : 1 ≤ i) (hl : 1879 ≤ n) (hu : n < 2659) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨1889,[[[⟨941,0,0,0,49⟩],[⟨941,0,0,0,49⟩]]]⟩,⟨1901,[[[⟨947,0,0,0,49⟩],[⟨947,0,0,0,49⟩],[⟨947,0,0,0,49⟩],[⟨947,0,0,0,49⟩]]]⟩,⟨1907,[]⟩,⟨1913,[]⟩,⟨1931,[[[⟨479,0,0,0,49⟩],[⟨479,0,0,0,49⟩],[⟨641,0,0,0,49⟩],[⟨641,0,0,0,49⟩],[⟨641,0,0,0,49⟩],[⟨641,0,0,0,49⟩],[⟨641,0,0,0,49⟩],[⟨641,0,0,0,49⟩],[⟨643,0,0,0,49⟩],[⟨643,0,0,0,49⟩]],[[⟨641,0,0,0,109⟩],[⟨641,0,0,0,109⟩],[⟨641,0,0,0,109⟩],[⟨641,0,0,0,109⟩],[⟨643,0,0,0,109⟩],[⟨643,0,0,0,109⟩]],[[⟨641,0,0,0,118⟩],[⟨641,0,0,0,118⟩],[⟨641,0,0,0,118⟩],[⟨643,0,0,0,118⟩],[⟨643,0,0,0,118⟩]],[[⟨641,0,0,0,127⟩],[⟨641,0,0,0,127⟩],[⟨643,0,0,0,127⟩],[⟨643,0,0,0,127⟩]],[[⟨641,0,0,0,136⟩],[⟨643,0,0,0,136⟩],[⟨643,0,0,0,136⟩]],[[⟨643,0,0,0,145⟩],[⟨643,0,0,0,145⟩]],[[⟨643,0,0,0,154⟩]]]⟩,⟨1933,[]⟩,⟨1949,[[[⟨967,0,0,0,49⟩],[⟨971,0,0,0,49⟩],[⟨971,0,0,0,49⟩],[⟨971,0,0,0,49⟩],[⟨971,0,0,0,49⟩],[⟨971,0,0,0,49⟩],[⟨971,0,0,0,49⟩],[⟨971,0,0,0,49⟩]],[[⟨971,0,0,0,109⟩],[⟨971,0,0,0,109⟩],[⟨971,0,0,0,109⟩],[⟨971,0,0,0,109⟩]],[[⟨971,0,0,0,118⟩],[⟨971,0,0,0,118⟩],[⟨971,0,0,0,118⟩]],[[⟨971,0,0,0,127⟩],[⟨971,0,0,0,127⟩]],[[⟨971,0,0,0,136⟩]]]⟩,⟨1951,[]⟩,⟨1973,[[[⟨977,0,0,0,49⟩],[⟨977,0,0,0,49⟩],[⟨977,0,0,0,49⟩],[⟨653,0,0,0,49⟩],[⟨653,0,0,0,49⟩],[⟨653,0,0,0,49⟩],[⟨653,0,0,0,49⟩],[⟨983,0,0,0,49⟩],[⟨983,0,0,0,49⟩],[⟨983,0,0,0,49⟩],[⟨983,0,0,0,49⟩],[⟨983,0,0,0,49⟩],[⟨983,0,0,0,49⟩],[⟨983,0,0,0,49⟩]],[[⟨977,0,0,0,109⟩],[⟨977,0,0,0,109⟩],[⟨977,0,0,0,109⟩],[⟨983,0,0,0,109⟩],[⟨983,0,0,0,109⟩],[⟨983,0,0,0,109⟩],[⟨983,0,0,0,109⟩],[⟨983,0,0,0,109⟩],[⟨983,0,0,0,109⟩],[⟨983,0,0,0,109⟩]],[[⟨977,0,0,0,118⟩],[⟨977,0,0,0,118⟩],[⟨983,0,0,0,118⟩],[⟨983,0,0,0,118⟩],[⟨983,0,0,0,118⟩],[⟨983,0,0,0,118⟩],[⟨983,0,0,0,118⟩],[⟨983,0,0,0,118⟩],[⟨983,0,0,0,118⟩]],[[⟨977,0,0,0,127⟩],[⟨983,0,0,0,127⟩],[⟨983,0,0,0,127⟩],[⟨983,0,0,0,127⟩],[⟨983,0,0,0,127⟩],[⟨983,0,0,0,127⟩],[⟨983,0,0,0,127⟩],[⟨983,0,0,0,127⟩]],[[⟨983,0,0,0,136⟩],[⟨983,0,0,0,136⟩],[⟨983,0,0,0,136⟩],[⟨983,0,0,0,136⟩],[⟨983,0,0,0,136⟩],[⟨983,0,0,0,136⟩],[⟨983,0,0,0,136⟩]],[[⟨983,0,0,0,145⟩],[⟨983,0,0,0,145⟩],[⟨983,0,0,0,145⟩],[⟨983,0,0,0,145⟩],[⟨983,0,0,0,145⟩],[⟨983,0,0,0,145⟩]],[[⟨983,0,0,0,154⟩],[⟨983,0,0,0,154⟩],[⟨983,0,0,0,154⟩],[⟨983,0,0,0,154⟩],[⟨983,0,0,0,154⟩]],[[⟨983,0,0,0,163⟩],[⟨983,0,0,0,163⟩],[⟨983,0,0,0,163⟩],[⟨983,0,0,0,163⟩]],[[⟨983,0,0,0,172⟩],[⟨983,0,0,0,172⟩],[⟨983,0,0,0,172⟩]],[[⟨983,0,0,0,181⟩],[⟨983,0,0,0,181⟩]],[[⟨983,0,0,0,274⟩]]]⟩,⟨1979,[]⟩,⟨1987,[]⟩,⟨1993,[]⟩,⟨1997,[]⟩,⟨1999,[]⟩,⟨2003,[]⟩,⟨2011,[]⟩,⟨2017,[]⟩,⟨2027,[[[⟨1009,0,0,0,49⟩],[⟨1013,0,0,0,49⟩]]]⟩,⟨2029,[]⟩,⟨2039,[[[⟨677,0,0,0,49⟩],[⟨1019,0,0,0,49⟩]]]⟩,⟨2053,[[[⟨1021,0,0,0,49⟩],[⟨1021,0,0,0,49⟩],[⟨1021,0,0,0,49⟩],[⟨683,0,0,0,49⟩],[⟨683,0,0,0,49⟩],[⟨683,0,0,0,49⟩]],[[⟨1021,0,0,0,109⟩],[⟨1021,0,0,0,109⟩]],[[⟨1021,0,0,0,118⟩]]]⟩,⟨2063,[[[⟨257,0,0,0,49⟩],[⟨1031,0,0,0,49⟩]]]⟩,⟨2069,[]⟩,⟨2081,[[[⟨691,0,0,0,49⟩],[⟨1039,0,0,0,49⟩],[⟨1039,0,0,0,49⟩],[⟨1039,0,0,0,49⟩]]]⟩,⟨2083,[]⟩,⟨2087,[]⟩,⟨2089,[]⟩,⟨2099,[[[⟨523,0,0,0,49⟩],[⟨1049,0,0,0,49⟩]]]⟩,⟨2111,[[[⟨1051,0,0,0,49⟩],[⟨1051,0,0,0,49⟩],[⟨1051,0,0,0,49⟩],[⟨701,0,0,0,49⟩]]]⟩,⟨2113,[]⟩,⟨2129,[[[⟨353,0,0,0,49⟩],[⟨1061,0,0,0,49⟩],[⟨1061,0,0,0,49⟩],[⟨1061,0,0,0,49⟩],[⟨1061,0,0,0,49⟩],[⟨1063,0,0,0,49⟩],[⟨1063,0,0,0,49⟩],[⟨1063,0,0,0,49⟩]],[[⟨1061,0,0,0,109⟩],[⟨1063,0,0,0,109⟩],[⟨1063,0,0,0,109⟩],[⟨1063,0,0,0,109⟩]],[[⟨1063,0,0,0,118⟩],[⟨1063,0,0,0,118⟩],[⟨1063,0,0,0,118⟩]],[[⟨1063,0,0,0,127⟩],[⟨1063,0,0,0,127⟩]],[[⟨1063,0,0,0,136⟩]]]⟩,⟨2131,[]⟩,⟨2137,[]⟩,⟨2141,[]⟩,⟨2143,[]⟩,⟨2153,[[[⟨307,0,0,0,49⟩],[⟨307,0,0,0,49⟩]]]⟩,⟨2161,[]⟩,⟨2179,[[[⟨541,0,0,0,49⟩],[⟨541,0,0,0,49⟩],[⟨541,0,0,0,49⟩],[⟨433,0,0,0,49⟩],[⟨271,0,0,0,49⟩],[⟨1087,0,0,0,49⟩],[⟨1087,0,0,0,49⟩],[⟨1087,0,0,0,49⟩],[⟨1087,0,0,0,49⟩],[⟨1087,0,0,0,49⟩]],[[⟨541,0,0,0,109⟩],[⟨1087,0,0,0,109⟩],[⟨1087,0,0,0,109⟩],[⟨1087,0,0,0,109⟩],[⟨1087,0,0,0,109⟩],[⟨1087,0,0,0,109⟩]],[[⟨1087,0,0,0,118⟩],[⟨1087,0,0,0,118⟩],[⟨1087,0,0,0,118⟩],[⟨1087,0,0,0,118⟩],[⟨1087,0,0,0,118⟩]],[[⟨1087,0,0,0,127⟩],[⟨1087,0,0,0,127⟩],[⟨1087,0,0,0,127⟩],[⟨1087,0,0,0,127⟩]],[[⟨1087,0,0,0,136⟩],[⟨1087,0,0,0,136⟩],[⟨1087,0,0,0,136⟩]],[[⟨1087,0,0,0,145⟩],[⟨1087,0,0,0,145⟩]],[[⟨1087,0,0,0,154⟩]]]⟩,⟨2203,[[[⟨1093,0,0,0,49⟩],[⟨1093,0,0,0,49⟩],[⟨1093,0,0,0,49⟩],[⟨1093,0,0,0,49⟩],[⟨1093,0,0,0,49⟩],[⟨1093,0,0,0,49⟩],[⟨1093,0,0,0,49⟩],[⟨1097,0,0,0,49⟩],[⟨1097,0,0,0,49⟩],[⟨1097,0,0,0,49⟩],[⟨1097,0,0,0,49⟩],[⟨1097,0,0,0,49⟩],[⟨1097,0,0,0,49⟩],[⟨1097,0,0,0,49⟩],[⟨1097,0,0,0,49⟩],[⟨733,0,0,0,49⟩]],[[⟨1093,0,0,0,109⟩],[⟨1093,0,0,0,109⟩],[⟨1093,0,0,0,109⟩],[⟨1097,0,0,0,109⟩],[⟨1097,0,0,0,109⟩],[⟨1097,0,0,0,109⟩],[⟨1097,0,0,0,109⟩],[⟨1097,0,0,0,109⟩],[⟨1097,0,0,0,109⟩],[⟨1097,0,0,0,109⟩],[⟨1097,0,0,0,109⟩],[⟨1097,0,0,0,109⟩]],[[⟨1093,0,0,0,118⟩],[⟨1093,0,0,0,118⟩],[⟨1097,0,0,0,118⟩],[⟨1097,0,0,0,118⟩],[⟨1097,0,0,0,118⟩],[⟨1097,0,0,0,118⟩],[⟨1097,0,0,0,118⟩],[⟨1097,0,0,0,118⟩],[⟨1097,0,0,0,118⟩],[⟨1097,0,0,0,118⟩],[⟨1097,0,0,0,118⟩]],[[⟨1093,0,0,0,127⟩],[⟨1097,0,0,0,127⟩],[⟨1097,0,0,0,127⟩],[⟨1097,0,0,0,127⟩],[⟨1097,0,0,0,127⟩],[⟨1097,0,0,0,127⟩],[⟨1097,0,0,0,127⟩],[⟨1097,0,0,0,127⟩],[⟨1097,0,0,0,127⟩],[⟨1097,0,0,0,127⟩]],[[⟨1097,0,0,0,136⟩],[⟨1097,0,0,0,136⟩],[⟨1097,0,0,0,136⟩],[⟨1097,0,0,0,136⟩],[⟨1097,0,0,0,136⟩],[⟨1097,0,0,0,136⟩],[⟨1097,0,0,0,136⟩],[⟨1097,0,0,0,136⟩],[⟨1097,0,0,0,136⟩]],[[⟨1097,0,0,0,145⟩],[⟨1097,0,0,0,145⟩],[⟨1097,0,0,0,145⟩],[⟨1097,0,0,0,145⟩],[⟨1097,0,0,0,145⟩],[⟨1097,0,0,0,145⟩],[⟨1097,0,0,0,145⟩],[⟨1097,0,0,0,145⟩]],[[⟨1097,0,0,0,154⟩],[⟨1097,0,0,0,154⟩],[⟨1097,0,0,0,154⟩],[⟨1097,0,0,0,154⟩],[⟨1097,0,0,0,154⟩],[⟨1097,0,0,0,154⟩],[⟨1097,0,0,0,154⟩]],[[⟨1097,0,0,0,163⟩],[⟨1097,0,0,0,163⟩],[⟨1097,0,0,0,163⟩],[⟨1097,0,0,0,163⟩],[⟨1097,0,0,0,163⟩],[⟨1097,0,0,0,163⟩]],[[⟨1097,0,0,0,172⟩],[⟨1097,0,0,0,172⟩],[⟨1097,0,0,0,172⟩],[⟨1097,0,0,0,172⟩],[⟨1097,0,0,0,172⟩]],[[⟨1097,0,0,0,181⟩],[⟨1097,0,0,0,181⟩],[⟨1097,0,0,0,181⟩],[⟨1097,0,0,0,181⟩]],[[⟨1097,0,0,0,274⟩],[⟨1097,0,0,0,274⟩],[⟨1097,0,0,0,274⟩]],[[⟨1097,0,0,0,287⟩],[⟨1097,0,0,0,287⟩]],[[⟨1097,0,0,0,300⟩]]]⟩,⟨2207,[]⟩,⟨2213,[]⟩,⟨2221,[]⟩,⟨2237,[[[⟨743,0,0,0,49⟩],[⟨743,0,0,0,49⟩],[⟨743,0,0,0,49⟩],[⟨743,0,0,0,49⟩],[⟨743,0,0,0,49⟩],[⟨1117,0,0,0,49⟩],[⟨1117,0,0,0,49⟩],[⟨1117,0,0,0,49⟩]],[[⟨743,0,0,0,109⟩],[⟨1117,0,0,0,109⟩],[⟨1117,0,0,0,109⟩],[⟨1117,0,0,0,109⟩]],[[⟨1117,0,0,0,118⟩],[⟨1117,0,0,0,118⟩],[⟨1117,0,0,0,118⟩]],[[⟨1117,0,0,0,127⟩],[⟨1117,0,0,0,127⟩]],[[⟨1117,0,0,0,136⟩]]]⟩,⟨2239,[]⟩,⟨2243,[]⟩,⟨2251,[]⟩,⟨2267,[[[⟨1129,0,0,0,49⟩],[⟨1129,0,0,0,49⟩],[⟨1129,0,0,0,49⟩],[⟨1129,0,0,0,49⟩],[⟨1129,0,0,0,49⟩],[⟨1129,0,0,0,49⟩],[⟨1129,0,0,0,49⟩],[⟨283,0,0,0,49⟩]],[[⟨1129,0,0,0,109⟩],[⟨1129,0,0,0,109⟩],[⟨1129,0,0,0,109⟩],[⟨1129,0,0,0,109⟩]],[[⟨1129,0,0,0,118⟩],[⟨1129,0,0,0,118⟩],[⟨1129,0,0,0,118⟩]],[[⟨1129,0,0,0,127⟩],[⟨1129,0,0,0,127⟩]],[[⟨1129,0,0,0,136⟩]]]⟩,⟨2269,[]⟩,⟨2273,[]⟩,⟨2281,[]⟩,⟨2287,[]⟩,⟨2293,[]⟩,⟨2297,[]⟩,⟨2309,[]⟩,⟨2311,[]⟩,⟨2333,[[[⟨773,0,0,0,109⟩],[⟨773,0,0,0,109⟩],[⟨773,0,0,0,109⟩],[⟨1163,0,0,0,109⟩],[⟨1163,0,0,0,109⟩],[⟨1163,0,0,0,109⟩],[⟨1163,0,0,0,109⟩],[⟨1163,0,0,0,109⟩],[⟨1163,0,0,0,109⟩],[⟨1163,0,0,0,109⟩]],[[⟨773,0,0,0,127⟩],[⟨1163,0,0,0,127⟩],[⟨1163,0,0,0,127⟩],[⟨1163,0,0,0,127⟩],[⟨1163,0,0,0,127⟩],[⟨1163,0,0,0,127⟩],[⟨1163,0,0,0,127⟩],[⟨1163,0,0,0,127⟩]],[[⟨1163,0,0,0,136⟩],[⟨1163,0,0,0,136⟩],[⟨1163,0,0,0,136⟩],[⟨1163,0,0,0,136⟩],[⟨1163,0,0,0,136⟩],[⟨1163,0,0,0,136⟩],[⟨1163,0,0,0,136⟩]],[[⟨1163,0,0,0,145⟩],[⟨1163,0,0,0,145⟩],[⟨1163,0,0,0,145⟩],[⟨1163,0,0,0,145⟩],[⟨1163,0,0,0,145⟩],[⟨1163,0,0,0,145⟩]],[[⟨1163,0,0,0,154⟩],[⟨1163,0,0,0,154⟩],[⟨1163,0,0,0,154⟩],[⟨1163,0,0,0,154⟩],[⟨1163,0,0,0,154⟩]],[[⟨1163,0,0,0,163⟩],[⟨1163,0,0,0,163⟩],[⟨1163,0,0,0,163⟩],[⟨1163,0,0,0,163⟩]],[[⟨1163,0,0,0,172⟩],[⟨1163,0,0,0,172⟩],[⟨1163,0,0,0,172⟩]],[[⟨1163,0,0,0,181⟩],[⟨1163,0,0,0,181⟩]],[[⟨1163,0,0,0,274⟩]]]⟩,⟨2339,[]⟩,⟨2341,[]⟩,⟨2347,[]⟩,⟨2351,[]⟩,⟨2357,[]⟩,⟨2371,[[[⟨1181,0,0,0,109⟩],[⟨1181,0,0,0,109⟩]]]⟩,⟨2377,[]⟩,⟨2381,[]⟩,⟨2383,[]⟩,⟨2389,[]⟩,⟨2393,[]⟩,⟨2399,[]⟩,⟨2411,[]⟩,⟨2417,[]⟩,⟨2423,[]⟩,⟨2437,[[[⟨1217,0,0,0,109⟩],[⟨1217,0,0,0,109⟩]]]⟩,⟨2441,[]⟩,⟨2447,[]⟩,⟨2459,[]⟩,⟨2467,[]⟩,⟨2473,[]⟩,⟨2477,[]⟩,⟨2503,[[[⟨829,0,0,0,109⟩],[⟨829,0,0,0,109⟩],[⟨829,0,0,0,109⟩],[⟨829,0,0,0,109⟩],[⟨829,0,0,0,109⟩],[⟨829,0,0,0,109⟩],[⟨829,0,0,0,109⟩],[⟨829,0,0,0,109⟩],[⟨829,0,0,0,109⟩],[⟨1249,0,0,0,109⟩],[⟨1249,0,0,0,109⟩],[⟨1249,0,0,0,109⟩],[⟨1249,0,0,0,109⟩],[⟨1249,0,0,0,109⟩]],[[⟨829,0,0,0,127⟩],[⟨829,0,0,0,127⟩],[⟨829,0,0,0,127⟩],[⟨829,0,0,0,127⟩],[⟨829,0,0,0,127⟩],[⟨829,0,0,0,127⟩],[⟨829,0,0,0,127⟩],[⟨1249,0,0,0,127⟩],[⟨1249,0,0,0,127⟩],[⟨1249,0,0,0,127⟩],[⟨1249,0,0,0,127⟩],[⟨1249,0,0,0,127⟩]],[[⟨829,0,0,0,136⟩],[⟨829,0,0,0,136⟩],[⟨829,0,0,0,136⟩],[⟨829,0,0,0,136⟩],[⟨829,0,0,0,136⟩],[⟨829,0,0,0,136⟩],[⟨1249,0,0,0,136⟩],[⟨1249,0,0,0,136⟩],[⟨1249,0,0,0,136⟩],[⟨1249,0,0,0,136⟩],[⟨1249,0,0,0,136⟩]],[[⟨829,0,0,0,145⟩],[⟨829,0,0,0,145⟩],[⟨829,0,0,0,145⟩],[⟨829,0,0,0,145⟩],[⟨829,0,0,0,145⟩],[⟨1249,0,0,0,145⟩],[⟨1249,0,0,0,145⟩],[⟨1249,0,0,0,145⟩],[⟨1249,0,0,0,145⟩],[⟨1249,0,0,0,145⟩]],[[⟨829,0,0,0,163⟩],[⟨829,0,0,0,163⟩],[⟨829,0,0,0,163⟩],[⟨1249,0,0,0,163⟩],[⟨1249,0,0,0,163⟩],[⟨1249,0,0,0,163⟩],[⟨1249,0,0,0,163⟩],[⟨1249,0,0,0,163⟩]],[[⟨829,0,0,0,172⟩],[⟨829,0,0,0,172⟩],[⟨1249,0,0,0,172⟩],[⟨1249,0,0,0,172⟩],[⟨1249,0,0,0,172⟩],[⟨1249,0,0,0,172⟩],[⟨1249,0,0,0,172⟩]],[[⟨829,0,0,0,181⟩],[⟨1249,0,0,0,181⟩],[⟨1249,0,0,0,181⟩],[⟨1249,0,0,0,181⟩],[⟨1249,0,0,0,181⟩],[⟨1249,0,0,0,181⟩]],[[⟨1249,0,0,0,274⟩],[⟨1249,0,0,0,274⟩],[⟨1249,0,0,0,274⟩],[⟨1249,0,0,0,274⟩],[⟨1249,0,0,0,274⟩]],[[⟨1249,0,0,0,287⟩],[⟨1249,0,0,0,287⟩],[⟨1249,0,0,0,287⟩],[⟨1249,0,0,0,287⟩]],[[⟨1249,0,0,0,300⟩],[⟨1249,0,0,0,300⟩],[⟨1249,0,0,0,300⟩]],[[⟨1249,0,0,0,313⟩],[⟨1249,0,0,0,313⟩]],[[⟨1249,0,0,0,326⟩]]]⟩,⟨2521,[[[⟨503,0,0,0,109⟩],[⟨503,0,0,0,109⟩],[⟨839,0,0,0,109⟩],[⟨1259,0,0,0,109⟩],[⟨1259,0,0,0,109⟩],[⟨1259,0,0,0,109⟩]],[[⟨839,0,0,0,127⟩],[⟨1259,0,0,0,127⟩],[⟨1259,0,0,0,127⟩],[⟨1259,0,0,0,127⟩]],[[⟨1259,0,0,0,136⟩],[⟨1259,0,0,0,136⟩],[⟨1259,0,0,0,136⟩]],[[⟨1259,0,0,0,145⟩],[⟨1259,0,0,0,145⟩]]]⟩,⟨2531,[]⟩,⟨2539,[]⟩,⟨2543,[]⟩,⟨2549,[]⟩,⟨2551,[]⟩,⟨2557,[]⟩,⟨2579,[[[⟨1283,0,0,0,109⟩],[⟨1283,0,0,0,109⟩],[⟨1283,0,0,0,109⟩],[⟨1283,0,0,0,109⟩],[⟨1283,0,0,0,109⟩],[⟨1283,0,0,0,109⟩],[⟨1283,0,0,0,109⟩],[⟨1283,0,0,0,109⟩],[⟨1283,0,0,0,109⟩],[⟨1289,0,0,0,109⟩]],[[⟨1283,0,0,0,127⟩],[⟨1283,0,0,0,127⟩],[⟨1283,0,0,0,127⟩],[⟨1283,0,0,0,127⟩],[⟨1283,0,0,0,127⟩],[⟨1283,0,0,0,127⟩],[⟨1283,0,0,0,127⟩],[⟨1289,0,0,0,127⟩]],[[⟨1283,0,0,0,136⟩],[⟨1283,0,0,0,136⟩],[⟨1283,0,0,0,136⟩],[⟨1283,0,0,0,136⟩],[⟨1283,0,0,0,136⟩],[⟨1283,0,0,0,136⟩],[⟨1289,0,0,0,136⟩]],[[⟨1283,0,0,0,145⟩],[⟨1283,0,0,0,145⟩],[⟨1283,0,0,0,145⟩],[⟨1283,0,0,0,145⟩],[⟨1283,0,0,0,145⟩],[⟨1289,0,0,0,145⟩]],[[⟨1283,0,0,0,163⟩],[⟨1283,0,0,0,163⟩],[⟨1283,0,0,0,163⟩],[⟨1289,0,0,0,163⟩]],[[⟨1283,0,0,0,172⟩],[⟨1283,0,0,0,172⟩],[⟨1289,0,0,0,172⟩]],[[⟨1283,0,0,0,181⟩],[⟨1289,0,0,0,181⟩]],[[⟨1289,0,0,0,274⟩]]]⟩,⟨2591,[]⟩,⟨2593,[]⟩,⟨2609,[[[⟨1301,0,0,0,109⟩],[⟨1303,0,0,0,109⟩],[⟨1303,0,0,0,109⟩],[⟨1303,0,0,0,109⟩]],[[⟨1303,0,0,0,127⟩],[⟨1303,0,0,0,127⟩]],[[⟨1303,0,0,0,136⟩]]]⟩,⟨2617,[]⟩,⟨2621,[]⟩,⟨2633,[]⟩,⟨2647,[[[⟨1321,0,0,0,109⟩],[⟨1321,0,0,0,109⟩]]]⟩,⟨2657,[]⟩,⟨2659,[]⟩]) (q := 1879) (stop := 2659) (primeBool_sound (n := 1879) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk384 {i n j : ℕ} (hi : 1 ≤ i) (hl : 2659 ≤ n) (hu : n < 3433) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨2663,[]⟩,⟨2671,[]⟩,⟨2677,[]⟩,⟨2683,[]⟩,⟨2687,[]⟩,⟨2689,[]⟩,⟨2693,[]⟩,⟨2699,[]⟩,⟨2707,[]⟩,⟨2711,[]⟩,⟨2713,[]⟩,⟨2719,[]⟩,⟨2729,[]⟩,⟨2731,[]⟩,⟨2741,[]⟩,⟨2749,[]⟩,⟨2753,[]⟩,⟨2767,[[[⟨1381,0,0,0,109⟩],[⟨1381,0,0,0,109⟩]]]⟩,⟨2777,[]⟩,⟨2789,[]⟩,⟨2791,[]⟩,⟨2797,[]⟩,⟨2801,[]⟩,⟨2803,[]⟩,⟨2819,[[[⟨937,0,0,0,109⟩],[⟨937,0,0,0,109⟩],[⟨937,0,0,0,109⟩],[⟨1409,0,0,0,109⟩]],[[⟨937,0,0,0,127⟩],[⟨1409,0,0,0,127⟩]],[[⟨1409,0,0,0,136⟩]]]⟩,⟨2833,[[[⟨941,0,0,0,109⟩],[⟨941,0,0,0,109⟩]]]⟩,⟨2837,[]⟩,⟨2843,[]⟩,⟨2851,[]⟩,⟨2857,[]⟩,⟨2861,[]⟩,⟨2879,[[[⟨1433,0,0,0,109⟩],[⟨1433,0,0,0,109⟩],[⟨1433,0,0,0,109⟩],[⟨1433,0,0,0,109⟩],[⟨1433,0,0,0,109⟩],[⟨1439,0,0,0,109⟩]],[[⟨1433,0,0,0,127⟩],[⟨1433,0,0,0,127⟩],[⟨1433,0,0,0,127⟩],[⟨1439,0,0,0,127⟩]],[[⟨1433,0,0,0,136⟩],[⟨1433,0,0,0,136⟩],[⟨1439,0,0,0,136⟩]]]⟩,⟨2887,[]⟩,⟨2897,[]⟩,⟨2903,[]⟩,⟨2909,[]⟩,⟨2917,[]⟩,⟨2927,[]⟩,⟨2939,[]⟩,⟨2953,[[[⟨1471,0,0,0,109⟩],[⟨1471,0,0,0,109⟩]]]⟩,⟨2957,[]⟩,⟨2963,[]⟩,⟨2969,[]⟩,⟨2971,[]⟩,⟨2999,[[[⟨1489,0,0,0,109⟩],[⟨1489,0,0,0,109⟩],[⟨1489,0,0,0,109⟩],[⟨1493,0,0,0,109⟩],[⟨1493,0,0,0,109⟩],[⟨1493,0,0,0,109⟩],[⟨1493,0,0,0,109⟩],[⟨1493,0,0,0,109⟩],[⟨1493,0,0,0,109⟩],[⟨1493,0,0,0,109⟩],[⟨1493,0,0,0,109⟩],[⟨1493,0,0,0,109⟩],[⟨1493,0,0,0,109⟩],[⟨1493,0,0,0,109⟩],[⟨1493,0,0,0,109⟩],[⟨1499,0,0,0,109⟩]],[[⟨1489,0,0,0,127⟩],[⟨1493,0,0,0,127⟩],[⟨1493,0,0,0,127⟩],[⟨1493,0,0,0,127⟩],[⟨1493,0,0,0,127⟩],[⟨1493,0,0,0,127⟩],[⟨1493,0,0,0,127⟩],[⟨1493,0,0,0,127⟩],[⟨1493,0,0,0,127⟩],[⟨1493,0,0,0,127⟩],[⟨1493,0,0,0,127⟩],[⟨1493,0,0,0,127⟩],[⟨1493,0,0,0,127⟩],[⟨1499,0,0,0,127⟩]],[[⟨1493,0,0,0,136⟩],[⟨1493,0,0,0,136⟩],[⟨1493,0,0,0,136⟩],[⟨1493,0,0,0,136⟩],[⟨1493,0,0,0,136⟩],[⟨1493,0,0,0,136⟩],[⟨1493,0,0,0,136⟩],[⟨1493,0,0,0,136⟩],[⟨1493,0,0,0,136⟩],[⟨1493,0,0,0,136⟩],[⟨1493,0,0,0,136⟩],[⟨1493,0,0,0,136⟩],[⟨1499,0,0,0,136⟩]],[[⟨1493,0,0,0,163⟩],[⟨1493,0,0,0,163⟩],[⟨1493,0,0,0,163⟩],[⟨1493,0,0,0,163⟩],[⟨1493,0,0,0,163⟩],[⟨1493,0,0,0,163⟩],[⟨1493,0,0,0,163⟩],[⟨1493,0,0,0,163⟩],[⟨1493,0,0,0,163⟩],[⟨1499,0,0,0,163⟩]],[[⟨1493,0,0,0,172⟩],[⟨1493,0,0,0,172⟩],[⟨1493,0,0,0,172⟩],[⟨1493,0,0,0,172⟩],[⟨1493,0,0,0,172⟩],[⟨1493,0,0,0,172⟩],[⟨1493,0,0,0,172⟩],[⟨1493,0,0,0,172⟩],[⟨1499,0,0,0,172⟩]],[[⟨1493,0,0,0,181⟩],[⟨1493,0,0,0,181⟩],[⟨1493,0,0,0,181⟩],[⟨1493,0,0,0,181⟩],[⟨1493,0,0,0,181⟩],[⟨1493,0,0,0,181⟩],[⟨1493,0,0,0,181⟩],[⟨1499,0,0,0,181⟩]],[[⟨1493,0,0,0,274⟩],[⟨1493,0,0,0,274⟩],[⟨1493,0,0,0,274⟩],[⟨1493,0,0,0,274⟩],[⟨1493,0,0,0,274⟩],[⟨1493,0,0,0,274⟩],[⟨1499,0,0,0,274⟩]],[[⟨1493,0,0,0,287⟩],[⟨1493,0,0,0,287⟩],[⟨1493,0,0,0,287⟩],[⟨1493,0,0,0,287⟩],[⟨1493,0,0,0,287⟩],[⟨1499,0,0,0,287⟩]],[[⟨1493,0,0,0,300⟩],[⟨1493,0,0,0,300⟩],[⟨1493,0,0,0,300⟩],[⟨1493,0,0,0,300⟩],[⟨1499,0,0,0,300⟩]],[[⟨1493,0,0,0,313⟩],[⟨1493,0,0,0,313⟩],[⟨1493,0,0,0,313⟩],[⟨1499,0,0,0,313⟩]],[[⟨1493,0,0,0,326⟩],[⟨1493,0,0,0,326⟩],[⟨1499,0,0,0,326⟩]],[[⟨1493,0,0,0,339⟩],[⟨1499,0,0,0,339⟩]],[[⟨1499,0,0,0,352⟩]]]⟩,⟨3001,[]⟩,⟨3011,[]⟩,⟨3019,[]⟩,⟨3023,[]⟩,⟨3037,[[[⟨1009,0,0,0,109⟩],[⟨1009,0,0,0,109⟩]]]⟩,⟨3041,[]⟩,⟨3049,[]⟩,⟨3061,[]⟩,⟨3067,[]⟩,⟨3079,[]⟩,⟨3083,[]⟩,⟨3089,[]⟩,⟨3109,[[[⟨1549,0,0,0,127⟩],[⟨1549,0,0,0,127⟩],[⟨1549,0,0,0,127⟩],[⟨1553,0,0,0,127⟩],[⟨1553,0,0,0,127⟩],[⟨1553,0,0,0,127⟩]],[[⟨1549,0,0,0,136⟩],[⟨1549,0,0,0,136⟩],[⟨1553,0,0,0,136⟩],[⟨1553,0,0,0,136⟩],[⟨1553,0,0,0,136⟩]],[[⟨1553,0,0,0,163⟩],[⟨1553,0,0,0,163⟩]],[[⟨1553,0,0,0,172⟩]]]⟩,⟨3119,[]⟩,⟨3121,[]⟩,⟨3137,[[[⟨1567,0,0,0,127⟩],[⟨1567,0,0,0,127⟩]],[[⟨1567,0,0,0,136⟩]]]⟩,⟨3163,[[[⟨1571,0,0,0,127⟩],[⟨1571,0,0,0,127⟩],[⟨1571,0,0,0,127⟩],[⟨1571,0,0,0,127⟩],[⟨1571,0,0,0,127⟩],[⟨1051,0,0,0,127⟩],[⟨1051,0,0,0,127⟩],[⟨1579,0,0,0,127⟩],[⟨1579,0,0,0,127⟩],[⟨1579,0,0,0,127⟩],[⟨1579,0,0,0,127⟩],[⟨1579,0,0,0,127⟩]],[[⟨1571,0,0,0,136⟩],[⟨1571,0,0,0,136⟩],[⟨1571,0,0,0,136⟩],[⟨1571,0,0,0,136⟩],[⟨1571,0,0,0,136⟩],[⟨1051,0,0,0,136⟩],[⟨1579,0,0,0,136⟩],[⟨1579,0,0,0,136⟩],[⟨1579,0,0,0,136⟩],[⟨1579,0,0,0,136⟩],[⟨1579,0,0,0,136⟩]],[[⟨1571,0,0,0,163⟩],[⟨1571,0,0,0,163⟩],[⟨1571,0,0,0,163⟩],[⟨1579,0,0,0,163⟩],[⟨1579,0,0,0,163⟩],[⟨1579,0,0,0,163⟩],[⟨1579,0,0,0,163⟩],[⟨1579,0,0,0,163⟩]],[[⟨1571,0,0,0,172⟩],[⟨1571,0,0,0,172⟩],[⟨1579,0,0,0,172⟩],[⟨1579,0,0,0,172⟩],[⟨1579,0,0,0,172⟩],[⟨1579,0,0,0,172⟩],[⟨1579,0,0,0,172⟩]],[[⟨1571,0,0,0,181⟩],[⟨1579,0,0,0,181⟩],[⟨1579,0,0,0,181⟩],[⟨1579,0,0,0,181⟩],[⟨1579,0,0,0,181⟩],[⟨1579,0,0,0,181⟩]],[[⟨1579,0,0,0,274⟩],[⟨1579,0,0,0,274⟩],[⟨1579,0,0,0,274⟩],[⟨1579,0,0,0,274⟩],[⟨1579,0,0,0,274⟩]],[[⟨1579,0,0,0,287⟩],[⟨1579,0,0,0,287⟩],[⟨1579,0,0,0,287⟩],[⟨1579,0,0,0,287⟩]],[[⟨1579,0,0,0,300⟩],[⟨1579,0,0,0,300⟩],[⟨1579,0,0,0,300⟩]],[[⟨1579,0,0,0,313⟩],[⟨1579,0,0,0,313⟩]],[[⟨1579,0,0,0,326⟩]]]⟩,⟨3167,[]⟩,⟨3169,[]⟩,⟨3181,[]⟩,⟨3187,[]⟩,⟨3191,[]⟩,⟨3203,[]⟩,⟨3209,[]⟩,⟨3217,[]⟩,⟨3221,[]⟩,⟨3229,[]⟩,⟨3251,[[[⟨1621,0,0,0,127⟩],[⟨1621,0,0,0,127⟩],[⟨1621,0,0,0,127⟩],[⟨1621,0,0,0,127⟩],[⟨1621,0,0,0,127⟩],[⟨1621,0,0,0,127⟩],[⟨1621,0,0,0,127⟩],[⟨1621,0,0,0,127⟩]],[[⟨1621,0,0,0,136⟩],[⟨1621,0,0,0,136⟩],[⟨1621,0,0,0,136⟩],[⟨1621,0,0,0,136⟩],[⟨1621,0,0,0,136⟩],[⟨1621,0,0,0,136⟩],[⟨1621,0,0,0,136⟩]],[[⟨1621,0,0,0,163⟩],[⟨1621,0,0,0,163⟩],[⟨1621,0,0,0,163⟩],[⟨1621,0,0,0,163⟩]],[[⟨1621,0,0,0,172⟩],[⟨1621,0,0,0,172⟩],[⟨1621,0,0,0,172⟩]],[[⟨1621,0,0,0,181⟩],[⟨1621,0,0,0,181⟩]],[[⟨1621,0,0,0,274⟩]]]⟩,⟨3253,[]⟩,⟨3257,[]⟩,⟨3259,[]⟩,⟨3271,[]⟩,⟨3299,[[[⟨1637,0,0,0,127⟩],[⟨1637,0,0,0,127⟩],[⟨1637,0,0,0,127⟩],[⟨1093,0,0,0,127⟩],[⟨1093,0,0,0,127⟩],[⟨1093,0,0,0,127⟩],[⟨1097,0,0,0,127⟩],[⟨1097,0,0,0,127⟩],[⟨1097,0,0,0,127⟩],[⟨1097,0,0,0,127⟩],[⟨1097,0,0,0,127⟩],[⟨1097,0,0,0,127⟩],[⟨1097,0,0,0,127⟩],[⟨1097,0,0,0,127⟩]],[[⟨1637,0,0,0,136⟩],[⟨1637,0,0,0,136⟩],[⟨1637,0,0,0,136⟩],[⟨1093,0,0,0,136⟩],[⟨1093,0,0,0,136⟩],[⟨1097,0,0,0,136⟩],[⟨1097,0,0,0,136⟩],[⟨1097,0,0,0,136⟩],[⟨1097,0,0,0,136⟩],[⟨1097,0,0,0,136⟩],[⟨1097,0,0,0,136⟩],[⟨1097,0,0,0,136⟩],[⟨1097,0,0,0,136⟩]],[[⟨1637,0,0,0,163⟩],[⟨1637,0,0,0,163⟩],[⟨1637,0,0,0,163⟩],[⟨1097,0,0,0,163⟩],[⟨1097,0,0,0,163⟩],[⟨1097,0,0,0,163⟩],[⟨1097,0,0,0,163⟩],[⟨1097,0,0,0,163⟩],[⟨1097,0,0,0,163⟩],[⟨1097,0,0,0,163⟩]],[[⟨1637,0,0,0,172⟩],[⟨1637,0,0,0,172⟩],[⟨1637,0,0,0,172⟩],[⟨1097,0,0,0,172⟩],[⟨1097,0,0,0,172⟩],[⟨1097,0,0,0,172⟩],[⟨1097,0,0,0,172⟩],[⟨1097,0,0,0,172⟩],[⟨1097,0,0,0,172⟩]],[[⟨1637,0,0,0,181⟩],[⟨1637,0,0,0,181⟩],[⟨1637,0,0,0,181⟩],[⟨1097,0,0,0,181⟩],[⟨1097,0,0,0,181⟩],[⟨1097,0,0,0,181⟩],[⟨1097,0,0,0,181⟩],[⟨1097,0,0,0,181⟩]],[[⟨1637,0,0,0,274⟩],[⟨1637,0,0,0,274⟩],[⟨1637,0,0,0,274⟩],[⟨1097,0,0,0,274⟩],[⟨1097,0,0,0,274⟩],[⟨1097,0,0,0,274⟩],[⟨1097,0,0,0,274⟩]],[[⟨1637,0,0,0,287⟩],[⟨1637,0,0,0,287⟩],[⟨1637,0,0,0,287⟩],[⟨1097,0,0,0,287⟩],[⟨1097,0,0,0,287⟩],[⟨1097,0,0,0,287⟩]],[[⟨1637,0,0,0,300⟩],[⟨1637,0,0,0,300⟩],[⟨1637,0,0,0,300⟩],[⟨1097,0,0,0,300⟩],[⟨1097,0,0,0,300⟩]],[[⟨1637,0,0,0,313⟩],[⟨1637,0,0,0,313⟩],[⟨1637,0,0,0,313⟩],[⟨1097,0,0,0,313⟩]],[[⟨1637,0,0,0,326⟩],[⟨1637,0,0,0,326⟩],[⟨1637,0,0,0,326⟩]],[[⟨1637,0,0,0,339⟩],[⟨1637,0,0,0,339⟩]],[[⟨1637,0,0,0,352⟩]]]⟩,⟨3301,[]⟩,⟨3307,[]⟩,⟨3313,[]⟩,⟨3319,[]⟩,⟨3323,[]⟩,⟨3329,[]⟩,⟨3331,[]⟩,⟨3343,[]⟩,⟨3347,[]⟩,⟨3359,[]⟩,⟨3361,[]⟩,⟨3371,[]⟩,⟨3373,[]⟩,⟨3389,[[[⟨1693,0,0,0,127⟩],[⟨1693,0,0,0,127⟩]],[[⟨1693,0,0,0,136⟩]]]⟩,⟨3391,[]⟩,⟨3407,[[[⟨1699,0,0,0,127⟩],[⟨1699,0,0,0,127⟩]],[[⟨1699,0,0,0,136⟩]]]⟩,⟨3413,[]⟩,⟨3433,[[[⟨1709,0,0,0,127⟩],[⟨1709,0,0,0,127⟩],[⟨1709,0,0,0,127⟩],[⟨1709,0,0,0,127⟩],[⟨1709,0,0,0,127⟩],[⟨857,0,0,0,127⟩]],[[⟨1709,0,0,0,136⟩],[⟨1709,0,0,0,136⟩],[⟨1709,0,0,0,136⟩],[⟨1709,0,0,0,136⟩],[⟨1709,0,0,0,136⟩]],[[⟨1709,0,0,0,163⟩],[⟨1709,0,0,0,163⟩]],[[⟨1709,0,0,0,172⟩]]]⟩]) (q := 2659) (stop := 3433) (primeBool_sound (n := 2659) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk480 {i n j : ℕ} (hi : 1 ≤ i) (hl : 3433 ≤ n) (hu : n < 4217) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨3449,[[[⟨1723,0,0,0,127⟩],[⟨1723,0,0,0,127⟩]],[[⟨1723,0,0,0,136⟩]]]⟩,⟨3457,[]⟩,⟨3461,[]⟩,⟨3463,[]⟩,⟨3467,[]⟩,⟨3469,[]⟩,⟨3491,[[[⟨1741,0,0,0,127⟩],[⟨1741,0,0,0,127⟩],[⟨1741,0,0,0,127⟩],[⟨1741,0,0,0,127⟩],[⟨1741,0,0,0,127⟩],[⟨1741,0,0,0,127⟩],[⟨1741,0,0,0,127⟩],[⟨1741,0,0,0,127⟩]],[[⟨1741,0,0,0,136⟩],[⟨1741,0,0,0,136⟩],[⟨1741,0,0,0,136⟩],[⟨1741,0,0,0,136⟩],[⟨1741,0,0,0,136⟩],[⟨1741,0,0,0,136⟩],[⟨1741,0,0,0,136⟩]],[[⟨1741,0,0,0,163⟩],[⟨1741,0,0,0,163⟩],[⟨1741,0,0,0,163⟩],[⟨1741,0,0,0,163⟩]],[[⟨1741,0,0,0,181⟩],[⟨1741,0,0,0,181⟩]],[[⟨1741,0,0,0,274⟩]]]⟩,⟨3499,[]⟩,⟨3511,[]⟩,⟨3517,[]⟩,⟨3527,[]⟩,⟨3529,[]⟩,⟨3533,[]⟩,⟨3539,[]⟩,⟨3541,[]⟩,⟨3547,[]⟩,⟨3557,[]⟩,⟨3559,[]⟩,⟨3571,[]⟩,⟨3581,[]⟩,⟨3583,[]⟩,⟨3593,[]⟩,⟨3607,[]⟩,⟨3613,[]⟩,⟨3617,[]⟩,⟨3623,[]⟩,⟨3631,[]⟩,⟨3637,[]⟩,⟨3643,[]⟩,⟨3659,[[[⟨1823,0,0,0,127⟩],[⟨1823,0,0,0,127⟩]]]⟩,⟨3671,[]⟩,⟨3673,[]⟩,⟨3677,[]⟩,⟨3691,[]⟩,⟨3697,[]⟩,⟨3701,[]⟩,⟨3709,[]⟩,⟨3719,[]⟩,⟨3727,[]⟩,⟨3733,[]⟩,⟨3739,[]⟩,⟨3761,[[[⟨1873,0,0,0,127⟩],[⟨1877,0,0,0,127⟩],[⟨1877,0,0,0,127⟩],[⟨1877,0,0,0,127⟩],[⟨1877,0,0,0,127⟩],[⟨1879,0,0,0,127⟩],[⟨1879,0,0,0,127⟩],[⟨1879,0,0,0,127⟩]],[[⟨1877,0,0,0,163⟩],[⟨1879,0,0,0,163⟩],[⟨1879,0,0,0,163⟩],[⟨1879,0,0,0,163⟩]],[[⟨1879,0,0,0,181⟩],[⟨1879,0,0,0,181⟩]],[[⟨1879,0,0,0,274⟩]]]⟩,⟨3767,[]⟩,⟨3769,[]⟩,⟨3779,[]⟩,⟨3793,[]⟩,⟨3797,[]⟩,⟨3803,[]⟩,⟨3821,[[[⟨1907,0,0,0,127⟩],[⟨1907,0,0,0,127⟩],[⟨1907,0,0,0,127⟩],[⟨1907,0,0,0,127⟩]]]⟩,⟨3823,[]⟩,⟨3833,[]⟩,⟨3847,[]⟩,⟨3851,[]⟩,⟨3853,[]⟩,⟨3863,[]⟩,⟨3877,[]⟩,⟨3881,[]⟩,⟨3889,[]⟩,⟨3907,[[[⟨1951,0,0,0,127⟩],[⟨1951,0,0,0,127⟩],[⟨1951,0,0,0,127⟩],[⟨1951,0,0,0,127⟩]]]⟩,⟨3911,[]⟩,⟨3917,[]⟩,⟨3919,[]⟩,⟨3923,[]⟩,⟨3929,[]⟩,⟨3931,[]⟩,⟨3943,[]⟩,⟨3947,[]⟩,⟨3967,[[[⟨1979,0,0,0,127⟩],[⟨1979,0,0,0,127⟩],[⟨1979,0,0,0,127⟩],[⟨1979,0,0,0,127⟩],[⟨1979,0,0,0,127⟩],[⟨1979,0,0,0,127⟩]],[[⟨1979,0,0,0,163⟩],[⟨1979,0,0,0,163⟩]]]⟩,⟨3989,[[[⟨1987,0,0,0,127⟩],[⟨1987,0,0,0,127⟩],[⟨1987,0,0,0,127⟩],[⟨1987,0,0,0,127⟩],[⟨1987,0,0,0,127⟩],[⟨1993,0,0,0,127⟩],[⟨1993,0,0,0,127⟩],[⟨1993,0,0,0,127⟩]],[[⟨1987,0,0,0,163⟩],[⟨1993,0,0,0,163⟩],[⟨1993,0,0,0,163⟩],[⟨1993,0,0,0,163⟩]],[[⟨1993,0,0,0,181⟩],[⟨1993,0,0,0,181⟩]],[[⟨1993,0,0,0,274⟩]]]⟩,⟨4001,[]⟩,⟨4003,[]⟩,⟨4007,[]⟩,⟨4013,[]⟩,⟨4019,[]⟩,⟨4021,[]⟩,⟨4027,[]⟩,⟨4049,[[[⟨2017,0,0,0,127⟩],[⟨2017,0,0,0,127⟩],[⟨2017,0,0,0,127⟩],[⟨2017,0,0,0,127⟩],[⟨2017,0,0,0,127⟩],[⟨2017,0,0,0,127⟩],[⟨2017,0,0,0,127⟩],[⟨1009,0,0,0,127⟩]],[[⟨2017,0,0,0,163⟩],[⟨2017,0,0,0,163⟩],[⟨2017,0,0,0,163⟩],[⟨2017,0,0,0,163⟩]],[[⟨2017,0,0,0,181⟩],[⟨2017,0,0,0,181⟩]],[[⟨2017,0,0,0,274⟩]]]⟩,⟨4051,[]⟩,⟨4057,[]⟩,⟨4073,[[[⟨2029,0,0,0,127⟩],[⟨677,0,0,0,127⟩]]]⟩,⟨4079,[]⟩,⟨4091,[]⟩,⟨4093,[]⟩,⟨4099,[]⟩,⟨4111,[]⟩,⟨4127,[[[⟨1373,0,0,0,127⟩],[⟨2063,0,0,0,127⟩]]]⟩,⟨4129,[]⟩,⟨4133,[]⟩,⟨4139,[]⟩,⟨4153,[]⟩,⟨4157,[]⟩,⟨4159,[]⟩,⟨4177,[[[⟨2083,0,0,0,127⟩],[⟨2087,0,0,0,127⟩],[⟨2087,0,0,0,127⟩],[⟨2087,0,0,0,127⟩]]]⟩,⟨4201,[[[⟨2089,0,0,0,127⟩],[⟨523,0,0,0,127⟩],[⟨599,0,0,0,127⟩],[⟨599,0,0,0,127⟩],[⟨839,0,0,0,127⟩],[⟨1049,0,0,0,127⟩],[⟨1399,0,0,0,127⟩],[⟨2099,0,0,0,127⟩],[⟨2099,0,0,0,127⟩],[⟨2099,0,0,0,127⟩]],[[⟨2089,0,0,0,181⟩],[⟨2099,0,0,0,181⟩],[⟨2099,0,0,0,181⟩],[⟨2099,0,0,0,181⟩]],[[⟨2099,0,0,0,274⟩],[⟨2099,0,0,0,274⟩],[⟨2099,0,0,0,274⟩]],[[⟨2099,0,0,0,287⟩],[⟨2099,0,0,0,287⟩]],[[⟨2099,0,0,0,300⟩]]]⟩,⟨4211,[]⟩,⟨4217,[]⟩]) (q := 3433) (stop := 4217) (primeBool_sound (n := 3433) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk576 {i n j : ℕ} (hi : 1 ≤ i) (hl : 4217 ≤ n) (hu : n < 5021) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨4219,[]⟩,⟨4229,[]⟩,⟨4231,[]⟩,⟨4241,[]⟩,⟨4243,[]⟩,⟨4253,[]⟩,⟨4259,[]⟩,⟨4261,[]⟩,⟨4271,[]⟩,⟨4273,[]⟩,⟨4283,[]⟩,⟨4289,[]⟩,⟨4297,[]⟩,⟨4327,[[[⟨2153,0,0,0,127⟩],[⟨2153,0,0,0,127⟩],[⟨2153,0,0,0,127⟩],[⟨2153,0,0,0,127⟩],[⟨2153,0,0,0,127⟩],[⟨2153,0,0,0,127⟩],[⟨2153,0,0,0,127⟩],[⟨2153,0,0,0,127⟩],[⟨2153,0,0,0,127⟩],[⟨1439,0,0,0,127⟩],[⟨1439,0,0,0,127⟩],[⟨2161,0,0,0,127⟩],[⟨2161,0,0,0,127⟩],[⟨2161,0,0,0,127⟩],[⟨2161,0,0,0,127⟩],[⟨2161,0,0,0,127⟩]],[[⟨2153,0,0,0,181⟩],[⟨2153,0,0,0,181⟩],[⟨2153,0,0,0,181⟩],[⟨2153,0,0,0,181⟩],[⟨2153,0,0,0,181⟩],[⟨2161,0,0,0,181⟩],[⟨2161,0,0,0,181⟩],[⟨2161,0,0,0,181⟩],[⟨2161,0,0,0,181⟩],[⟨2161,0,0,0,181⟩]],[[⟨2153,0,0,0,274⟩],[⟨2153,0,0,0,274⟩],[⟨2153,0,0,0,274⟩],[⟨2153,0,0,0,274⟩],[⟨2161,0,0,0,274⟩],[⟨2161,0,0,0,274⟩],[⟨2161,0,0,0,274⟩],[⟨2161,0,0,0,274⟩],[⟨2161,0,0,0,274⟩]],[[⟨2153,0,0,0,287⟩],[⟨2153,0,0,0,287⟩],[⟨2153,0,0,0,287⟩],[⟨2161,0,0,0,287⟩],[⟨2161,0,0,0,287⟩],[⟨2161,0,0,0,287⟩],[⟨2161,0,0,0,287⟩],[⟨2161,0,0,0,287⟩]],[[⟨2153,0,0,0,300⟩],[⟨2153,0,0,0,300⟩],[⟨2161,0,0,0,300⟩],[⟨2161,0,0,0,300⟩],[⟨2161,0,0,0,300⟩],[⟨2161,0,0,0,300⟩],[⟨2161,0,0,0,300⟩]],[[⟨2153,0,0,0,313⟩],[⟨2161,0,0,0,313⟩],[⟨2161,0,0,0,313⟩],[⟨2161,0,0,0,313⟩],[⟨2161,0,0,0,313⟩],[⟨2161,0,0,0,313⟩]],[[⟨2161,0,0,0,326⟩],[⟨2161,0,0,0,326⟩],[⟨2161,0,0,0,326⟩],[⟨2161,0,0,0,326⟩],[⟨2161,0,0,0,326⟩]],[[⟨2161,0,0,0,339⟩],[⟨2161,0,0,0,339⟩],[⟨2161,0,0,0,339⟩],[⟨2161,0,0,0,339⟩]],[[⟨2161,0,0,0,352⟩],[⟨2161,0,0,0,352⟩],[⟨2161,0,0,0,352⟩]],[[⟨2161,0,0,0,365⟩],[⟨2161,0,0,0,365⟩]],[[⟨2161,0,0,0,378⟩]]]⟩,⟨4337,[]⟩,⟨4339,[]⟩,⟨4349,[]⟩,⟨4357,[]⟩,⟨4363,[]⟩,⟨4373,[]⟩,⟨4391,[[[⟨1459,0,0,0,127⟩],[⟨1459,0,0,0,127⟩],[⟨1459,0,0,0,127⟩],[⟨1459,0,0,0,127⟩]]]⟩,⟨4397,[]⟩,⟨4409,[]⟩,⟨4421,[]⟩,⟨4423,[]⟩,⟨4441,[[[⟨2213,0,0,0,127⟩],[⟨2213,0,0,0,127⟩],[⟨2213,0,0,0,127⟩],[⟨1109,0,0,0,127⟩]]]⟩,⟨4447,[]⟩,⟨4451,[]⟩,⟨4457,[]⟩,⟨4463,[]⟩,⟨4481,[[[⟨2237,0,0,0,127⟩],[⟨2239,0,0,0,127⟩],[⟨2239,0,0,0,127⟩],[⟨2239,0,0,0,127⟩]]]⟩,⟨4483,[]⟩,⟨4493,[]⟩,⟨4507,[]⟩,⟨4513,[]⟩,⟨4517,[]⟩,⟨4519,[]⟩,⟨4523,[]⟩,⟨4547,[[[⟨2267,0,0,0,127⟩],[⟨2269,0,0,0,127⟩],[⟨2269,0,0,0,127⟩],[⟨2269,0,0,0,127⟩],[⟨2269,0,0,0,127⟩],[⟨2269,0,0,0,127⟩],[⟨2269,0,0,0,127⟩],[⟨2269,0,0,0,127⟩],[⟨2269,0,0,0,127⟩],[⟨2273,0,0,0,127⟩]],[[⟨2269,0,0,0,181⟩],[⟨2269,0,0,0,181⟩],[⟨2269,0,0,0,181⟩],[⟨2273,0,0,0,181⟩]],[[⟨2269,0,0,0,274⟩],[⟨2269,0,0,0,274⟩],[⟨2273,0,0,0,274⟩]],[[⟨2269,0,0,0,287⟩],[⟨2273,0,0,0,287⟩]],[[⟨2273,0,0,0,300⟩]]]⟩,⟨4549,[]⟩,⟨4561,[]⟩,⟨4567,[]⟩,⟨4583,[[[⟨2287,0,0,0,127⟩],[⟨2287,0,0,0,127⟩]]]⟩,⟨4591,[]⟩,⟨4597,[]⟩,⟨4603,[]⟩,⟨4621,[[[⟨1153,0,0,0,127⟩],[⟨2309,0,0,0,127⟩],[⟨2309,0,0,0,127⟩],[⟨2309,0,0,0,127⟩]]]⟩,⟨4637,[[[⟨2311,0,0,0,127⟩],[⟨1543,0,0,0,127⟩]]]⟩,⟨4639,[]⟩,⟨4643,[]⟩,⟨4649,[]⟩,⟨4651,[]⟩,⟨4657,[]⟩,⟨4663,[]⟩,⟨4673,[]⟩,⟨4679,[]⟩,⟨4691,[]⟩,⟨4703,[]⟩,⟨4721,[[[⟨2357,0,0,0,127⟩],[⟨2357,0,0,0,127⟩],[⟨2357,0,0,0,127⟩],[⟨2357,0,0,0,127⟩]]]⟩,⟨4723,[]⟩,⟨4729,[]⟩,⟨4733,[]⟩,⟨4751,[]⟩,⟨4759,[]⟩,⟨4783,[[[⟨2389,0,0,0,181⟩],[⟨2389,0,0,0,181⟩],[⟨2389,0,0,0,181⟩],[⟨2389,0,0,0,181⟩]],[[⟨2389,0,0,0,274⟩],[⟨2389,0,0,0,274⟩],[⟨2389,0,0,0,274⟩]],[[⟨2389,0,0,0,287⟩],[⟨2389,0,0,0,287⟩]],[[⟨2389,0,0,0,300⟩]]]⟩,⟨4787,[]⟩,⟨4789,[]⟩,⟨4793,[]⟩,⟨4799,[]⟩,⟨4801,[]⟩,⟨4813,[]⟩,⟨4817,[]⟩,⟨4831,[]⟩,⟨4861,[[[⟨2423,0,0,0,181⟩],[⟨2423,0,0,0,181⟩],[⟨2423,0,0,0,181⟩],[⟨2423,0,0,0,181⟩],[⟨2423,0,0,0,181⟩],[⟨2423,0,0,0,181⟩],[⟨2423,0,0,0,181⟩],[⟨2423,0,0,0,181⟩],[⟨2423,0,0,0,181⟩],[⟨2423,0,0,0,181⟩]],[[⟨2423,0,0,0,274⟩],[⟨2423,0,0,0,274⟩],[⟨2423,0,0,0,274⟩],[⟨2423,0,0,0,274⟩],[⟨2423,0,0,0,274⟩],[⟨2423,0,0,0,274⟩],[⟨2423,0,0,0,274⟩],[⟨2423,0,0,0,274⟩],[⟨2423,0,0,0,274⟩]],[[⟨2423,0,0,0,287⟩],[⟨2423,0,0,0,287⟩],[⟨2423,0,0,0,287⟩],[⟨2423,0,0,0,287⟩],[⟨2423,0,0,0,287⟩],[⟨2423,0,0,0,287⟩],[⟨2423,0,0,0,287⟩],[⟨2423,0,0,0,287⟩]],[[⟨2423,0,0,0,300⟩],[⟨2423,0,0,0,300⟩],[⟨2423,0,0,0,300⟩],[⟨2423,0,0,0,300⟩],[⟨2423,0,0,0,300⟩],[⟨2423,0,0,0,300⟩],[⟨2423,0,0,0,300⟩]],[[⟨2423,0,0,0,313⟩],[⟨2423,0,0,0,313⟩],[⟨2423,0,0,0,313⟩],[⟨2423,0,0,0,313⟩],[⟨2423,0,0,0,313⟩],[⟨2423,0,0,0,313⟩]],[[⟨2423,0,0,0,326⟩],[⟨2423,0,0,0,326⟩],[⟨2423,0,0,0,326⟩],[⟨2423,0,0,0,326⟩],[⟨2423,0,0,0,326⟩]],[[⟨2423,0,0,0,339⟩],[⟨2423,0,0,0,339⟩],[⟨2423,0,0,0,339⟩],[⟨2423,0,0,0,339⟩]],[[⟨2423,0,0,0,352⟩],[⟨2423,0,0,0,352⟩],[⟨2423,0,0,0,352⟩]],[[⟨2423,0,0,0,365⟩],[⟨2423,0,0,0,365⟩]],[[⟨2423,0,0,0,378⟩]]]⟩,⟨4871,[]⟩,⟨4877,[]⟩,⟨4889,[]⟩,⟨4903,[]⟩,⟨4909,[]⟩,⟨4919,[]⟩,⟨4931,[]⟩,⟨4933,[]⟩,⟨4937,[]⟩,⟨4943,[]⟩,⟨4951,[]⟩,⟨4957,[]⟩,⟨4967,[]⟩,⟨4969,[]⟩,⟨4973,[]⟩,⟨4987,[]⟩,⟨4993,[]⟩,⟨4999,[]⟩,⟨5003,[]⟩,⟨5009,[]⟩,⟨5011,[]⟩,⟨5021,[]⟩]) (q := 4217) (stop := 5021) (primeBool_sound (n := 4217) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk672 {i n j : ℕ} (hi : 1 ≤ i) (hl : 5021 ≤ n) (hu : n < 5851) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨5023,[]⟩,⟨5039,[]⟩,⟨5051,[]⟩,⟨5059,[]⟩,⟨5077,[]⟩,⟨5081,[]⟩,⟨5087,[]⟩,⟨5099,[]⟩,⟨5101,[]⟩,⟨5107,[]⟩,⟨5113,[]⟩,⟨5119,[]⟩,⟨5147,[[[⟨1709,0,0,0,181⟩],[⟨1709,0,0,0,181⟩],[⟨1709,0,0,0,181⟩],[⟨1709,0,0,0,181⟩],[⟨1709,0,0,0,181⟩],[⟨1709,0,0,0,181⟩],[⟨1709,0,0,0,181⟩],[⟨1709,0,0,0,181⟩]],[[⟨1709,0,0,0,274⟩],[⟨1709,0,0,0,274⟩],[⟨1709,0,0,0,274⟩],[⟨1709,0,0,0,274⟩],[⟨1709,0,0,0,274⟩],[⟨1709,0,0,0,274⟩],[⟨1709,0,0,0,274⟩]],[[⟨1709,0,0,0,287⟩],[⟨1709,0,0,0,287⟩],[⟨1709,0,0,0,287⟩],[⟨1709,0,0,0,287⟩],[⟨1709,0,0,0,287⟩],[⟨1709,0,0,0,287⟩]],[[⟨1709,0,0,0,300⟩],[⟨1709,0,0,0,300⟩],[⟨1709,0,0,0,300⟩],[⟨1709,0,0,0,300⟩],[⟨1709,0,0,0,300⟩]],[[⟨1709,0,0,0,313⟩],[⟨1709,0,0,0,313⟩],[⟨1709,0,0,0,313⟩],[⟨1709,0,0,0,313⟩]],[[⟨1709,0,0,0,326⟩],[⟨1709,0,0,0,326⟩],[⟨1709,0,0,0,326⟩]],[[⟨1709,0,0,0,339⟩],[⟨1709,0,0,0,339⟩]],[[⟨1709,0,0,0,352⟩]]]⟩,⟨5153,[]⟩,⟨5167,[]⟩,⟨5171,[]⟩,⟨5179,[]⟩,⟨5189,[]⟩,⟨5197,[]⟩,⟨5209,[]⟩,⟨5227,[]⟩,⟨5231,[]⟩,⟨5233,[]⟩,⟨5237,[]⟩,⟨5261,[[[⟨2621,0,0,0,181⟩],[⟨2621,0,0,0,181⟩],[⟨2621,0,0,0,181⟩],[⟨2621,0,0,0,181⟩]],[[⟨2621,0,0,0,274⟩],[⟨2621,0,0,0,274⟩],[⟨2621,0,0,0,274⟩]],[[⟨2621,0,0,0,287⟩],[⟨2621,0,0,0,287⟩]],[[⟨2621,0,0,0,300⟩]]]⟩,⟨5273,[]⟩,⟨5279,[]⟩,⟨5281,[]⟩,⟨5297,[]⟩,⟨5303,[]⟩,⟨5309,[]⟩,⟨5323,[]⟩,⟨5333,[]⟩,⟨5347,[]⟩,⟨5351,[]⟩,⟨5381,[[[⟨2683,0,0,0,181⟩],[⟨2683,0,0,0,181⟩],[⟨2683,0,0,0,181⟩],[⟨2687,0,0,0,181⟩],[⟨2687,0,0,0,181⟩],[⟨2687,0,0,0,181⟩],[⟨2687,0,0,0,181⟩],[⟨2689,0,0,0,181⟩],[⟨2689,0,0,0,181⟩],[⟨2689,0,0,0,181⟩]],[[⟨2683,0,0,0,274⟩],[⟨2683,0,0,0,274⟩],[⟨2687,0,0,0,274⟩],[⟨2687,0,0,0,274⟩],[⟨2687,0,0,0,274⟩],[⟨2687,0,0,0,274⟩],[⟨2689,0,0,0,274⟩],[⟨2689,0,0,0,274⟩],[⟨2689,0,0,0,274⟩]],[[⟨2683,0,0,0,287⟩],[⟨2687,0,0,0,287⟩],[⟨2687,0,0,0,287⟩],[⟨2687,0,0,0,287⟩],[⟨2687,0,0,0,287⟩],[⟨2689,0,0,0,287⟩],[⟨2689,0,0,0,287⟩],[⟨2689,0,0,0,287⟩]],[[⟨2687,0,0,0,300⟩],[⟨2687,0,0,0,300⟩],[⟨2687,0,0,0,300⟩],[⟨2687,0,0,0,300⟩],[⟨2689,0,0,0,300⟩],[⟨2689,0,0,0,300⟩],[⟨2689,0,0,0,300⟩]],[[⟨2687,0,0,0,313⟩],[⟨2687,0,0,0,313⟩],[⟨2687,0,0,0,313⟩],[⟨2689,0,0,0,313⟩],[⟨2689,0,0,0,313⟩],[⟨2689,0,0,0,313⟩]],[[⟨2687,0,0,0,326⟩],[⟨2687,0,0,0,326⟩],[⟨2689,0,0,0,326⟩],[⟨2689,0,0,0,326⟩],[⟨2689,0,0,0,326⟩]],[[⟨2687,0,0,0,339⟩],[⟨2689,0,0,0,339⟩],[⟨2689,0,0,0,339⟩],[⟨2689,0,0,0,339⟩]],[[⟨2689,0,0,0,352⟩],[⟨2689,0,0,0,352⟩],[⟨2689,0,0,0,352⟩]],[[⟨2689,0,0,0,365⟩],[⟨2689,0,0,0,365⟩]],[[⟨2689,0,0,0,378⟩]]]⟩,⟨5387,[]⟩,⟨5393,[]⟩,⟨5399,[]⟩,⟨5407,[]⟩,⟨5413,[]⟩,⟨5417,[]⟩,⟨5419,[]⟩,⟨5431,[]⟩,⟨5437,[]⟩,⟨5441,[]⟩,⟨5443,[]⟩,⟨5449,[]⟩,⟨5471,[[[⟨2731,0,0,0,181⟩],[⟨2731,0,0,0,181⟩]],[[⟨2731,0,0,0,274⟩]]]⟩,⟨5477,[]⟩,⟨5479,[]⟩,⟨5483,[]⟩,⟨5501,[]⟩,⟨5503,[]⟩,⟨5507,[]⟩,⟨5519,[]⟩,⟨5521,[]⟩,⟨5527,[]⟩,⟨5531,[]⟩,⟨5557,[[[⟨2767,0,0,0,181⟩],[⟨2767,0,0,0,181⟩],[⟨2767,0,0,0,181⟩],[⟨2777,0,0,0,181⟩],[⟨2777,0,0,0,181⟩],[⟨2777,0,0,0,181⟩]],[[⟨2767,0,0,0,274⟩],[⟨2767,0,0,0,274⟩],[⟨2777,0,0,0,274⟩],[⟨2777,0,0,0,274⟩],[⟨2777,0,0,0,274⟩]],[[⟨2767,0,0,0,287⟩],[⟨2777,0,0,0,287⟩],[⟨2777,0,0,0,287⟩],[⟨2777,0,0,0,287⟩]],[[⟨2777,0,0,0,300⟩],[⟨2777,0,0,0,300⟩],[⟨2777,0,0,0,300⟩]],[[⟨2777,0,0,0,313⟩],[⟨2777,0,0,0,313⟩]],[[⟨2777,0,0,0,326⟩]]]⟩,⟨5563,[]⟩,⟨5569,[]⟩,⟨5573,[]⟩,⟨5581,[]⟩,⟨5591,[]⟩,⟨5623,[[[⟨2803,0,0,0,181⟩],[⟨2803,0,0,0,181⟩],[⟨2803,0,0,0,181⟩],[⟨2803,0,0,0,181⟩],[⟨2803,0,0,0,181⟩],[⟨2803,0,0,0,181⟩],[⟨2803,0,0,0,181⟩],[⟨2803,0,0,0,181⟩],[⟨2803,0,0,0,181⟩],[⟨2803,0,0,0,181⟩],[⟨2803,0,0,0,181⟩],[⟨2803,0,0,0,181⟩]],[[⟨2803,0,0,0,274⟩],[⟨2803,0,0,0,274⟩],[⟨2803,0,0,0,274⟩],[⟨2803,0,0,0,274⟩],[⟨2803,0,0,0,274⟩],[⟨2803,0,0,0,274⟩],[⟨2803,0,0,0,274⟩],[⟨2803,0,0,0,274⟩],[⟨2803,0,0,0,274⟩],[⟨2803,0,0,0,274⟩],[⟨2803,0,0,0,274⟩]],[[⟨2803,0,0,0,287⟩],[⟨2803,0,0,0,287⟩],[⟨2803,0,0,0,287⟩],[⟨2803,0,0,0,287⟩],[⟨2803,0,0,0,287⟩],[⟨2803,0,0,0,287⟩],[⟨2803,0,0,0,287⟩],[⟨2803,0,0,0,287⟩],[⟨2803,0,0,0,287⟩],[⟨2803,0,0,0,287⟩]],[[⟨2803,0,0,0,300⟩],[⟨2803,0,0,0,300⟩],[⟨2803,0,0,0,300⟩],[⟨2803,0,0,0,300⟩],[⟨2803,0,0,0,300⟩],[⟨2803,0,0,0,300⟩],[⟨2803,0,0,0,300⟩],[⟨2803,0,0,0,300⟩],[⟨2803,0,0,0,300⟩]],[[⟨2803,0,0,0,313⟩],[⟨2803,0,0,0,313⟩],[⟨2803,0,0,0,313⟩],[⟨2803,0,0,0,313⟩],[⟨2803,0,0,0,313⟩],[⟨2803,0,0,0,313⟩],[⟨2803,0,0,0,313⟩],[⟨2803,0,0,0,313⟩]],[[⟨2803,0,0,0,326⟩],[⟨2803,0,0,0,326⟩],[⟨2803,0,0,0,326⟩],[⟨2803,0,0,0,326⟩],[⟨2803,0,0,0,326⟩],[⟨2803,0,0,0,326⟩],[⟨2803,0,0,0,326⟩]],[[⟨2803,0,0,0,339⟩],[⟨2803,0,0,0,339⟩],[⟨2803,0,0,0,339⟩],[⟨2803,0,0,0,339⟩],[⟨2803,0,0,0,339⟩],[⟨2803,0,0,0,339⟩]],[[⟨2803,0,0,0,352⟩],[⟨2803,0,0,0,352⟩],[⟨2803,0,0,0,352⟩],[⟨2803,0,0,0,352⟩],[⟨2803,0,0,0,352⟩]],[[⟨2803,0,0,0,365⟩],[⟨2803,0,0,0,365⟩],[⟨2803,0,0,0,365⟩],[⟨2803,0,0,0,365⟩]],[[⟨2803,0,0,0,391⟩],[⟨2803,0,0,0,391⟩]],[[⟨2803,0,0,0,404⟩]]]⟩,⟨5639,[]⟩,⟨5641,[]⟩,⟨5647,[]⟩,⟨5651,[]⟩,⟨5653,[]⟩,⟨5657,[]⟩,⟨5659,[]⟩,⟨5669,[]⟩,⟨5683,[]⟩,⟨5689,[]⟩,⟨5693,[]⟩,⟨5701,[]⟩,⟨5711,[]⟩,⟨5717,[]⟩,⟨5737,[]⟩,⟨5741,[]⟩,⟨5743,[]⟩,⟨5749,[]⟩,⟨5779,[[[⟨2879,0,0,0,274⟩],[⟨2879,0,0,0,274⟩],[⟨2879,0,0,0,274⟩],[⟨2879,0,0,0,274⟩],[⟨2887,0,0,0,274⟩],[⟨2887,0,0,0,274⟩],[⟨2887,0,0,0,274⟩],[⟨2887,0,0,0,274⟩],[⟨2887,0,0,0,274⟩]],[[⟨2879,0,0,0,287⟩],[⟨2879,0,0,0,287⟩],[⟨2879,0,0,0,287⟩],[⟨2887,0,0,0,287⟩],[⟨2887,0,0,0,287⟩],[⟨2887,0,0,0,287⟩],[⟨2887,0,0,0,287⟩],[⟨2887,0,0,0,287⟩]],[[⟨2879,0,0,0,300⟩],[⟨2879,0,0,0,300⟩],[⟨2887,0,0,0,300⟩],[⟨2887,0,0,0,300⟩],[⟨2887,0,0,0,300⟩],[⟨2887,0,0,0,300⟩],[⟨2887,0,0,0,300⟩]],[[⟨2879,0,0,0,313⟩],[⟨2887,0,0,0,313⟩],[⟨2887,0,0,0,313⟩],[⟨2887,0,0,0,313⟩],[⟨2887,0,0,0,313⟩],[⟨2887,0,0,0,313⟩]],[[⟨2887,0,0,0,326⟩],[⟨2887,0,0,0,326⟩],[⟨2887,0,0,0,326⟩],[⟨2887,0,0,0,326⟩],[⟨2887,0,0,0,326⟩]],[[⟨2887,0,0,0,339⟩],[⟨2887,0,0,0,339⟩],[⟨2887,0,0,0,339⟩],[⟨2887,0,0,0,339⟩]],[[⟨2887,0,0,0,352⟩],[⟨2887,0,0,0,352⟩],[⟨2887,0,0,0,352⟩]],[[⟨2887,0,0,0,365⟩],[⟨2887,0,0,0,365⟩]]]⟩,⟨5783,[]⟩,⟨5791,[]⟩,⟨5801,[]⟩,⟨5807,[]⟩,⟨5813,[]⟩,⟨5821,[]⟩,⟨5827,[]⟩,⟨5839,[]⟩,⟨5843,[]⟩,⟨5849,[]⟩,⟨5851,[]⟩]) (q := 5021) (stop := 5851) (primeBool_sound (n := 5021) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk768 {i n j : ℕ} (hi : 1 ≤ i) (hl : 5851 ≤ n) (hu : n < 6703) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨5857,[]⟩,⟨5861,[]⟩,⟨5867,[]⟩,⟨5869,[]⟩,⟨5879,[]⟩,⟨5881,[]⟩,⟨5897,[]⟩,⟨5903,[]⟩,⟨5923,[]⟩,⟨5927,[]⟩,⟨5939,[]⟩,⟨5953,[]⟩,⟨5981,[[[⟨1987,0,0,0,274⟩],[⟨1987,0,0,0,274⟩],[⟨1987,0,0,0,274⟩],[⟨1987,0,0,0,274⟩],[⟨1987,0,0,0,274⟩],[⟨1993,0,0,0,274⟩],[⟨1993,0,0,0,274⟩]],[[⟨1987,0,0,0,287⟩],[⟨1987,0,0,0,287⟩],[⟨1987,0,0,0,287⟩],[⟨1987,0,0,0,287⟩],[⟨1993,0,0,0,287⟩],[⟨1993,0,0,0,287⟩]],[[⟨1987,0,0,0,300⟩],[⟨1987,0,0,0,300⟩],[⟨1987,0,0,0,300⟩],[⟨1993,0,0,0,300⟩],[⟨1993,0,0,0,300⟩]],[[⟨1987,0,0,0,313⟩],[⟨1987,0,0,0,313⟩],[⟨1993,0,0,0,313⟩],[⟨1993,0,0,0,313⟩]],[[⟨1987,0,0,0,326⟩],[⟨1993,0,0,0,326⟩],[⟨1993,0,0,0,326⟩]],[[⟨1993,0,0,0,339⟩],[⟨1993,0,0,0,339⟩]],[[⟨1993,0,0,0,352⟩]]]⟩,⟨5987,[]⟩,⟨6007,[]⟩,⟨6011,[]⟩,⟨6029,[]⟩,⟨6037,[]⟩,⟨6043,[]⟩,⟨6047,[]⟩,⟨6053,[]⟩,⟨6067,[]⟩,⟨6073,[]⟩,⟨6079,[]⟩,⟨6089,[]⟩,⟨6091,[]⟩,⟨6101,[]⟩,⟨6113,[]⟩,⟨6121,[]⟩,⟨6131,[]⟩,⟨6133,[]⟩,⟨6143,[]⟩,⟨6151,[]⟩,⟨6163,[]⟩,⟨6173,[]⟩,⟨6197,[[[⟨3089,0,0,0,274⟩],[⟨3089,0,0,0,274⟩],[⟨3089,0,0,0,274⟩]],[[⟨3089,0,0,0,287⟩],[⟨3089,0,0,0,287⟩]],[[⟨3089,0,0,0,300⟩]]]⟩,⟨6199,[]⟩,⟨6203,[]⟩,⟨6211,[]⟩,⟨6217,[]⟩,⟨6221,[]⟩,⟨6229,[]⟩,⟨6247,[]⟩,⟨6257,[]⟩,⟨6263,[]⟩,⟨6269,[]⟩,⟨6271,[]⟩,⟨6277,[]⟩,⟨6287,[]⟩,⟨6299,[]⟩,⟨6301,[]⟩,⟨6311,[]⟩,⟨6317,[]⟩,⟨6323,[]⟩,⟨6329,[]⟩,⟨6337,[]⟩,⟨6343,[]⟩,⟨6353,[]⟩,⟨6359,[]⟩,⟨6361,[]⟩,⟨6367,[]⟩,⟨6373,[]⟩,⟨6379,[]⟩,⟨6389,[]⟩,⟨6397,[]⟩,⟨6421,[[[⟨3209,0,0,0,274⟩],[⟨3209,0,0,0,274⟩],[⟨3209,0,0,0,274⟩]],[[⟨3209,0,0,0,287⟩],[⟨3209,0,0,0,287⟩]]]⟩,⟨6427,[]⟩,⟨6449,[[[⟨3221,0,0,0,274⟩]]]⟩,⟨6451,[]⟩,⟨6469,[]⟩,⟨6473,[]⟩,⟨6481,[]⟩,⟨6491,[]⟩,⟨6521,[[[⟨3253,0,0,0,274⟩],[⟨3253,0,0,0,274⟩],[⟨3257,0,0,0,274⟩],[⟨3257,0,0,0,274⟩],[⟨3257,0,0,0,274⟩],[⟨3257,0,0,0,274⟩],[⟨3259,0,0,0,274⟩],[⟨3259,0,0,0,274⟩],[⟨3259,0,0,0,274⟩]],[[⟨3253,0,0,0,287⟩],[⟨3257,0,0,0,287⟩],[⟨3257,0,0,0,287⟩],[⟨3257,0,0,0,287⟩],[⟨3257,0,0,0,287⟩],[⟨3259,0,0,0,287⟩],[⟨3259,0,0,0,287⟩],[⟨3259,0,0,0,287⟩]],[[⟨3257,0,0,0,313⟩],[⟨3257,0,0,0,313⟩],[⟨3257,0,0,0,313⟩],[⟨3259,0,0,0,313⟩],[⟨3259,0,0,0,313⟩],[⟨3259,0,0,0,313⟩]],[[⟨3257,0,0,0,326⟩],[⟨3257,0,0,0,326⟩],[⟨3259,0,0,0,326⟩],[⟨3259,0,0,0,326⟩],[⟨3259,0,0,0,326⟩]],[[⟨3257,0,0,0,339⟩],[⟨3259,0,0,0,339⟩],[⟨3259,0,0,0,339⟩],[⟨3259,0,0,0,339⟩]],[[⟨3259,0,0,0,352⟩],[⟨3259,0,0,0,352⟩],[⟨3259,0,0,0,352⟩]]]⟩,⟨6529,[]⟩,⟨6547,[]⟩,⟨6551,[]⟩,⟨6553,[]⟩,⟨6563,[]⟩,⟨6569,[]⟩,⟨6571,[]⟩,⟨6577,[]⟩,⟨6581,[]⟩,⟨6599,[]⟩,⟨6607,[]⟩,⟨6619,[]⟩,⟨6637,[]⟩,⟨6653,[]⟩,⟨6659,[]⟩,⟨6661,[]⟩,⟨6673,[]⟩,⟨6679,[]⟩,⟨6689,[]⟩,⟨6691,[]⟩,⟨6701,[]⟩,⟨6703,[]⟩]) (q := 5851) (stop := 6703) (primeBool_sound (n := 5851) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk864 {i n j : ℕ} (hi : 1 ≤ i) (hl : 6703 ≤ n) (hu : n < 7573) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨6709,[]⟩,⟨6719,[]⟩,⟨6733,[]⟩,⟨6737,[]⟩,⟨6761,[[[⟨3373,0,0,0,274⟩],[⟨3373,0,0,0,274⟩],[⟨3373,0,0,0,274⟩]],[[⟨3373,0,0,0,287⟩],[⟨3373,0,0,0,287⟩]]]⟩,⟨6763,[]⟩,⟨6779,[]⟩,⟨6781,[]⟩,⟨6791,[]⟩,⟨6793,[]⟩,⟨6803,[]⟩,⟨6823,[]⟩,⟨6827,[]⟩,⟨6829,[]⟩,⟨6833,[]⟩,⟨6841,[]⟩,⟨6857,[]⟩,⟨6863,[]⟩,⟨6869,[]⟩,⟨6871,[]⟩,⟨6883,[]⟩,⟨6899,[]⟩,⟨6907,[]⟩,⟨6911,[]⟩,⟨6917,[]⟩,⟨6947,[[[⟨3469,0,0,0,274⟩],[⟨3469,0,0,0,274⟩],[⟨3469,0,0,0,274⟩],[⟨3469,0,0,0,274⟩],[⟨3469,0,0,0,274⟩],[⟨3469,0,0,0,274⟩],[⟨3469,0,0,0,274⟩],[⟨3469,0,0,0,274⟩],[⟨3469,0,0,0,274⟩]],[[⟨3469,0,0,0,287⟩],[⟨3469,0,0,0,287⟩],[⟨3469,0,0,0,287⟩],[⟨3469,0,0,0,287⟩],[⟨3469,0,0,0,287⟩],[⟨3469,0,0,0,287⟩],[⟨3469,0,0,0,287⟩],[⟨3469,0,0,0,287⟩]],[[⟨3469,0,0,0,313⟩],[⟨3469,0,0,0,313⟩],[⟨3469,0,0,0,313⟩],[⟨3469,0,0,0,313⟩],[⟨3469,0,0,0,313⟩],[⟨3469,0,0,0,313⟩]],[[⟨3469,0,0,0,326⟩],[⟨3469,0,0,0,326⟩],[⟨3469,0,0,0,326⟩],[⟨3469,0,0,0,326⟩],[⟨3469,0,0,0,326⟩]],[[⟨3469,0,0,0,339⟩],[⟨3469,0,0,0,339⟩],[⟨3469,0,0,0,339⟩],[⟨3469,0,0,0,339⟩]]]⟩,⟨6949,[]⟩,⟨6959,[]⟩,⟨6961,[]⟩,⟨6967,[]⟩,⟨6971,[]⟩,⟨6977,[]⟩,⟨6983,[]⟩,⟨6991,[]⟩,⟨6997,[]⟩,⟨7001,[]⟩,⟨7013,[]⟩,⟨7019,[]⟩,⟨7027,[]⟩,⟨7039,[]⟩,⟨7043,[]⟩,⟨7057,[]⟩,⟨7069,[]⟩,⟨7079,[]⟩,⟨7103,[[[⟨3547,0,0,0,274⟩],[⟨3547,0,0,0,274⟩],[⟨3547,0,0,0,274⟩]],[[⟨3547,0,0,0,287⟩],[⟨3547,0,0,0,287⟩]]]⟩,⟨7109,[]⟩,⟨7121,[]⟩,⟨7127,[]⟩,⟨7129,[]⟩,⟨7151,[[[⟨3571,0,0,0,274⟩]]]⟩,⟨7159,[]⟩,⟨7177,[]⟩,⟨7187,[]⟩,⟨7193,[]⟩,⟨7207,[]⟩,⟨7211,[]⟩,⟨7213,[]⟩,⟨7219,[]⟩,⟨7229,[]⟩,⟨7237,[]⟩,⟨7243,[]⟩,⟨7247,[]⟩,⟨7253,[]⟩,⟨7283,[[[⟨3637,0,0,0,274⟩],[⟨3637,0,0,0,274⟩],[⟨3637,0,0,0,274⟩],[⟨3637,0,0,0,274⟩],[⟨3637,0,0,0,274⟩],[⟨3637,0,0,0,274⟩],[⟨3637,0,0,0,274⟩],[⟨3637,0,0,0,274⟩],[⟨3637,0,0,0,274⟩]],[[⟨3637,0,0,0,313⟩],[⟨3637,0,0,0,313⟩],[⟨3637,0,0,0,313⟩],[⟨3637,0,0,0,313⟩],[⟨3637,0,0,0,313⟩],[⟨3637,0,0,0,313⟩]],[[⟨3637,0,0,0,326⟩],[⟨3637,0,0,0,326⟩],[⟨3637,0,0,0,326⟩],[⟨3637,0,0,0,326⟩],[⟨3637,0,0,0,326⟩]],[[⟨3637,0,0,0,339⟩],[⟨3637,0,0,0,339⟩],[⟨3637,0,0,0,339⟩],[⟨3637,0,0,0,339⟩]]]⟩,⟨7297,[]⟩,⟨7307,[]⟩,⟨7309,[]⟩,⟨7321,[]⟩,⟨7331,[]⟩,⟨7333,[]⟩,⟨7349,[]⟩,⟨7351,[]⟩,⟨7369,[]⟩,⟨7393,[[[⟨3691,0,0,0,274⟩],[⟨3691,0,0,0,274⟩],[⟨3691,0,0,0,274⟩]]]⟩,⟨7411,[]⟩,⟨7417,[]⟩,⟨7433,[]⟩,⟨7451,[]⟩,⟨7457,[]⟩,⟨7459,[]⟩,⟨7477,[]⟩,⟨7481,[]⟩,⟨7487,[]⟩,⟨7489,[]⟩,⟨7499,[]⟩,⟨7507,[]⟩,⟨7517,[]⟩,⟨7523,[]⟩,⟨7529,[]⟩,⟨7537,[]⟩,⟨7541,[]⟩,⟨7547,[]⟩,⟨7549,[]⟩,⟨7559,[]⟩,⟨7561,[]⟩,⟨7573,[]⟩]) (q := 6703) (stop := 7573) (primeBool_sound (n := 6703) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk960 {i n j : ℕ} (hi : 1 ≤ i) (hl : 7573 ≤ n) (hu : n < 8447) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨7577,[]⟩,⟨7583,[]⟩,⟨7589,[]⟩,⟨7591,[]⟩,⟨7603,[]⟩,⟨7607,[]⟩,⟨7621,[]⟩,⟨7639,[]⟩,⟨7643,[]⟩,⟨7649,[]⟩,⟨7669,[]⟩,⟨7673,[]⟩,⟨7681,[]⟩,⟨7687,[]⟩,⟨7691,[]⟩,⟨7699,[]⟩,⟨7703,[]⟩,⟨7717,[]⟩,⟨7723,[]⟩,⟨7727,[]⟩,⟨7741,[]⟩,⟨7753,[]⟩,⟨7757,[]⟩,⟨7759,[]⟩,⟨7789,[[[⟨3889,0,0,0,274⟩],[⟨3889,0,0,0,274⟩],[⟨3889,0,0,0,274⟩],[⟨3889,0,0,0,274⟩],[⟨3889,0,0,0,274⟩],[⟨3889,0,0,0,274⟩],[⟨3889,0,0,0,274⟩],[⟨3889,0,0,0,274⟩],[⟨3889,0,0,0,274⟩]],[[⟨3889,0,0,0,313⟩],[⟨3889,0,0,0,313⟩],[⟨3889,0,0,0,313⟩],[⟨3889,0,0,0,313⟩],[⟨3889,0,0,0,313⟩],[⟨3889,0,0,0,313⟩]],[[⟨3889,0,0,0,326⟩],[⟨3889,0,0,0,326⟩],[⟨3889,0,0,0,326⟩],[⟨3889,0,0,0,326⟩],[⟨3889,0,0,0,326⟩]]]⟩,⟨7793,[]⟩,⟨7817,[[[⟨3907,0,0,0,274⟩],[⟨3907,0,0,0,274⟩],[⟨3907,0,0,0,274⟩]]]⟩,⟨7823,[]⟩,⟨7829,[]⟩,⟨7841,[]⟩,⟨7853,[]⟩,⟨7867,[]⟩,⟨7873,[]⟩,⟨7877,[]⟩,⟨7879,[]⟩,⟨7883,[]⟩,⟨7901,[]⟩,⟨7907,[]⟩,⟨7919,[]⟩,⟨7927,[]⟩,⟨7933,[]⟩,⟨7937,[]⟩,⟨7949,[]⟩,⟨7951,[]⟩,⟨7963,[]⟩,⟨7993,[[[⟨3989,0,0,0,274⟩],[⟨3989,0,0,0,274⟩],[⟨3989,0,0,0,274⟩],[⟨3989,0,0,0,274⟩],[⟨3989,0,0,0,274⟩],[⟨3989,0,0,0,274⟩],[⟨3989,0,0,0,274⟩],[⟨3989,0,0,0,274⟩],[⟨3989,0,0,0,274⟩]],[[⟨3989,0,0,0,313⟩],[⟨3989,0,0,0,313⟩],[⟨3989,0,0,0,313⟩],[⟨3989,0,0,0,313⟩],[⟨3989,0,0,0,313⟩],[⟨3989,0,0,0,313⟩]],[[⟨3989,0,0,0,326⟩],[⟨3989,0,0,0,326⟩],[⟨3989,0,0,0,326⟩],[⟨3989,0,0,0,326⟩],[⟨3989,0,0,0,326⟩]]]⟩,⟨8009,[]⟩,⟨8011,[]⟩,⟨8017,[]⟩,⟨8039,[[[⟨4019,0,0,0,274⟩]]]⟩,⟨8053,[]⟩,⟨8059,[]⟩,⟨8069,[]⟩,⟨8081,[]⟩,⟨8087,[]⟩,⟨8089,[]⟩,⟨8093,[]⟩,⟨8101,[]⟩,⟨8111,[]⟩,⟨8117,[]⟩,⟨8123,[]⟩,⟨8147,[[[⟨2713,0,0,0,274⟩],[⟨2713,0,0,0,274⟩],[⟨4073,0,0,0,274⟩]]]⟩,⟨8161,[]⟩,⟨8167,[]⟩,⟨8171,[]⟩,⟨8179,[]⟩,⟨8191,[]⟩,⟨8209,[]⟩,⟨8219,[]⟩,⟨8221,[]⟩,⟨8231,[]⟩,⟨8233,[]⟩,⟨8237,[]⟩,⟨8243,[]⟩,⟨8263,[]⟩,⟨8269,[]⟩,⟨8273,[]⟩,⟨8287,[]⟩,⟨8291,[]⟩,⟨8293,[]⟩,⟨8297,[]⟩,⟨8311,[]⟩,⟨8317,[]⟩,⟨8329,[]⟩,⟨8353,[[[⟨2777,0,0,0,274⟩],[⟨2777,0,0,0,274⟩],[⟨2087,0,0,0,274⟩]]]⟩,⟨8363,[]⟩,⟨8369,[]⟩,⟨8377,[]⟩,⟨8387,[]⟩,⟨8389,[]⟩,⟨8419,[[[⟨4201,0,0,0,274⟩],[⟨4201,0,0,0,274⟩],[⟨4201,0,0,0,274⟩],[⟨4201,0,0,0,274⟩],[⟨4201,0,0,0,274⟩],[⟨4201,0,0,0,274⟩],[⟨4201,0,0,0,274⟩],[⟨4201,0,0,0,274⟩],[⟨4201,0,0,0,274⟩]],[[⟨4201,0,0,0,313⟩],[⟨4201,0,0,0,313⟩],[⟨4201,0,0,0,313⟩],[⟨4201,0,0,0,313⟩],[⟨4201,0,0,0,313⟩],[⟨4201,0,0,0,313⟩]]]⟩,⟨8423,[]⟩,⟨8429,[]⟩,⟨8431,[]⟩,⟨8443,[]⟩,⟨8447,[]⟩]) (q := 7573) (stop := 8447) (primeBool_sound (n := 7573) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk1056 {i n j : ℕ} (hi : 1 ≤ i) (hl : 8447 ≤ n) (hu : n < 9319) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨8461,[]⟩,⟨8467,[]⟩,⟨8501,[[[⟨4243,0,0,0,274⟩],[⟨4243,0,0,0,274⟩],[⟨4243,0,0,0,274⟩],[⟨4243,0,0,0,274⟩],[⟨4243,0,0,0,274⟩],[⟨4243,0,0,0,274⟩],[⟨4243,0,0,0,274⟩],[⟨4243,0,0,0,274⟩],[⟨4243,0,0,0,274⟩],[⟨4243,0,0,0,274⟩],[⟨4243,0,0,0,274⟩],[⟨4243,0,0,0,274⟩],[⟨4243,0,0,0,274⟩]],[[⟨4243,0,0,0,313⟩],[⟨4243,0,0,0,313⟩],[⟨4243,0,0,0,313⟩],[⟨4243,0,0,0,313⟩],[⟨4243,0,0,0,313⟩],[⟨4243,0,0,0,313⟩],[⟨4243,0,0,0,313⟩],[⟨4243,0,0,0,313⟩],[⟨4243,0,0,0,313⟩],[⟨4243,0,0,0,313⟩]],[[⟨4243,0,0,0,417⟩],[⟨4243,0,0,0,417⟩]],[[⟨4243,0,0,0,430⟩]]]⟩,⟨8513,[]⟩,⟨8521,[]⟩,⟨8527,[]⟩,⟨8537,[]⟩,⟨8539,[]⟩,⟨8543,[]⟩,⟨8563,[]⟩,⟨8573,[]⟩,⟨8581,[]⟩,⟨8597,[]⟩,⟨8599,[]⟩,⟨8609,[]⟩,⟨8623,[]⟩,⟨8627,[]⟩,⟨8629,[]⟩,⟨8641,[]⟩,⟨8647,[]⟩,⟨8663,[]⟩,⟨8669,[]⟩,⟨8677,[]⟩,⟨8681,[]⟩,⟨8689,[]⟩,⟨8693,[]⟩,⟨8699,[]⟩,⟨8707,[]⟩,⟨8713,[]⟩,⟨8719,[]⟩,⟨8731,[]⟩,⟨8737,[]⟩,⟨8741,[]⟩,⟨8747,[]⟩,⟨8753,[]⟩,⟨8761,[]⟩,⟨8779,[]⟩,⟨8783,[]⟩,⟨8803,[]⟩,⟨8807,[]⟩,⟨8819,[]⟩,⟨8821,[]⟩,⟨8831,[]⟩,⟨8837,[]⟩,⟨8839,[]⟩,⟨8849,[]⟩,⟨8861,[]⟩,⟨8863,[]⟩,⟨8867,[]⟩,⟨8887,[]⟩,⟨8893,[]⟩,⟨8923,[[[⟨4457,0,0,0,313⟩],[⟨4457,0,0,0,313⟩],[⟨4457,0,0,0,313⟩],[⟨4457,0,0,0,313⟩],[⟨4457,0,0,0,313⟩],[⟨4457,0,0,0,313⟩]]]⟩,⟨8929,[]⟩,⟨8933,[]⟩,⟨8941,[]⟩,⟨8951,[]⟩,⟨8963,[]⟩,⟨8969,[]⟩,⟨8971,[]⟩,⟨8999,[[[⟨4493,0,0,0,313⟩],[⟨4493,0,0,0,313⟩],[⟨4493,0,0,0,313⟩],[⟨4493,0,0,0,313⟩]]]⟩,⟨9001,[]⟩,⟨9007,[]⟩,⟨9011,[]⟩,⟨9013,[]⟩,⟨9029,[]⟩,⟨9041,[]⟩,⟨9043,[]⟩,⟨9049,[]⟩,⟨9059,[]⟩,⟨9067,[]⟩,⟨9091,[]⟩,⟨9103,[]⟩,⟨9109,[]⟩,⟨9127,[]⟩,⟨9133,[]⟩,⟨9137,[]⟩,⟨9151,[]⟩,⟨9157,[]⟩,⟨9161,[]⟩,⟨9173,[]⟩,⟨9181,[]⟩,⟨9187,[]⟩,⟨9199,[]⟩,⟨9203,[]⟩,⟨9209,[]⟩,⟨9221,[]⟩,⟨9227,[]⟩,⟨9239,[]⟩,⟨9241,[]⟩,⟨9257,[]⟩,⟨9277,[]⟩,⟨9281,[]⟩,⟨9283,[]⟩,⟨9293,[]⟩,⟨9311,[]⟩,⟨9319,[]⟩]) (q := 8447) (stop := 9319) (primeBool_sound (n := 8447) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk1152 {i n j : ℕ} (hi : 1 ≤ i) (hl : 9319 ≤ n) (hu : n < 10169) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨9323,[]⟩,⟨9337,[]⟩,⟨9341,[]⟩,⟨9343,[]⟩,⟨9349,[]⟩,⟨9371,[]⟩,⟨9377,[]⟩,⟨9391,[]⟩,⟨9397,[]⟩,⟨9403,[]⟩,⟨9413,[]⟩,⟨9419,[]⟩,⟨9421,[]⟩,⟨9431,[]⟩,⟨9433,[]⟩,⟨9437,[]⟩,⟨9439,[]⟩,⟨9461,[]⟩,⟨9463,[]⟩,⟨9467,[]⟩,⟨9473,[]⟩,⟨9479,[]⟩,⟨9491,[]⟩,⟨9497,[]⟩,⟨9511,[]⟩,⟨9521,[]⟩,⟨9533,[]⟩,⟨9539,[]⟩,⟨9547,[]⟩,⟨9551,[]⟩,⟨9587,[[[⟨4787,0,0,0,313⟩],[⟨4787,0,0,0,313⟩],[⟨4787,0,0,0,313⟩],[⟨4789,0,0,0,313⟩],[⟨4789,0,0,0,313⟩],[⟨4789,0,0,0,313⟩],[⟨4789,0,0,0,313⟩],[⟨4789,0,0,0,313⟩],[⟨4789,0,0,0,313⟩],[⟨4789,0,0,0,313⟩],[⟨4789,0,0,0,313⟩],[⟨4793,0,0,0,313⟩]],[[⟨4789,0,0,0,417⟩],[⟨4789,0,0,0,417⟩],[⟨4789,0,0,0,417⟩],[⟨4793,0,0,0,417⟩]],[[⟨4789,0,0,0,545⟩],[⟨4793,0,0,0,545⟩]],[[⟨4793,0,0,0,561⟩]]]⟩,⟨9601,[]⟩,⟨9613,[]⟩,⟨9619,[]⟩,⟨9623,[]⟩,⟨9629,[]⟩,⟨9631,[]⟩,⟨9643,[]⟩,⟨9649,[]⟩,⟨9661,[]⟩,⟨9677,[]⟩,⟨9679,[]⟩,⟨9689,[]⟩,⟨9697,[]⟩,⟨9719,[]⟩,⟨9721,[]⟩,⟨9733,[]⟩,⟨9739,[]⟩,⟨9743,[]⟩,⟨9749,[]⟩,⟨9767,[]⟩,⟨9769,[]⟩,⟨9781,[]⟩,⟨9787,[]⟩,⟨9791,[]⟩,⟨9803,[]⟩,⟨9811,[]⟩,⟨9817,[]⟩,⟨9829,[]⟩,⟨9833,[]⟩,⟨9839,[]⟩,⟨9851,[]⟩,⟨9857,[]⟩,⟨9859,[]⟩,⟨9871,[]⟩,⟨9883,[]⟩,⟨9887,[]⟩,⟨9901,[]⟩,⟨9907,[]⟩,⟨9923,[]⟩,⟨9929,[]⟩,⟨9931,[]⟩,⟨9941,[]⟩,⟨9949,[]⟩,⟨9967,[]⟩,⟨9973,[]⟩,⟨10007,[]⟩,⟨10009,[]⟩,⟨10037,[]⟩,⟨10039,[]⟩,⟨10061,[]⟩,⟨10067,[]⟩,⟨10069,[]⟩,⟨10079,[]⟩,⟨10091,[]⟩,⟨10093,[]⟩,⟨10099,[]⟩,⟨10103,[]⟩,⟨10111,[]⟩,⟨10133,[]⟩,⟨10139,[]⟩,⟨10141,[]⟩,⟨10151,[]⟩,⟨10159,[]⟩,⟨10163,[]⟩,⟨10169,[]⟩]) (q := 9319) (stop := 10169) (primeBool_sound (n := 9319) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk1248 {i n j : ℕ} (hi : 1 ≤ i) (hl : 10169 ≤ n) (hu : n < 11093) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨10177,[]⟩,⟨10181,[]⟩,⟨10193,[]⟩,⟨10211,[]⟩,⟨10223,[]⟩,⟨10243,[]⟩,⟨10247,[]⟩,⟨10253,[]⟩,⟨10259,[]⟩,⟨10267,[]⟩,⟨10271,[]⟩,⟨10273,[]⟩,⟨10289,[]⟩,⟨10301,[]⟩,⟨10303,[]⟩,⟨10313,[]⟩,⟨10321,[]⟩,⟨10331,[]⟩,⟨10333,[]⟩,⟨10337,[]⟩,⟨10343,[]⟩,⟨10357,[]⟩,⟨10369,[]⟩,⟨10391,[]⟩,⟨10399,[]⟩,⟨10427,[]⟩,⟨10429,[]⟩,⟨10433,[]⟩,⟨10453,[]⟩,⟨10457,[]⟩,⟨10459,[]⟩,⟨10463,[]⟩,⟨10477,[]⟩,⟨10487,[]⟩,⟨10499,[]⟩,⟨10501,[]⟩,⟨10513,[]⟩,⟨10529,[]⟩,⟨10531,[]⟩,⟨10559,[]⟩,⟨10567,[]⟩,⟨10589,[]⟩,⟨10597,[]⟩,⟨10601,[]⟩,⟨10607,[]⟩,⟨10613,[]⟩,⟨10627,[]⟩,⟨10631,[]⟩,⟨10639,[]⟩,⟨10651,[]⟩,⟨10657,[]⟩,⟨10663,[]⟩,⟨10667,[]⟩,⟨10687,[]⟩,⟨10691,[]⟩,⟨10709,[]⟩,⟨10711,[]⟩,⟨10723,[]⟩,⟨10729,[]⟩,⟨10733,[]⟩,⟨10739,[]⟩,⟨10753,[]⟩,⟨10771,[]⟩,⟨10781,[]⟩,⟨10789,[]⟩,⟨10799,[]⟩,⟨10831,[]⟩,⟨10837,[]⟩,⟨10847,[]⟩,⟨10853,[]⟩,⟨10859,[]⟩,⟨10861,[]⟩,⟨10867,[]⟩,⟨10883,[]⟩,⟨10889,[]⟩,⟨10891,[]⟩,⟨10903,[]⟩,⟨10909,[]⟩,⟨10937,[]⟩,⟨10939,[]⟩,⟨10949,[]⟩,⟨10957,[]⟩,⟨10973,[]⟩,⟨10979,[]⟩,⟨10987,[]⟩,⟨10993,[]⟩,⟨11003,[]⟩,⟨11027,[]⟩,⟨11047,[]⟩,⟨11057,[]⟩,⟨11059,[]⟩,⟨11069,[]⟩,⟨11071,[]⟩,⟨11083,[]⟩,⟨11087,[]⟩,⟨11093,[]⟩]) (q := 10169) (stop := 11093) (primeBool_sound (n := 10169) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk1344 {i n j : ℕ} (hi : 1 ≤ i) (hl : 11093 ≤ n) (hu : n < 12037) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨11113,[]⟩,⟨11117,[]⟩,⟨11119,[]⟩,⟨11131,[]⟩,⟨11149,[]⟩,⟨11159,[]⟩,⟨11161,[]⟩,⟨11171,[]⟩,⟨11173,[]⟩,⟨11177,[]⟩,⟨11197,[]⟩,⟨11213,[]⟩,⟨11239,[]⟩,⟨11243,[]⟩,⟨11251,[]⟩,⟨11257,[]⟩,⟨11261,[]⟩,⟨11273,[]⟩,⟨11279,[]⟩,⟨11287,[]⟩,⟨11299,[]⟩,⟨11311,[]⟩,⟨11317,[]⟩,⟨11321,[]⟩,⟨11329,[]⟩,⟨11351,[]⟩,⟨11353,[]⟩,⟨11369,[]⟩,⟨11383,[]⟩,⟨11393,[]⟩,⟨11399,[]⟩,⟨11411,[]⟩,⟨11423,[]⟩,⟨11437,[]⟩,⟨11443,[]⟩,⟨11447,[]⟩,⟨11467,[]⟩,⟨11471,[]⟩,⟨11483,[]⟩,⟨11489,[]⟩,⟨11491,[]⟩,⟨11497,[]⟩,⟨11503,[]⟩,⟨11519,[]⟩,⟨11527,[]⟩,⟨11549,[]⟩,⟨11551,[]⟩,⟨11579,[]⟩,⟨11587,[]⟩,⟨11593,[]⟩,⟨11597,[]⟩,⟨11617,[]⟩,⟨11621,[]⟩,⟨11633,[]⟩,⟨11657,[]⟩,⟨11677,[]⟩,⟨11681,[]⟩,⟨11689,[]⟩,⟨11699,[]⟩,⟨11701,[]⟩,⟨11717,[]⟩,⟨11719,[]⟩,⟨11731,[]⟩,⟨11743,[]⟩,⟨11777,[]⟩,⟨11779,[]⟩,⟨11783,[]⟩,⟨11789,[]⟩,⟨11801,[]⟩,⟨11807,[]⟩,⟨11813,[]⟩,⟨11821,[]⟩,⟨11827,[]⟩,⟨11831,[]⟩,⟨11833,[]⟩,⟨11839,[]⟩,⟨11863,[]⟩,⟨11867,[]⟩,⟨11887,[]⟩,⟨11897,[]⟩,⟨11903,[]⟩,⟨11909,[]⟩,⟨11923,[]⟩,⟨11927,[]⟩,⟨11933,[]⟩,⟨11939,[]⟩,⟨11941,[]⟩,⟨11953,[]⟩,⟨11959,[]⟩,⟨11969,[]⟩,⟨11971,[]⟩,⟨11981,[]⟩,⟨11987,[]⟩,⟨12007,[]⟩,⟨12011,[]⟩,⟨12037,[]⟩]) (q := 11093) (stop := 12037) (primeBool_sound (n := 11093) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk1440 {i n j : ℕ} (hi : 1 ≤ i) (hl : 12037 ≤ n) (hu : n < 12911) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨12041,[]⟩,⟨12043,[]⟩,⟨12049,[]⟩,⟨12071,[]⟩,⟨12073,[]⟩,⟨12097,[]⟩,⟨12101,[]⟩,⟨12107,[]⟩,⟨12109,[]⟩,⟨12113,[]⟩,⟨12119,[]⟩,⟨12143,[]⟩,⟨12149,[]⟩,⟨12157,[]⟩,⟨12161,[]⟩,⟨12163,[]⟩,⟨12197,[]⟩,⟨12203,[]⟩,⟨12211,[]⟩,⟨12227,[]⟩,⟨12239,[]⟩,⟨12241,[]⟩,⟨12251,[]⟩,⟨12253,[]⟩,⟨12263,[]⟩,⟨12269,[]⟩,⟨12277,[]⟩,⟨12281,[]⟩,⟨12289,[]⟩,⟨12301,[]⟩,⟨12323,[]⟩,⟨12329,[]⟩,⟨12343,[]⟩,⟨12347,[]⟩,⟨12373,[]⟩,⟨12377,[]⟩,⟨12379,[]⟩,⟨12391,[]⟩,⟨12401,[]⟩,⟨12409,[]⟩,⟨12413,[]⟩,⟨12421,[]⟩,⟨12433,[]⟩,⟨12437,[]⟩,⟨12451,[]⟩,⟨12457,[]⟩,⟨12473,[]⟩,⟨12479,[]⟩,⟨12487,[]⟩,⟨12491,[]⟩,⟨12497,[]⟩,⟨12503,[]⟩,⟨12511,[]⟩,⟨12517,[]⟩,⟨12527,[]⟩,⟨12539,[]⟩,⟨12541,[]⟩,⟨12547,[]⟩,⟨12553,[]⟩,⟨12569,[]⟩,⟨12577,[]⟩,⟨12583,[]⟩,⟨12589,[]⟩,⟨12601,[]⟩,⟨12611,[]⟩,⟨12613,[]⟩,⟨12619,[]⟩,⟨12637,[]⟩,⟨12641,[]⟩,⟨12647,[]⟩,⟨12653,[]⟩,⟨12659,[]⟩,⟨12671,[]⟩,⟨12689,[]⟩,⟨12697,[]⟩,⟨12703,[]⟩,⟨12713,[]⟩,⟨12721,[]⟩,⟨12739,[]⟩,⟨12743,[]⟩,⟨12757,[]⟩,⟨12763,[]⟩,⟨12781,[]⟩,⟨12791,[]⟩,⟨12799,[]⟩,⟨12809,[]⟩,⟨12821,[]⟩,⟨12823,[]⟩,⟨12829,[]⟩,⟨12841,[]⟩,⟨12853,[]⟩,⟨12889,[]⟩,⟨12893,[]⟩,⟨12899,[]⟩,⟨12907,[]⟩,⟨12911,[]⟩]) (q := 12037) (stop := 12911) (primeBool_sound (n := 12037) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk1536 {i n j : ℕ} (hi : 1 ≤ i) (hl : 12911 ≤ n) (hu : n < 13807) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨12917,[]⟩,⟨12919,[]⟩,⟨12923,[]⟩,⟨12941,[]⟩,⟨12953,[]⟩,⟨12959,[]⟩,⟨12967,[]⟩,⟨12973,[]⟩,⟨12979,[]⟩,⟨12983,[]⟩,⟨13001,[]⟩,⟨13003,[]⟩,⟨13007,[]⟩,⟨13009,[]⟩,⟨13033,[]⟩,⟨13037,[]⟩,⟨13043,[]⟩,⟨13049,[]⟩,⟨13063,[]⟩,⟨13093,[]⟩,⟨13099,[]⟩,⟨13103,[]⟩,⟨13109,[]⟩,⟨13121,[]⟩,⟨13127,[]⟩,⟨13147,[]⟩,⟨13151,[]⟩,⟨13159,[]⟩,⟨13163,[]⟩,⟨13171,[]⟩,⟨13177,[]⟩,⟨13183,[]⟩,⟨13187,[]⟩,⟨13217,[]⟩,⟨13219,[]⟩,⟨13229,[]⟩,⟨13241,[]⟩,⟨13249,[]⟩,⟨13259,[]⟩,⟨13267,[]⟩,⟨13291,[]⟩,⟨13297,[]⟩,⟨13309,[]⟩,⟨13313,[]⟩,⟨13327,[]⟩,⟨13331,[]⟩,⟨13337,[]⟩,⟨13339,[]⟩,⟨13367,[]⟩,⟨13381,[]⟩,⟨13397,[]⟩,⟨13399,[]⟩,⟨13411,[]⟩,⟨13417,[]⟩,⟨13421,[]⟩,⟨13441,[]⟩,⟨13451,[]⟩,⟨13457,[]⟩,⟨13463,[]⟩,⟨13469,[]⟩,⟨13477,[]⟩,⟨13487,[]⟩,⟨13499,[]⟩,⟨13513,[]⟩,⟨13523,[]⟩,⟨13537,[]⟩,⟨13553,[]⟩,⟨13567,[]⟩,⟨13577,[]⟩,⟨13591,[]⟩,⟨13597,[]⟩,⟨13613,[]⟩,⟨13619,[]⟩,⟨13627,[]⟩,⟨13633,[]⟩,⟨13649,[]⟩,⟨13669,[]⟩,⟨13679,[]⟩,⟨13681,[]⟩,⟨13687,[]⟩,⟨13691,[]⟩,⟨13693,[]⟩,⟨13697,[]⟩,⟨13709,[]⟩,⟨13711,[]⟩,⟨13721,[]⟩,⟨13723,[]⟩,⟨13729,[]⟩,⟨13751,[]⟩,⟨13757,[]⟩,⟨13759,[]⟩,⟨13763,[]⟩,⟨13781,[]⟩,⟨13789,[]⟩,⟨13799,[]⟩,⟨13807,[]⟩]) (q := 12911) (stop := 13807) (primeBool_sound (n := 12911) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk1632 {i n j : ℕ} (hi : 1 ≤ i) (hl : 13807 ≤ n) (hu : n < 14759) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨13829,[]⟩,⟨13831,[]⟩,⟨13841,[]⟩,⟨13859,[]⟩,⟨13873,[]⟩,⟨13877,[]⟩,⟨13879,[]⟩,⟨13883,[]⟩,⟨13901,[]⟩,⟨13903,[]⟩,⟨13907,[]⟩,⟨13913,[]⟩,⟨13921,[]⟩,⟨13931,[]⟩,⟨13933,[]⟩,⟨13963,[]⟩,⟨13967,[]⟩,⟨13997,[]⟩,⟨13999,[]⟩,⟨14009,[]⟩,⟨14011,[]⟩,⟨14029,[]⟩,⟨14033,[]⟩,⟨14051,[]⟩,⟨14057,[]⟩,⟨14071,[]⟩,⟨14081,[]⟩,⟨14083,[]⟩,⟨14087,[]⟩,⟨14107,[]⟩,⟨14143,[]⟩,⟨14149,[]⟩,⟨14153,[]⟩,⟨14159,[]⟩,⟨14173,[]⟩,⟨14177,[]⟩,⟨14197,[]⟩,⟨14207,[]⟩,⟨14221,[]⟩,⟨14243,[]⟩,⟨14249,[]⟩,⟨14251,[]⟩,⟨14281,[]⟩,⟨14293,[]⟩,⟨14303,[]⟩,⟨14321,[]⟩,⟨14323,[]⟩,⟨14327,[]⟩,⟨14341,[]⟩,⟨14347,[]⟩,⟨14369,[]⟩,⟨14387,[]⟩,⟨14389,[]⟩,⟨14401,[]⟩,⟨14407,[]⟩,⟨14411,[]⟩,⟨14419,[]⟩,⟨14423,[]⟩,⟨14431,[]⟩,⟨14437,[]⟩,⟨14447,[]⟩,⟨14449,[]⟩,⟨14461,[]⟩,⟨14479,[]⟩,⟨14489,[]⟩,⟨14503,[]⟩,⟨14519,[]⟩,⟨14533,[]⟩,⟨14537,[]⟩,⟨14543,[]⟩,⟨14549,[]⟩,⟨14551,[]⟩,⟨14557,[]⟩,⟨14561,[]⟩,⟨14563,[]⟩,⟨14591,[]⟩,⟨14593,[]⟩,⟨14621,[]⟩,⟨14627,[]⟩,⟨14629,[]⟩,⟨14633,[]⟩,⟨14639,[]⟩,⟨14653,[]⟩,⟨14657,[]⟩,⟨14669,[]⟩,⟨14683,[]⟩,⟨14699,[]⟩,⟨14713,[]⟩,⟨14717,[]⟩,⟨14723,[]⟩,⟨14731,[]⟩,⟨14737,[]⟩,⟨14741,[]⟩,⟨14747,[]⟩,⟨14753,[]⟩,⟨14759,[]⟩]) (q := 13807) (stop := 14759) (primeBool_sound (n := 13807) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk1728 {i n j : ℕ} (hi : 1 ≤ i) (hl : 14759 ≤ n) (hu : n < 15647) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨14767,[]⟩,⟨14771,[]⟩,⟨14779,[]⟩,⟨14783,[]⟩,⟨14797,[]⟩,⟨14813,[]⟩,⟨14821,[]⟩,⟨14827,[]⟩,⟨14831,[]⟩,⟨14843,[]⟩,⟨14851,[]⟩,⟨14867,[]⟩,⟨14869,[]⟩,⟨14879,[]⟩,⟨14887,[]⟩,⟨14891,[]⟩,⟨14897,[]⟩,⟨14923,[]⟩,⟨14929,[]⟩,⟨14939,[]⟩,⟨14947,[]⟩,⟨14951,[]⟩,⟨14957,[]⟩,⟨14969,[]⟩,⟨14983,[]⟩,⟨15013,[]⟩,⟨15017,[]⟩,⟨15031,[]⟩,⟨15053,[]⟩,⟨15061,[]⟩,⟨15073,[]⟩,⟨15077,[]⟩,⟨15083,[]⟩,⟨15091,[]⟩,⟨15101,[]⟩,⟨15107,[]⟩,⟨15121,[]⟩,⟨15131,[]⟩,⟨15137,[]⟩,⟨15139,[]⟩,⟨15149,[]⟩,⟨15161,[]⟩,⟨15173,[]⟩,⟨15187,[]⟩,⟨15193,[]⟩,⟨15199,[]⟩,⟨15217,[]⟩,⟨15227,[]⟩,⟨15233,[]⟩,⟨15241,[]⟩,⟨15259,[]⟩,⟨15263,[]⟩,⟨15269,[]⟩,⟨15271,[]⟩,⟨15277,[]⟩,⟨15287,[]⟩,⟨15289,[]⟩,⟨15299,[]⟩,⟨15307,[]⟩,⟨15313,[]⟩,⟨15319,[]⟩,⟨15329,[]⟩,⟨15331,[]⟩,⟨15349,[]⟩,⟨15359,[]⟩,⟨15361,[]⟩,⟨15373,[]⟩,⟨15377,[]⟩,⟨15383,[]⟩,⟨15391,[]⟩,⟨15401,[]⟩,⟨15413,[]⟩,⟨15427,[]⟩,⟨15439,[]⟩,⟨15443,[]⟩,⟨15451,[]⟩,⟨15461,[]⟩,⟨15467,[]⟩,⟨15473,[]⟩,⟨15493,[]⟩,⟨15497,[]⟩,⟨15511,[]⟩,⟨15527,[]⟩,⟨15541,[]⟩,⟨15551,[]⟩,⟨15559,[]⟩,⟨15569,[]⟩,⟨15581,[]⟩,⟨15583,[]⟩,⟨15601,[]⟩,⟨15607,[]⟩,⟨15619,[]⟩,⟨15629,[]⟩,⟨15641,[]⟩,⟨15643,[]⟩,⟨15647,[]⟩]) (q := 14759) (stop := 15647) (primeBool_sound (n := 14759) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk1824 {i n j : ℕ} (hi : 1 ≤ i) (hl : 15647 ≤ n) (hu : n < 16607) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨15649,[]⟩,⟨15661,[]⟩,⟨15667,[]⟩,⟨15671,[]⟩,⟨15679,[]⟩,⟨15683,[]⟩,⟨15727,[]⟩,⟨15731,[]⟩,⟨15733,[]⟩,⟨15737,[]⟩,⟨15739,[]⟩,⟨15749,[]⟩,⟨15761,[]⟩,⟨15767,[]⟩,⟨15773,[]⟩,⟨15787,[]⟩,⟨15791,[]⟩,⟨15797,[]⟩,⟨15803,[]⟩,⟨15809,[]⟩,⟨15817,[]⟩,⟨15823,[]⟩,⟨15859,[]⟩,⟨15877,[]⟩,⟨15881,[]⟩,⟨15887,[]⟩,⟨15889,[]⟩,⟨15901,[]⟩,⟨15907,[]⟩,⟨15913,[]⟩,⟨15919,[]⟩,⟨15923,[]⟩,⟨15937,[]⟩,⟨15959,[]⟩,⟨15971,[]⟩,⟨15973,[]⟩,⟨15991,[]⟩,⟨16001,[]⟩,⟨16007,[]⟩,⟨16033,[]⟩,⟨16057,[]⟩,⟨16061,[]⟩,⟨16063,[]⟩,⟨16067,[]⟩,⟨16069,[]⟩,⟨16073,[]⟩,⟨16087,[]⟩,⟨16091,[]⟩,⟨16097,[]⟩,⟨16103,[]⟩,⟨16111,[]⟩,⟨16127,[]⟩,⟨16139,[]⟩,⟨16141,[]⟩,⟨16183,[]⟩,⟨16187,[]⟩,⟨16189,[]⟩,⟨16193,[]⟩,⟨16217,[]⟩,⟨16223,[]⟩,⟨16229,[]⟩,⟨16231,[]⟩,⟨16249,[]⟩,⟨16253,[]⟩,⟨16267,[]⟩,⟨16273,[]⟩,⟨16301,[]⟩,⟨16319,[]⟩,⟨16333,[]⟩,⟨16339,[]⟩,⟨16349,[]⟩,⟨16361,[]⟩,⟨16363,[]⟩,⟨16369,[]⟩,⟨16381,[]⟩,⟨16411,[]⟩,⟨16417,[]⟩,⟨16421,[]⟩,⟨16427,[]⟩,⟨16433,[]⟩,⟨16447,[]⟩,⟨16451,[]⟩,⟨16453,[]⟩,⟨16477,[]⟩,⟨16481,[]⟩,⟨16487,[]⟩,⟨16493,[]⟩,⟨16519,[]⟩,⟨16529,[]⟩,⟨16547,[]⟩,⟨16553,[]⟩,⟨16561,[]⟩,⟨16567,[]⟩,⟨16573,[]⟩,⟨16603,[]⟩,⟨16607,[]⟩]) (q := 15647) (stop := 16607) (primeBool_sound (n := 15647) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk1920 {i n j : ℕ} (hi : 1 ≤ i) (hl : 16607 ≤ n) (hu : n < 17539) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨16619,[]⟩,⟨16631,[]⟩,⟨16633,[]⟩,⟨16649,[]⟩,⟨16651,[]⟩,⟨16657,[]⟩,⟨16661,[]⟩,⟨16673,[]⟩,⟨16691,[]⟩,⟨16693,[]⟩,⟨16699,[]⟩,⟨16703,[]⟩,⟨16729,[]⟩,⟨16741,[]⟩,⟨16747,[]⟩,⟨16759,[]⟩,⟨16763,[]⟩,⟨16787,[]⟩,⟨16811,[]⟩,⟨16823,[]⟩,⟨16829,[]⟩,⟨16831,[]⟩,⟨16843,[]⟩,⟨16871,[]⟩,⟨16879,[]⟩,⟨16883,[]⟩,⟨16889,[]⟩,⟨16901,[]⟩,⟨16903,[]⟩,⟨16921,[]⟩,⟨16927,[]⟩,⟨16931,[]⟩,⟨16937,[]⟩,⟨16943,[]⟩,⟨16963,[]⟩,⟨16979,[]⟩,⟨16981,[]⟩,⟨16987,[]⟩,⟨16993,[]⟩,⟨17011,[]⟩,⟨17021,[]⟩,⟨17027,[]⟩,⟨17029,[]⟩,⟨17033,[]⟩,⟨17041,[]⟩,⟨17047,[]⟩,⟨17053,[]⟩,⟨17077,[]⟩,⟨17093,[]⟩,⟨17099,[]⟩,⟨17107,[]⟩,⟨17117,[]⟩,⟨17123,[]⟩,⟨17137,[]⟩,⟨17159,[]⟩,⟨17167,[]⟩,⟨17183,[]⟩,⟨17189,[]⟩,⟨17191,[]⟩,⟨17203,[]⟩,⟨17207,[]⟩,⟨17209,[]⟩,⟨17231,[]⟩,⟨17239,[]⟩,⟨17257,[]⟩,⟨17291,[]⟩,⟨17293,[]⟩,⟨17299,[]⟩,⟨17317,[]⟩,⟨17321,[]⟩,⟨17327,[]⟩,⟨17333,[]⟩,⟨17341,[]⟩,⟨17351,[]⟩,⟨17359,[]⟩,⟨17377,[]⟩,⟨17383,[]⟩,⟨17387,[]⟩,⟨17389,[]⟩,⟨17393,[]⟩,⟨17401,[]⟩,⟨17417,[]⟩,⟨17419,[]⟩,⟨17431,[]⟩,⟨17443,[]⟩,⟨17449,[]⟩,⟨17467,[]⟩,⟨17471,[]⟩,⟨17477,[]⟩,⟨17483,[]⟩,⟨17489,[]⟩,⟨17491,[]⟩,⟨17497,[]⟩,⟨17509,[]⟩,⟨17519,[]⟩,⟨17539,[]⟩]) (q := 16607) (stop := 17539) (primeBool_sound (n := 16607) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk2016 {i n j : ℕ} (hi : 1 ≤ i) (hl : 17539 ≤ n) (hu : n < 18443) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨17551,[]⟩,⟨17569,[]⟩,⟨17573,[]⟩,⟨17579,[]⟩,⟨17581,[]⟩,⟨17597,[]⟩,⟨17599,[]⟩,⟨17609,[]⟩,⟨17623,[]⟩,⟨17627,[]⟩,⟨17657,[]⟩,⟨17659,[]⟩,⟨17669,[]⟩,⟨17681,[]⟩,⟨17683,[]⟩,⟨17707,[]⟩,⟨17713,[]⟩,⟨17729,[]⟩,⟨17737,[]⟩,⟨17747,[]⟩,⟨17749,[]⟩,⟨17761,[]⟩,⟨17783,[]⟩,⟨17789,[]⟩,⟨17791,[]⟩,⟨17807,[]⟩,⟨17827,[]⟩,⟨17837,[]⟩,⟨17839,[]⟩,⟨17851,[]⟩,⟨17863,[]⟩,⟨17881,[]⟩,⟨17891,[]⟩,⟨17903,[]⟩,⟨17909,[]⟩,⟨17911,[]⟩,⟨17921,[]⟩,⟨17923,[]⟩,⟨17929,[]⟩,⟨17939,[]⟩,⟨17957,[]⟩,⟨17959,[]⟩,⟨17971,[]⟩,⟨17977,[]⟩,⟨17981,[]⟩,⟨17987,[]⟩,⟨17989,[]⟩,⟨18013,[]⟩,⟨18041,[]⟩,⟨18043,[]⟩,⟨18047,[]⟩,⟨18049,[]⟩,⟨18059,[]⟩,⟨18061,[]⟩,⟨18077,[]⟩,⟨18089,[]⟩,⟨18097,[]⟩,⟨18119,[]⟩,⟨18121,[]⟩,⟨18127,[]⟩,⟨18131,[]⟩,⟨18133,[]⟩,⟨18143,[]⟩,⟨18149,[]⟩,⟨18169,[]⟩,⟨18181,[]⟩,⟨18191,[]⟩,⟨18199,[]⟩,⟨18211,[]⟩,⟨18217,[]⟩,⟨18223,[]⟩,⟨18229,[]⟩,⟨18233,[]⟩,⟨18251,[]⟩,⟨18253,[]⟩,⟨18257,[]⟩,⟨18269,[]⟩,⟨18287,[]⟩,⟨18289,[]⟩,⟨18301,[]⟩,⟨18307,[]⟩,⟨18311,[]⟩,⟨18313,[]⟩,⟨18329,[]⟩,⟨18341,[]⟩,⟨18353,[]⟩,⟨18367,[]⟩,⟨18371,[]⟩,⟨18379,[]⟩,⟨18397,[]⟩,⟨18401,[]⟩,⟨18413,[]⟩,⟨18427,[]⟩,⟨18433,[]⟩,⟨18439,[]⟩,⟨18443,[]⟩]) (q := 17539) (stop := 18443) (primeBool_sound (n := 17539) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk2112 {i n j : ℕ} (hi : 1 ≤ i) (hl : 18443 ≤ n) (hu : n < 19471) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨18451,[]⟩,⟨18457,[]⟩,⟨18461,[]⟩,⟨18481,[]⟩,⟨18493,[]⟩,⟨18503,[]⟩,⟨18517,[]⟩,⟨18521,[]⟩,⟨18523,[]⟩,⟨18539,[]⟩,⟨18541,[]⟩,⟨18553,[]⟩,⟨18583,[]⟩,⟨18587,[]⟩,⟨18593,[]⟩,⟨18617,[]⟩,⟨18637,[]⟩,⟨18661,[]⟩,⟨18671,[]⟩,⟨18679,[]⟩,⟨18691,[]⟩,⟨18701,[]⟩,⟨18713,[]⟩,⟨18719,[]⟩,⟨18731,[]⟩,⟨18743,[]⟩,⟨18749,[]⟩,⟨18757,[]⟩,⟨18773,[]⟩,⟨18787,[]⟩,⟨18793,[]⟩,⟨18797,[]⟩,⟨18803,[]⟩,⟨18839,[]⟩,⟨18859,[]⟩,⟨18869,[]⟩,⟨18899,[]⟩,⟨18911,[]⟩,⟨18913,[]⟩,⟨18917,[]⟩,⟨18919,[]⟩,⟨18947,[]⟩,⟨18959,[]⟩,⟨18973,[]⟩,⟨18979,[]⟩,⟨19001,[]⟩,⟨19009,[]⟩,⟨19013,[]⟩,⟨19031,[]⟩,⟨19037,[]⟩,⟨19051,[]⟩,⟨19069,[]⟩,⟨19073,[]⟩,⟨19079,[]⟩,⟨19081,[]⟩,⟨19087,[]⟩,⟨19121,[]⟩,⟨19139,[]⟩,⟨19141,[]⟩,⟨19157,[]⟩,⟨19163,[]⟩,⟨19181,[]⟩,⟨19183,[]⟩,⟨19207,[]⟩,⟨19211,[]⟩,⟨19213,[]⟩,⟨19219,[]⟩,⟨19231,[]⟩,⟨19237,[]⟩,⟨19249,[]⟩,⟨19259,[]⟩,⟨19267,[]⟩,⟨19273,[]⟩,⟨19289,[]⟩,⟨19301,[]⟩,⟨19309,[]⟩,⟨19319,[]⟩,⟨19333,[]⟩,⟨19373,[]⟩,⟨19379,[]⟩,⟨19381,[]⟩,⟨19387,[]⟩,⟨19391,[]⟩,⟨19403,[]⟩,⟨19417,[]⟩,⟨19421,[]⟩,⟨19423,[]⟩,⟨19427,[]⟩,⟨19429,[]⟩,⟨19433,[]⟩,⟨19441,[]⟩,⟨19447,[]⟩,⟨19457,[]⟩,⟨19463,[]⟩,⟨19469,[]⟩,⟨19471,[]⟩]) (q := 18443) (stop := 19471) (primeBool_sound (n := 18443) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk2208 {i n j : ℕ} (hi : 1 ≤ i) (hl : 19471 ≤ n) (hu : n < 20399) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨19477,[]⟩,⟨19483,[]⟩,⟨19489,[]⟩,⟨19501,[]⟩,⟨19507,[]⟩,⟨19531,[]⟩,⟨19541,[]⟩,⟨19543,[]⟩,⟨19553,[]⟩,⟨19559,[]⟩,⟨19571,[]⟩,⟨19577,[]⟩,⟨19583,[]⟩,⟨19597,[]⟩,⟨19603,[]⟩,⟨19609,[]⟩,⟨19661,[]⟩,⟨19681,[]⟩,⟨19687,[]⟩,⟨19697,[]⟩,⟨19699,[]⟩,⟨19709,[]⟩,⟨19717,[]⟩,⟨19727,[]⟩,⟨19739,[]⟩,⟨19751,[]⟩,⟨19753,[]⟩,⟨19759,[]⟩,⟨19763,[]⟩,⟨19777,[]⟩,⟨19793,[]⟩,⟨19801,[]⟩,⟨19813,[]⟩,⟨19819,[]⟩,⟨19841,[]⟩,⟨19843,[]⟩,⟨19853,[]⟩,⟨19861,[]⟩,⟨19867,[]⟩,⟨19889,[]⟩,⟨19891,[]⟩,⟨19913,[]⟩,⟨19919,[]⟩,⟨19927,[]⟩,⟨19937,[]⟩,⟨19949,[]⟩,⟨19961,[]⟩,⟨19963,[]⟩,⟨19973,[]⟩,⟨19979,[]⟩,⟨19991,[]⟩,⟨19993,[]⟩,⟨19997,[]⟩,⟨20011,[]⟩,⟨20021,[]⟩,⟨20023,[]⟩,⟨20029,[]⟩,⟨20047,[]⟩,⟨20051,[]⟩,⟨20063,[]⟩,⟨20071,[]⟩,⟨20089,[]⟩,⟨20101,[]⟩,⟨20107,[]⟩,⟨20113,[]⟩,⟨20117,[]⟩,⟨20123,[]⟩,⟨20129,[]⟩,⟨20143,[]⟩,⟨20147,[]⟩,⟨20149,[]⟩,⟨20161,[]⟩,⟨20173,[]⟩,⟨20177,[]⟩,⟨20183,[]⟩,⟨20201,[]⟩,⟨20219,[]⟩,⟨20231,[]⟩,⟨20233,[]⟩,⟨20249,[]⟩,⟨20261,[]⟩,⟨20269,[]⟩,⟨20287,[]⟩,⟨20297,[]⟩,⟨20323,[]⟩,⟨20327,[]⟩,⟨20333,[]⟩,⟨20341,[]⟩,⟨20347,[]⟩,⟨20353,[]⟩,⟨20357,[]⟩,⟨20359,[]⟩,⟨20369,[]⟩,⟨20389,[]⟩,⟨20393,[]⟩,⟨20399,[]⟩]) (q := 19471) (stop := 20399) (primeBool_sound (n := 19471) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk2304 {i n j : ℕ} (hi : 1 ≤ i) (hl : 20399 ≤ n) (hu : n < 21391) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨20407,[]⟩,⟨20411,[]⟩,⟨20431,[]⟩,⟨20441,[]⟩,⟨20443,[]⟩,⟨20477,[]⟩,⟨20479,[]⟩,⟨20483,[]⟩,⟨20507,[]⟩,⟨20509,[]⟩,⟨20521,[]⟩,⟨20533,[]⟩,⟨20543,[]⟩,⟨20549,[]⟩,⟨20551,[]⟩,⟨20563,[]⟩,⟨20593,[]⟩,⟨20599,[]⟩,⟨20611,[]⟩,⟨20627,[]⟩,⟨20639,[]⟩,⟨20641,[]⟩,⟨20663,[]⟩,⟨20681,[]⟩,⟨20693,[]⟩,⟨20707,[]⟩,⟨20717,[]⟩,⟨20719,[]⟩,⟨20731,[]⟩,⟨20743,[]⟩,⟨20747,[]⟩,⟨20749,[]⟩,⟨20753,[]⟩,⟨20759,[]⟩,⟨20771,[]⟩,⟨20773,[]⟩,⟨20789,[]⟩,⟨20807,[]⟩,⟨20809,[]⟩,⟨20849,[]⟩,⟨20857,[]⟩,⟨20873,[]⟩,⟨20879,[]⟩,⟨20887,[]⟩,⟨20897,[]⟩,⟨20899,[]⟩,⟨20903,[]⟩,⟨20921,[]⟩,⟨20929,[]⟩,⟨20939,[]⟩,⟨20947,[]⟩,⟨20959,[]⟩,⟨20963,[]⟩,⟨20981,[]⟩,⟨20983,[]⟩,⟨21001,[]⟩,⟨21011,[]⟩,⟨21013,[]⟩,⟨21017,[]⟩,⟨21019,[]⟩,⟨21023,[]⟩,⟨21031,[]⟩,⟨21059,[]⟩,⟨21061,[]⟩,⟨21067,[]⟩,⟨21089,[]⟩,⟨21101,[]⟩,⟨21107,[]⟩,⟨21121,[]⟩,⟨21139,[]⟩,⟨21143,[]⟩,⟨21149,[]⟩,⟨21157,[]⟩,⟨21163,[]⟩,⟨21169,[]⟩,⟨21179,[]⟩,⟨21187,[]⟩,⟨21191,[]⟩,⟨21193,[]⟩,⟨21211,[]⟩,⟨21221,[]⟩,⟨21227,[]⟩,⟨21247,[]⟩,⟨21269,[]⟩,⟨21277,[]⟩,⟨21283,[]⟩,⟨21313,[]⟩,⟨21317,[]⟩,⟨21319,[]⟩,⟨21323,[]⟩,⟨21341,[]⟩,⟨21347,[]⟩,⟨21377,[]⟩,⟨21379,[]⟩,⟨21383,[]⟩,⟨21391,[]⟩]) (q := 20399) (stop := 21391) (primeBool_sound (n := 20399) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk2400 {i n j : ℕ} (hi : 1 ≤ i) (hl : 21391 ≤ n) (hu : n < 22283) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨21397,[]⟩,⟨21401,[]⟩,⟨21407,[]⟩,⟨21419,[]⟩,⟨21433,[]⟩,⟨21467,[]⟩,⟨21481,[]⟩,⟨21487,[]⟩,⟨21491,[]⟩,⟨21493,[]⟩,⟨21499,[]⟩,⟨21503,[]⟩,⟨21517,[]⟩,⟨21521,[]⟩,⟨21523,[]⟩,⟨21529,[]⟩,⟨21557,[]⟩,⟨21559,[]⟩,⟨21563,[]⟩,⟨21569,[]⟩,⟨21577,[]⟩,⟨21587,[]⟩,⟨21589,[]⟩,⟨21599,[]⟩,⟨21601,[]⟩,⟨21611,[]⟩,⟨21613,[]⟩,⟨21617,[]⟩,⟨21647,[]⟩,⟨21649,[]⟩,⟨21661,[]⟩,⟨21673,[]⟩,⟨21683,[]⟩,⟨21701,[]⟩,⟨21713,[]⟩,⟨21727,[]⟩,⟨21737,[]⟩,⟨21739,[]⟩,⟨21751,[]⟩,⟨21757,[]⟩,⟨21767,[]⟩,⟨21773,[]⟩,⟨21787,[]⟩,⟨21799,[]⟩,⟨21803,[]⟩,⟨21817,[]⟩,⟨21821,[]⟩,⟨21839,[]⟩,⟨21841,[]⟩,⟨21851,[]⟩,⟨21859,[]⟩,⟨21863,[]⟩,⟨21871,[]⟩,⟨21881,[]⟩,⟨21893,[]⟩,⟨21911,[]⟩,⟨21929,[]⟩,⟨21937,[]⟩,⟨21943,[]⟩,⟨21961,[]⟩,⟨21977,[]⟩,⟨21991,[]⟩,⟨21997,[]⟩,⟨22003,[]⟩,⟨22013,[]⟩,⟨22027,[]⟩,⟨22031,[]⟩,⟨22037,[]⟩,⟨22039,[]⟩,⟨22051,[]⟩,⟨22063,[]⟩,⟨22067,[]⟩,⟨22073,[]⟩,⟨22079,[]⟩,⟨22091,[]⟩,⟨22093,[]⟩,⟨22109,[]⟩,⟨22111,[]⟩,⟨22123,[]⟩,⟨22129,[]⟩,⟨22133,[]⟩,⟨22147,[]⟩,⟨22153,[]⟩,⟨22157,[]⟩,⟨22159,[]⟩,⟨22171,[]⟩,⟨22189,[]⟩,⟨22193,[]⟩,⟨22229,[]⟩,⟨22247,[]⟩,⟨22259,[]⟩,⟨22271,[]⟩,⟨22273,[]⟩,⟨22277,[]⟩,⟨22279,[]⟩,⟨22283,[]⟩]) (q := 21391) (stop := 22283) (primeBool_sound (n := 21391) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk2496 {i n j : ℕ} (hi : 1 ≤ i) (hl : 22283 ≤ n) (hu : n < 23251) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨22291,[]⟩,⟨22303,[]⟩,⟨22307,[]⟩,⟨22343,[]⟩,⟨22349,[]⟩,⟨22367,[]⟩,⟨22369,[]⟩,⟨22381,[]⟩,⟨22391,[]⟩,⟨22397,[]⟩,⟨22409,[]⟩,⟨22433,[]⟩,⟨22441,[]⟩,⟨22447,[]⟩,⟨22453,[]⟩,⟨22469,[]⟩,⟨22481,[]⟩,⟨22483,[]⟩,⟨22501,[]⟩,⟨22511,[]⟩,⟨22531,[]⟩,⟨22541,[]⟩,⟨22543,[]⟩,⟨22549,[]⟩,⟨22567,[]⟩,⟨22571,[]⟩,⟨22573,[]⟩,⟨22613,[]⟩,⟨22619,[]⟩,⟨22621,[]⟩,⟨22637,[]⟩,⟨22639,[]⟩,⟨22643,[]⟩,⟨22651,[]⟩,⟨22669,[]⟩,⟨22679,[]⟩,⟨22691,[]⟩,⟨22697,[]⟩,⟨22699,[]⟩,⟨22709,[]⟩,⟨22717,[]⟩,⟨22721,[]⟩,⟨22727,[]⟩,⟨22739,[]⟩,⟨22741,[]⟩,⟨22751,[]⟩,⟨22769,[]⟩,⟨22777,[]⟩,⟨22783,[]⟩,⟨22787,[]⟩,⟨22807,[]⟩,⟨22811,[]⟩,⟨22817,[]⟩,⟨22853,[]⟩,⟨22859,[]⟩,⟨22861,[]⟩,⟨22871,[]⟩,⟨22877,[]⟩,⟨22901,[]⟩,⟨22907,[]⟩,⟨22921,[]⟩,⟨22937,[]⟩,⟨22943,[]⟩,⟨22961,[]⟩,⟨22963,[]⟩,⟨22973,[]⟩,⟨22993,[]⟩,⟨23003,[]⟩,⟨23011,[]⟩,⟨23017,[]⟩,⟨23021,[]⟩,⟨23027,[]⟩,⟨23029,[]⟩,⟨23039,[]⟩,⟨23041,[]⟩,⟨23053,[]⟩,⟨23057,[]⟩,⟨23059,[]⟩,⟨23063,[]⟩,⟨23071,[]⟩,⟨23081,[]⟩,⟨23087,[]⟩,⟨23099,[]⟩,⟨23117,[]⟩,⟨23131,[]⟩,⟨23143,[]⟩,⟨23159,[]⟩,⟨23167,[]⟩,⟨23173,[]⟩,⟨23189,[]⟩,⟨23197,[]⟩,⟨23201,[]⟩,⟨23203,[]⟩,⟨23209,[]⟩,⟨23227,[]⟩,⟨23251,[]⟩]) (q := 22283) (stop := 23251) (primeBool_sound (n := 22283) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk2592 {i n j : ℕ} (hi : 1 ≤ i) (hl : 23251 ≤ n) (hu : n < 24151) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨23269,[]⟩,⟨23279,[]⟩,⟨23291,[]⟩,⟨23293,[]⟩,⟨23297,[]⟩,⟨23311,[]⟩,⟨23321,[]⟩,⟨23327,[]⟩,⟨23333,[]⟩,⟨23339,[]⟩,⟨23357,[]⟩,⟨23369,[]⟩,⟨23371,[]⟩,⟨23399,[]⟩,⟨23417,[]⟩,⟨23431,[]⟩,⟨23447,[]⟩,⟨23459,[]⟩,⟨23473,[]⟩,⟨23497,[]⟩,⟨23509,[]⟩,⟨23531,[]⟩,⟨23537,[]⟩,⟨23539,[]⟩,⟨23549,[]⟩,⟨23557,[]⟩,⟨23561,[]⟩,⟨23563,[]⟩,⟨23567,[]⟩,⟨23581,[]⟩,⟨23593,[]⟩,⟨23599,[]⟩,⟨23603,[]⟩,⟨23609,[]⟩,⟨23623,[]⟩,⟨23627,[]⟩,⟨23629,[]⟩,⟨23633,[]⟩,⟨23663,[]⟩,⟨23669,[]⟩,⟨23671,[]⟩,⟨23677,[]⟩,⟨23687,[]⟩,⟨23689,[]⟩,⟨23719,[]⟩,⟨23741,[]⟩,⟨23743,[]⟩,⟨23747,[]⟩,⟨23753,[]⟩,⟨23761,[]⟩,⟨23767,[]⟩,⟨23773,[]⟩,⟨23789,[]⟩,⟨23801,[]⟩,⟨23813,[]⟩,⟨23819,[]⟩,⟨23827,[]⟩,⟨23831,[]⟩,⟨23833,[]⟩,⟨23857,[]⟩,⟨23869,[]⟩,⟨23873,[]⟩,⟨23879,[]⟩,⟨23887,[]⟩,⟨23893,[]⟩,⟨23899,[]⟩,⟨23909,[]⟩,⟨23911,[]⟩,⟨23917,[]⟩,⟨23929,[]⟩,⟨23957,[]⟩,⟨23971,[]⟩,⟨23977,[]⟩,⟨23981,[]⟩,⟨23993,[]⟩,⟨24001,[]⟩,⟨24007,[]⟩,⟨24019,[]⟩,⟨24023,[]⟩,⟨24029,[]⟩,⟨24043,[]⟩,⟨24049,[]⟩,⟨24061,[]⟩,⟨24071,[]⟩,⟨24077,[]⟩,⟨24083,[]⟩,⟨24091,[]⟩,⟨24097,[]⟩,⟨24103,[]⟩,⟨24107,[]⟩,⟨24109,[]⟩,⟨24113,[]⟩,⟨24121,[]⟩,⟨24133,[]⟩,⟨24137,[]⟩,⟨24151,[]⟩]) (q := 23251) (stop := 24151) (primeBool_sound (n := 23251) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk2688 {i n j : ℕ} (hi : 1 ≤ i) (hl : 24151 ≤ n) (hu : n < 25243) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨24169,[]⟩,⟨24179,[]⟩,⟨24181,[]⟩,⟨24197,[]⟩,⟨24203,[]⟩,⟨24223,[]⟩,⟨24229,[]⟩,⟨24239,[]⟩,⟨24247,[]⟩,⟨24251,[]⟩,⟨24281,[]⟩,⟨24317,[]⟩,⟨24329,[]⟩,⟨24337,[]⟩,⟨24359,[]⟩,⟨24371,[]⟩,⟨24373,[]⟩,⟨24379,[]⟩,⟨24391,[]⟩,⟨24407,[]⟩,⟨24413,[]⟩,⟨24419,[]⟩,⟨24421,[]⟩,⟨24439,[]⟩,⟨24443,[]⟩,⟨24469,[]⟩,⟨24473,[]⟩,⟨24481,[]⟩,⟨24499,[]⟩,⟨24509,[]⟩,⟨24517,[]⟩,⟨24527,[]⟩,⟨24533,[]⟩,⟨24547,[]⟩,⟨24551,[]⟩,⟨24571,[]⟩,⟨24593,[]⟩,⟨24611,[]⟩,⟨24623,[]⟩,⟨24631,[]⟩,⟨24659,[]⟩,⟨24671,[]⟩,⟨24677,[]⟩,⟨24683,[]⟩,⟨24691,[]⟩,⟨24697,[]⟩,⟨24709,[]⟩,⟨24733,[]⟩,⟨24749,[]⟩,⟨24763,[]⟩,⟨24767,[]⟩,⟨24781,[]⟩,⟨24793,[]⟩,⟨24799,[]⟩,⟨24809,[]⟩,⟨24821,[]⟩,⟨24841,[]⟩,⟨24847,[]⟩,⟨24851,[]⟩,⟨24859,[]⟩,⟨24877,[]⟩,⟨24889,[]⟩,⟨24907,[]⟩,⟨24917,[]⟩,⟨24919,[]⟩,⟨24923,[]⟩,⟨24943,[]⟩,⟨24953,[]⟩,⟨24967,[]⟩,⟨24971,[]⟩,⟨24977,[]⟩,⟨24979,[]⟩,⟨24989,[]⟩,⟨25013,[]⟩,⟨25031,[]⟩,⟨25033,[]⟩,⟨25037,[]⟩,⟨25057,[]⟩,⟨25073,[]⟩,⟨25087,[]⟩,⟨25097,[]⟩,⟨25111,[]⟩,⟨25117,[]⟩,⟨25121,[]⟩,⟨25127,[]⟩,⟨25147,[]⟩,⟨25153,[]⟩,⟨25163,[]⟩,⟨25169,[]⟩,⟨25171,[]⟩,⟨25183,[]⟩,⟨25189,[]⟩,⟨25219,[]⟩,⟨25229,[]⟩,⟨25237,[]⟩,⟨25243,[]⟩]) (q := 24151) (stop := 25243) (primeBool_sound (n := 24151) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk2784 {i n j : ℕ} (hi : 1 ≤ i) (hl : 25243 ≤ n) (hu : n < 26209) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨25247,[]⟩,⟨25253,[]⟩,⟨25261,[]⟩,⟨25301,[]⟩,⟨25303,[]⟩,⟨25307,[]⟩,⟨25309,[]⟩,⟨25321,[]⟩,⟨25339,[]⟩,⟨25343,[]⟩,⟨25349,[]⟩,⟨25357,[]⟩,⟨25367,[]⟩,⟨25373,[]⟩,⟨25391,[]⟩,⟨25409,[]⟩,⟨25411,[]⟩,⟨25423,[]⟩,⟨25439,[]⟩,⟨25447,[]⟩,⟨25453,[]⟩,⟨25457,[]⟩,⟨25463,[]⟩,⟨25469,[]⟩,⟨25471,[]⟩,⟨25523,[]⟩,⟨25537,[]⟩,⟨25541,[]⟩,⟨25561,[]⟩,⟨25577,[]⟩,⟨25579,[]⟩,⟨25583,[]⟩,⟨25589,[]⟩,⟨25601,[]⟩,⟨25603,[]⟩,⟨25609,[]⟩,⟨25621,[]⟩,⟨25633,[]⟩,⟨25639,[]⟩,⟨25643,[]⟩,⟨25657,[]⟩,⟨25667,[]⟩,⟨25673,[]⟩,⟨25679,[]⟩,⟨25693,[]⟩,⟨25703,[]⟩,⟨25717,[]⟩,⟨25733,[]⟩,⟨25741,[]⟩,⟨25747,[]⟩,⟨25759,[]⟩,⟨25763,[]⟩,⟨25771,[]⟩,⟨25793,[]⟩,⟨25799,[]⟩,⟨25801,[]⟩,⟨25819,[]⟩,⟨25841,[]⟩,⟨25847,[]⟩,⟨25849,[]⟩,⟨25867,[]⟩,⟨25873,[]⟩,⟨25889,[]⟩,⟨25903,[]⟩,⟨25913,[]⟩,⟨25919,[]⟩,⟨25931,[]⟩,⟨25933,[]⟩,⟨25939,[]⟩,⟨25943,[]⟩,⟨25951,[]⟩,⟨25969,[]⟩,⟨25981,[]⟩,⟨25997,[]⟩,⟨25999,[]⟩,⟨26003,[]⟩,⟨26017,[]⟩,⟨26021,[]⟩,⟨26029,[]⟩,⟨26041,[]⟩,⟨26053,[]⟩,⟨26083,[]⟩,⟨26099,[]⟩,⟨26107,[]⟩,⟨26111,[]⟩,⟨26113,[]⟩,⟨26119,[]⟩,⟨26141,[]⟩,⟨26153,[]⟩,⟨26161,[]⟩,⟨26171,[]⟩,⟨26177,[]⟩,⟨26183,[]⟩,⟨26189,[]⟩,⟨26203,[]⟩,⟨26209,[]⟩]) (q := 25243) (stop := 26209) (primeBool_sound (n := 25243) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk2880 {i n j : ℕ} (hi : 1 ≤ i) (hl : 26209 ≤ n) (hu : n < 27179) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨26227,[]⟩,⟨26237,[]⟩,⟨26249,[]⟩,⟨26251,[]⟩,⟨26261,[]⟩,⟨26263,[]⟩,⟨26267,[]⟩,⟨26293,[]⟩,⟨26297,[]⟩,⟨26309,[]⟩,⟨26317,[]⟩,⟨26321,[]⟩,⟨26339,[]⟩,⟨26347,[]⟩,⟨26357,[]⟩,⟨26371,[]⟩,⟨26387,[]⟩,⟨26393,[]⟩,⟨26399,[]⟩,⟨26407,[]⟩,⟨26417,[]⟩,⟨26423,[]⟩,⟨26431,[]⟩,⟨26437,[]⟩,⟨26449,[]⟩,⟨26459,[]⟩,⟨26479,[]⟩,⟨26489,[]⟩,⟨26497,[]⟩,⟨26501,[]⟩,⟨26513,[]⟩,⟨26539,[]⟩,⟨26557,[]⟩,⟨26561,[]⟩,⟨26573,[]⟩,⟨26591,[]⟩,⟨26597,[]⟩,⟨26627,[]⟩,⟨26633,[]⟩,⟨26641,[]⟩,⟨26647,[]⟩,⟨26669,[]⟩,⟨26681,[]⟩,⟨26683,[]⟩,⟨26687,[]⟩,⟨26693,[]⟩,⟨26699,[]⟩,⟨26701,[]⟩,⟨26711,[]⟩,⟨26713,[]⟩,⟨26717,[]⟩,⟨26723,[]⟩,⟨26729,[]⟩,⟨26731,[]⟩,⟨26737,[]⟩,⟨26759,[]⟩,⟨26777,[]⟩,⟨26783,[]⟩,⟨26801,[]⟩,⟨26813,[]⟩,⟨26821,[]⟩,⟨26833,[]⟩,⟨26839,[]⟩,⟨26849,[]⟩,⟨26861,[]⟩,⟨26863,[]⟩,⟨26879,[]⟩,⟨26881,[]⟩,⟨26891,[]⟩,⟨26893,[]⟩,⟨26903,[]⟩,⟨26921,[]⟩,⟨26927,[]⟩,⟨26947,[]⟩,⟨26951,[]⟩,⟨26953,[]⟩,⟨26959,[]⟩,⟨26981,[]⟩,⟨26987,[]⟩,⟨26993,[]⟩,⟨27011,[]⟩,⟨27017,[]⟩,⟨27031,[]⟩,⟨27043,[]⟩,⟨27059,[]⟩,⟨27061,[]⟩,⟨27067,[]⟩,⟨27073,[]⟩,⟨27077,[]⟩,⟨27091,[]⟩,⟨27103,[]⟩,⟨27107,[]⟩,⟨27109,[]⟩,⟨27127,[]⟩,⟨27143,[]⟩,⟨27179,[]⟩]) (q := 26209) (stop := 27179) (primeBool_sound (n := 26209) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk2976 {i n j : ℕ} (hi : 1 ≤ i) (hl : 27179 ≤ n) (hu : n < 28183) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨27191,[]⟩,⟨27197,[]⟩,⟨27211,[]⟩,⟨27239,[]⟩,⟨27241,[]⟩,⟨27253,[]⟩,⟨27259,[]⟩,⟨27271,[]⟩,⟨27277,[]⟩,⟨27281,[]⟩,⟨27283,[]⟩,⟨27299,[]⟩,⟨27329,[]⟩,⟨27337,[]⟩,⟨27361,[]⟩,⟨27367,[]⟩,⟨27397,[]⟩,⟨27407,[]⟩,⟨27409,[]⟩,⟨27427,[]⟩,⟨27431,[]⟩,⟨27437,[]⟩,⟨27449,[]⟩,⟨27457,[]⟩,⟨27479,[]⟩,⟨27481,[]⟩,⟨27487,[]⟩,⟨27509,[]⟩,⟨27527,[]⟩,⟨27529,[]⟩,⟨27539,[]⟩,⟨27541,[]⟩,⟨27551,[]⟩,⟨27581,[]⟩,⟨27583,[]⟩,⟨27611,[]⟩,⟨27617,[]⟩,⟨27631,[]⟩,⟨27647,[]⟩,⟨27653,[]⟩,⟨27673,[]⟩,⟨27689,[]⟩,⟨27691,[]⟩,⟨27697,[]⟩,⟨27701,[]⟩,⟨27733,[]⟩,⟨27737,[]⟩,⟨27739,[]⟩,⟨27743,[]⟩,⟨27749,[]⟩,⟨27751,[]⟩,⟨27763,[]⟩,⟨27767,[]⟩,⟨27773,[]⟩,⟨27779,[]⟩,⟨27791,[]⟩,⟨27793,[]⟩,⟨27799,[]⟩,⟨27803,[]⟩,⟨27809,[]⟩,⟨27817,[]⟩,⟨27823,[]⟩,⟨27827,[]⟩,⟨27847,[]⟩,⟨27851,[]⟩,⟨27883,[]⟩,⟨27893,[]⟩,⟨27901,[]⟩,⟨27917,[]⟩,⟨27919,[]⟩,⟨27941,[]⟩,⟨27943,[]⟩,⟨27947,[]⟩,⟨27953,[]⟩,⟨27961,[]⟩,⟨27967,[]⟩,⟨27983,[]⟩,⟨27997,[]⟩,⟨28001,[]⟩,⟨28019,[]⟩,⟨28027,[]⟩,⟨28031,[]⟩,⟨28051,[]⟩,⟨28057,[]⟩,⟨28069,[]⟩,⟨28081,[]⟩,⟨28087,[]⟩,⟨28097,[]⟩,⟨28099,[]⟩,⟨28109,[]⟩,⟨28111,[]⟩,⟨28123,[]⟩,⟨28151,[]⟩,⟨28163,[]⟩,⟨28181,[]⟩,⟨28183,[]⟩]) (q := 27179) (stop := 28183) (primeBool_sound (n := 27179) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk3072 {i n j : ℕ} (hi : 1 ≤ i) (hl : 28183 ≤ n) (hu : n < 29153) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨28201,[]⟩,⟨28211,[]⟩,⟨28219,[]⟩,⟨28229,[]⟩,⟨28277,[]⟩,⟨28279,[]⟩,⟨28283,[]⟩,⟨28289,[]⟩,⟨28297,[]⟩,⟨28307,[]⟩,⟨28309,[]⟩,⟨28319,[]⟩,⟨28349,[]⟩,⟨28351,[]⟩,⟨28387,[]⟩,⟨28393,[]⟩,⟨28403,[]⟩,⟨28409,[]⟩,⟨28411,[]⟩,⟨28429,[]⟩,⟨28433,[]⟩,⟨28439,[]⟩,⟨28447,[]⟩,⟨28463,[]⟩,⟨28477,[]⟩,⟨28493,[]⟩,⟨28499,[]⟩,⟨28513,[]⟩,⟨28517,[]⟩,⟨28537,[]⟩,⟨28541,[]⟩,⟨28547,[]⟩,⟨28549,[]⟩,⟨28559,[]⟩,⟨28571,[]⟩,⟨28573,[]⟩,⟨28579,[]⟩,⟨28591,[]⟩,⟨28597,[]⟩,⟨28603,[]⟩,⟨28607,[]⟩,⟨28619,[]⟩,⟨28621,[]⟩,⟨28627,[]⟩,⟨28631,[]⟩,⟨28643,[]⟩,⟨28649,[]⟩,⟨28657,[]⟩,⟨28661,[]⟩,⟨28663,[]⟩,⟨28669,[]⟩,⟨28687,[]⟩,⟨28697,[]⟩,⟨28703,[]⟩,⟨28711,[]⟩,⟨28723,[]⟩,⟨28729,[]⟩,⟨28751,[]⟩,⟨28753,[]⟩,⟨28759,[]⟩,⟨28771,[]⟩,⟨28789,[]⟩,⟨28793,[]⟩,⟨28807,[]⟩,⟨28813,[]⟩,⟨28817,[]⟩,⟨28837,[]⟩,⟨28843,[]⟩,⟨28859,[]⟩,⟨28867,[]⟩,⟨28871,[]⟩,⟨28879,[]⟩,⟨28901,[]⟩,⟨28909,[]⟩,⟨28921,[]⟩,⟨28927,[]⟩,⟨28933,[]⟩,⟨28949,[]⟩,⟨28961,[]⟩,⟨28979,[]⟩,⟨29009,[]⟩,⟨29017,[]⟩,⟨29021,[]⟩,⟨29023,[]⟩,⟨29027,[]⟩,⟨29033,[]⟩,⟨29059,[]⟩,⟨29063,[]⟩,⟨29077,[]⟩,⟨29101,[]⟩,⟨29123,[]⟩,⟨29129,[]⟩,⟨29131,[]⟩,⟨29137,[]⟩,⟨29147,[]⟩,⟨29153,[]⟩]) (q := 28183) (stop := 29153) (primeBool_sound (n := 28183) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk3168 {i n j : ℕ} (hi : 1 ≤ i) (hl : 29153 ≤ n) (hu : n < 30187) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨29167,[]⟩,⟨29173,[]⟩,⟨29179,[]⟩,⟨29191,[]⟩,⟨29201,[]⟩,⟨29207,[]⟩,⟨29209,[]⟩,⟨29221,[]⟩,⟨29231,[]⟩,⟨29243,[]⟩,⟨29251,[]⟩,⟨29269,[]⟩,⟨29287,[]⟩,⟨29297,[]⟩,⟨29303,[]⟩,⟨29311,[]⟩,⟨29327,[]⟩,⟨29333,[]⟩,⟨29339,[]⟩,⟨29347,[]⟩,⟨29363,[]⟩,⟨29383,[]⟩,⟨29387,[]⟩,⟨29389,[]⟩,⟨29399,[]⟩,⟨29401,[]⟩,⟨29411,[]⟩,⟨29423,[]⟩,⟨29429,[]⟩,⟨29437,[]⟩,⟨29443,[]⟩,⟨29453,[]⟩,⟨29473,[]⟩,⟨29483,[]⟩,⟨29501,[]⟩,⟨29527,[]⟩,⟨29531,[]⟩,⟨29537,[]⟩,⟨29567,[]⟩,⟨29569,[]⟩,⟨29573,[]⟩,⟨29581,[]⟩,⟨29587,[]⟩,⟨29599,[]⟩,⟨29611,[]⟩,⟨29629,[]⟩,⟨29633,[]⟩,⟨29641,[]⟩,⟨29663,[]⟩,⟨29669,[]⟩,⟨29671,[]⟩,⟨29683,[]⟩,⟨29717,[]⟩,⟨29723,[]⟩,⟨29741,[]⟩,⟨29753,[]⟩,⟨29759,[]⟩,⟨29761,[]⟩,⟨29789,[]⟩,⟨29803,[]⟩,⟨29819,[]⟩,⟨29833,[]⟩,⟨29837,[]⟩,⟨29851,[]⟩,⟨29863,[]⟩,⟨29867,[]⟩,⟨29873,[]⟩,⟨29879,[]⟩,⟨29881,[]⟩,⟨29917,[]⟩,⟨29921,[]⟩,⟨29927,[]⟩,⟨29947,[]⟩,⟨29959,[]⟩,⟨29983,[]⟩,⟨29989,[]⟩,⟨30011,[]⟩,⟨30013,[]⟩,⟨30029,[]⟩,⟨30047,[]⟩,⟨30059,[]⟩,⟨30071,[]⟩,⟨30089,[]⟩,⟨30091,[]⟩,⟨30097,[]⟩,⟨30103,[]⟩,⟨30109,[]⟩,⟨30113,[]⟩,⟨30119,[]⟩,⟨30133,[]⟩,⟨30137,[]⟩,⟨30139,[]⟩,⟨30161,[]⟩,⟨30169,[]⟩,⟨30181,[]⟩,⟨30187,[]⟩]) (q := 29153) (stop := 30187) (primeBool_sound (n := 29153) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk3264 {i n j : ℕ} (hi : 1 ≤ i) (hl : 30187 ≤ n) (hu : n < 31189) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨30197,[]⟩,⟨30203,[]⟩,⟨30211,[]⟩,⟨30223,[]⟩,⟨30241,[]⟩,⟨30253,[]⟩,⟨30259,[]⟩,⟨30269,[]⟩,⟨30271,[]⟩,⟨30293,[]⟩,⟨30307,[]⟩,⟨30313,[]⟩,⟨30319,[]⟩,⟨30323,[]⟩,⟨30341,[]⟩,⟨30347,[]⟩,⟨30367,[]⟩,⟨30389,[]⟩,⟨30391,[]⟩,⟨30403,[]⟩,⟨30427,[]⟩,⟨30431,[]⟩,⟨30449,[]⟩,⟨30467,[]⟩,⟨30469,[]⟩,⟨30491,[]⟩,⟨30493,[]⟩,⟨30497,[]⟩,⟨30509,[]⟩,⟨30517,[]⟩,⟨30529,[]⟩,⟨30539,[]⟩,⟨30553,[]⟩,⟨30557,[]⟩,⟨30559,[]⟩,⟨30577,[]⟩,⟨30593,[]⟩,⟨30631,[]⟩,⟨30637,[]⟩,⟨30643,[]⟩,⟨30649,[]⟩,⟨30661,[]⟩,⟨30671,[]⟩,⟨30677,[]⟩,⟨30689,[]⟩,⟨30697,[]⟩,⟨30703,[]⟩,⟨30707,[]⟩,⟨30713,[]⟩,⟨30727,[]⟩,⟨30757,[]⟩,⟨30763,[]⟩,⟨30773,[]⟩,⟨30781,[]⟩,⟨30803,[]⟩,⟨30809,[]⟩,⟨30817,[]⟩,⟨30829,[]⟩,⟨30839,[]⟩,⟨30841,[]⟩,⟨30851,[]⟩,⟨30853,[]⟩,⟨30859,[]⟩,⟨30869,[]⟩,⟨30871,[]⟩,⟨30881,[]⟩,⟨30893,[]⟩,⟨30911,[]⟩,⟨30931,[]⟩,⟨30937,[]⟩,⟨30941,[]⟩,⟨30949,[]⟩,⟨30971,[]⟩,⟨30977,[]⟩,⟨30983,[]⟩,⟨31013,[]⟩,⟨31019,[]⟩,⟨31033,[]⟩,⟨31039,[]⟩,⟨31051,[]⟩,⟨31063,[]⟩,⟨31069,[]⟩,⟨31079,[]⟩,⟨31081,[]⟩,⟨31091,[]⟩,⟨31121,[]⟩,⟨31123,[]⟩,⟨31139,[]⟩,⟨31147,[]⟩,⟨31151,[]⟩,⟨31153,[]⟩,⟨31159,[]⟩,⟨31177,[]⟩,⟨31181,[]⟩,⟨31183,[]⟩,⟨31189,[]⟩]) (q := 30187) (stop := 31189) (primeBool_sound (n := 30187) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk3360 {i n j : ℕ} (hi : 1 ≤ i) (hl : 31189 ≤ n) (hu : n < 32233) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨31193,[]⟩,⟨31219,[]⟩,⟨31223,[]⟩,⟨31231,[]⟩,⟨31237,[]⟩,⟨31247,[]⟩,⟨31249,[]⟩,⟨31253,[]⟩,⟨31259,[]⟩,⟨31267,[]⟩,⟨31271,[]⟩,⟨31277,[]⟩,⟨31307,[]⟩,⟨31319,[]⟩,⟨31321,[]⟩,⟨31327,[]⟩,⟨31333,[]⟩,⟨31337,[]⟩,⟨31357,[]⟩,⟨31379,[]⟩,⟨31387,[]⟩,⟨31391,[]⟩,⟨31393,[]⟩,⟨31397,[]⟩,⟨31469,[]⟩,⟨31477,[]⟩,⟨31481,[]⟩,⟨31489,[]⟩,⟨31511,[]⟩,⟨31513,[]⟩,⟨31517,[]⟩,⟨31531,[]⟩,⟨31541,[]⟩,⟨31543,[]⟩,⟨31547,[]⟩,⟨31567,[]⟩,⟨31573,[]⟩,⟨31583,[]⟩,⟨31601,[]⟩,⟨31607,[]⟩,⟨31627,[]⟩,⟨31643,[]⟩,⟨31649,[]⟩,⟨31657,[]⟩,⟨31663,[]⟩,⟨31667,[]⟩,⟨31687,[]⟩,⟨31699,[]⟩,⟨31721,[]⟩,⟨31723,[]⟩,⟨31727,[]⟩,⟨31729,[]⟩,⟨31741,[]⟩,⟨31751,[]⟩,⟨31769,[]⟩,⟨31771,[]⟩,⟨31793,[]⟩,⟨31799,[]⟩,⟨31817,[]⟩,⟨31847,[]⟩,⟨31849,[]⟩,⟨31859,[]⟩,⟨31873,[]⟩,⟨31883,[]⟩,⟨31891,[]⟩,⟨31907,[]⟩,⟨31957,[]⟩,⟨31963,[]⟩,⟨31973,[]⟩,⟨31981,[]⟩,⟨31991,[]⟩,⟨32003,[]⟩,⟨32009,[]⟩,⟨32027,[]⟩,⟨32029,[]⟩,⟨32051,[]⟩,⟨32057,[]⟩,⟨32059,[]⟩,⟨32063,[]⟩,⟨32069,[]⟩,⟨32077,[]⟩,⟨32083,[]⟩,⟨32089,[]⟩,⟨32099,[]⟩,⟨32117,[]⟩,⟨32119,[]⟩,⟨32141,[]⟩,⟨32143,[]⟩,⟨32159,[]⟩,⟨32173,[]⟩,⟨32183,[]⟩,⟨32189,[]⟩,⟨32191,[]⟩,⟨32203,[]⟩,⟨32213,[]⟩,⟨32233,[]⟩]) (q := 31189) (stop := 32233) (primeBool_sound (n := 31189) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk3456 {i n j : ℕ} (hi : 1 ≤ i) (hl : 32233 ≤ n) (hu : n < 33151) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨32237,[]⟩,⟨32251,[]⟩,⟨32257,[]⟩,⟨32261,[]⟩,⟨32297,[]⟩,⟨32299,[]⟩,⟨32303,[]⟩,⟨32309,[]⟩,⟨32321,[]⟩,⟨32323,[]⟩,⟨32327,[]⟩,⟨32341,[]⟩,⟨32353,[]⟩,⟨32359,[]⟩,⟨32363,[]⟩,⟨32369,[]⟩,⟨32371,[]⟩,⟨32377,[]⟩,⟨32381,[]⟩,⟨32401,[]⟩,⟨32411,[]⟩,⟨32413,[]⟩,⟨32423,[]⟩,⟨32429,[]⟩,⟨32441,[]⟩,⟨32443,[]⟩,⟨32467,[]⟩,⟨32479,[]⟩,⟨32491,[]⟩,⟨32497,[]⟩,⟨32503,[]⟩,⟨32507,[]⟩,⟨32531,[]⟩,⟨32533,[]⟩,⟨32537,[]⟩,⟨32561,[]⟩,⟨32563,[]⟩,⟨32569,[]⟩,⟨32573,[]⟩,⟨32579,[]⟩,⟨32587,[]⟩,⟨32603,[]⟩,⟨32609,[]⟩,⟨32611,[]⟩,⟨32621,[]⟩,⟨32633,[]⟩,⟨32647,[]⟩,⟨32653,[]⟩,⟨32687,[]⟩,⟨32693,[]⟩,⟨32707,[]⟩,⟨32713,[]⟩,⟨32717,[]⟩,⟨32719,[]⟩,⟨32749,[]⟩,⟨32771,[]⟩,⟨32779,[]⟩,⟨32783,[]⟩,⟨32789,[]⟩,⟨32797,[]⟩,⟨32801,[]⟩,⟨32803,[]⟩,⟨32831,[]⟩,⟨32833,[]⟩,⟨32839,[]⟩,⟨32843,[]⟩,⟨32869,[]⟩,⟨32887,[]⟩,⟨32909,[]⟩,⟨32911,[]⟩,⟨32917,[]⟩,⟨32933,[]⟩,⟨32939,[]⟩,⟨32941,[]⟩,⟨32957,[]⟩,⟨32969,[]⟩,⟨32971,[]⟩,⟨32983,[]⟩,⟨32987,[]⟩,⟨32993,[]⟩,⟨32999,[]⟩,⟨33013,[]⟩,⟨33023,[]⟩,⟨33029,[]⟩,⟨33037,[]⟩,⟨33049,[]⟩,⟨33053,[]⟩,⟨33071,[]⟩,⟨33073,[]⟩,⟨33083,[]⟩,⟨33091,[]⟩,⟨33107,[]⟩,⟨33113,[]⟩,⟨33119,[]⟩,⟨33149,[]⟩,⟨33151,[]⟩]) (q := 32233) (stop := 33151) (primeBool_sound (n := 32233) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk3552 {i n j : ℕ} (hi : 1 ≤ i) (hl : 33151 ≤ n) (hu : n < 34147) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨33161,[]⟩,⟨33179,[]⟩,⟨33181,[]⟩,⟨33191,[]⟩,⟨33199,[]⟩,⟨33203,[]⟩,⟨33211,[]⟩,⟨33223,[]⟩,⟨33247,[]⟩,⟨33287,[]⟩,⟨33289,[]⟩,⟨33301,[]⟩,⟨33311,[]⟩,⟨33317,[]⟩,⟨33329,[]⟩,⟨33331,[]⟩,⟨33343,[]⟩,⟨33347,[]⟩,⟨33349,[]⟩,⟨33353,[]⟩,⟨33359,[]⟩,⟨33377,[]⟩,⟨33391,[]⟩,⟨33403,[]⟩,⟨33409,[]⟩,⟨33413,[]⟩,⟨33427,[]⟩,⟨33457,[]⟩,⟨33461,[]⟩,⟨33469,[]⟩,⟨33479,[]⟩,⟨33487,[]⟩,⟨33493,[]⟩,⟨33503,[]⟩,⟨33521,[]⟩,⟨33529,[]⟩,⟨33533,[]⟩,⟨33547,[]⟩,⟨33563,[]⟩,⟨33569,[]⟩,⟨33577,[]⟩,⟨33581,[]⟩,⟨33587,[]⟩,⟨33589,[]⟩,⟨33599,[]⟩,⟨33601,[]⟩,⟨33613,[]⟩,⟨33617,[]⟩,⟨33619,[]⟩,⟨33623,[]⟩,⟨33629,[]⟩,⟨33637,[]⟩,⟨33641,[]⟩,⟨33647,[]⟩,⟨33679,[]⟩,⟨33703,[]⟩,⟨33713,[]⟩,⟨33721,[]⟩,⟨33739,[]⟩,⟨33749,[]⟩,⟨33751,[]⟩,⟨33757,[]⟩,⟨33767,[]⟩,⟨33769,[]⟩,⟨33773,[]⟩,⟨33791,[]⟩,⟨33797,[]⟩,⟨33809,[]⟩,⟨33811,[]⟩,⟨33827,[]⟩,⟨33829,[]⟩,⟨33851,[]⟩,⟨33857,[]⟩,⟨33863,[]⟩,⟨33871,[]⟩,⟨33889,[]⟩,⟨33893,[]⟩,⟨33911,[]⟩,⟨33923,[]⟩,⟨33931,[]⟩,⟨33937,[]⟩,⟨33941,[]⟩,⟨33961,[]⟩,⟨33967,[]⟩,⟨33997,[]⟩,⟨34019,[]⟩,⟨34031,[]⟩,⟨34033,[]⟩,⟨34039,[]⟩,⟨34057,[]⟩,⟨34061,[]⟩,⟨34123,[]⟩,⟨34127,[]⟩,⟨34129,[]⟩,⟨34141,[]⟩,⟨34147,[]⟩]) (q := 33151) (stop := 34147) (primeBool_sound (n := 33151) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk3648 {i n j : ℕ} (hi : 1 ≤ i) (hl : 34147 ≤ n) (hu : n < 35117) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨34157,[]⟩,⟨34159,[]⟩,⟨34171,[]⟩,⟨34183,[]⟩,⟨34211,[]⟩,⟨34213,[]⟩,⟨34217,[]⟩,⟨34231,[]⟩,⟨34253,[]⟩,⟨34259,[]⟩,⟨34261,[]⟩,⟨34267,[]⟩,⟨34273,[]⟩,⟨34283,[]⟩,⟨34297,[]⟩,⟨34301,[]⟩,⟨34303,[]⟩,⟨34313,[]⟩,⟨34319,[]⟩,⟨34327,[]⟩,⟨34337,[]⟩,⟨34351,[]⟩,⟨34361,[]⟩,⟨34367,[]⟩,⟨34369,[]⟩,⟨34381,[]⟩,⟨34403,[]⟩,⟨34421,[]⟩,⟨34429,[]⟩,⟨34439,[]⟩,⟨34457,[]⟩,⟨34469,[]⟩,⟨34471,[]⟩,⟨34483,[]⟩,⟨34487,[]⟩,⟨34499,[]⟩,⟨34501,[]⟩,⟨34511,[]⟩,⟨34513,[]⟩,⟨34519,[]⟩,⟨34537,[]⟩,⟨34543,[]⟩,⟨34549,[]⟩,⟨34583,[]⟩,⟨34589,[]⟩,⟨34591,[]⟩,⟨34603,[]⟩,⟨34607,[]⟩,⟨34613,[]⟩,⟨34631,[]⟩,⟨34649,[]⟩,⟨34651,[]⟩,⟨34667,[]⟩,⟨34673,[]⟩,⟨34679,[]⟩,⟨34687,[]⟩,⟨34693,[]⟩,⟨34703,[]⟩,⟨34721,[]⟩,⟨34729,[]⟩,⟨34739,[]⟩,⟨34747,[]⟩,⟨34757,[]⟩,⟨34759,[]⟩,⟨34763,[]⟩,⟨34781,[]⟩,⟨34807,[]⟩,⟨34819,[]⟩,⟨34841,[]⟩,⟨34843,[]⟩,⟨34847,[]⟩,⟨34849,[]⟩,⟨34871,[]⟩,⟨34877,[]⟩,⟨34883,[]⟩,⟨34897,[]⟩,⟨34913,[]⟩,⟨34919,[]⟩,⟨34939,[]⟩,⟨34949,[]⟩,⟨34961,[]⟩,⟨34963,[]⟩,⟨34981,[]⟩,⟨35023,[]⟩,⟨35027,[]⟩,⟨35051,[]⟩,⟨35053,[]⟩,⟨35059,[]⟩,⟨35069,[]⟩,⟨35081,[]⟩,⟨35083,[]⟩,⟨35089,[]⟩,⟨35099,[]⟩,⟨35107,[]⟩,⟨35111,[]⟩,⟨35117,[]⟩]) (q := 34147) (stop := 35117) (primeBool_sound (n := 34147) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk3744 {i n j : ℕ} (hi : 1 ≤ i) (hl : 35117 ≤ n) (hu : n < 36187) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨35129,[]⟩,⟨35141,[]⟩,⟨35149,[]⟩,⟨35153,[]⟩,⟨35159,[]⟩,⟨35171,[]⟩,⟨35201,[]⟩,⟨35221,[]⟩,⟨35227,[]⟩,⟨35251,[]⟩,⟨35257,[]⟩,⟨35267,[]⟩,⟨35279,[]⟩,⟨35281,[]⟩,⟨35291,[]⟩,⟨35311,[]⟩,⟨35317,[]⟩,⟨35323,[]⟩,⟨35327,[]⟩,⟨35339,[]⟩,⟨35353,[]⟩,⟨35363,[]⟩,⟨35381,[]⟩,⟨35393,[]⟩,⟨35401,[]⟩,⟨35407,[]⟩,⟨35419,[]⟩,⟨35423,[]⟩,⟨35437,[]⟩,⟨35447,[]⟩,⟨35449,[]⟩,⟨35461,[]⟩,⟨35491,[]⟩,⟨35507,[]⟩,⟨35509,[]⟩,⟨35521,[]⟩,⟨35527,[]⟩,⟨35531,[]⟩,⟨35533,[]⟩,⟨35537,[]⟩,⟨35543,[]⟩,⟨35569,[]⟩,⟨35573,[]⟩,⟨35591,[]⟩,⟨35593,[]⟩,⟨35597,[]⟩,⟨35603,[]⟩,⟨35617,[]⟩,⟨35671,[]⟩,⟨35677,[]⟩,⟨35729,[]⟩,⟨35731,[]⟩,⟨35747,[]⟩,⟨35753,[]⟩,⟨35759,[]⟩,⟨35771,[]⟩,⟨35797,[]⟩,⟨35801,[]⟩,⟨35803,[]⟩,⟨35809,[]⟩,⟨35831,[]⟩,⟨35837,[]⟩,⟨35839,[]⟩,⟨35851,[]⟩,⟨35863,[]⟩,⟨35869,[]⟩,⟨35879,[]⟩,⟨35897,[]⟩,⟨35899,[]⟩,⟨35911,[]⟩,⟨35923,[]⟩,⟨35933,[]⟩,⟨35951,[]⟩,⟨35963,[]⟩,⟨35969,[]⟩,⟨35977,[]⟩,⟨35983,[]⟩,⟨35993,[]⟩,⟨35999,[]⟩,⟨36007,[]⟩,⟨36011,[]⟩,⟨36013,[]⟩,⟨36017,[]⟩,⟨36037,[]⟩,⟨36061,[]⟩,⟨36067,[]⟩,⟨36073,[]⟩,⟨36083,[]⟩,⟨36097,[]⟩,⟨36107,[]⟩,⟨36109,[]⟩,⟨36131,[]⟩,⟨36137,[]⟩,⟨36151,[]⟩,⟨36161,[]⟩,⟨36187,[]⟩]) (q := 35117) (stop := 36187) (primeBool_sound (n := 35117) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk3840 {i n j : ℕ} (hi : 1 ≤ i) (hl : 36187 ≤ n) (hu : n < 37159) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨36191,[]⟩,⟨36209,[]⟩,⟨36217,[]⟩,⟨36229,[]⟩,⟨36241,[]⟩,⟨36251,[]⟩,⟨36263,[]⟩,⟨36269,[]⟩,⟨36277,[]⟩,⟨36293,[]⟩,⟨36299,[]⟩,⟨36307,[]⟩,⟨36313,[]⟩,⟨36319,[]⟩,⟨36341,[]⟩,⟨36343,[]⟩,⟨36353,[]⟩,⟨36373,[]⟩,⟨36383,[]⟩,⟨36389,[]⟩,⟨36433,[]⟩,⟨36451,[]⟩,⟨36457,[]⟩,⟨36467,[]⟩,⟨36469,[]⟩,⟨36473,[]⟩,⟨36479,[]⟩,⟨36493,[]⟩,⟨36497,[]⟩,⟨36523,[]⟩,⟨36527,[]⟩,⟨36529,[]⟩,⟨36541,[]⟩,⟨36551,[]⟩,⟨36559,[]⟩,⟨36563,[]⟩,⟨36571,[]⟩,⟨36583,[]⟩,⟨36587,[]⟩,⟨36599,[]⟩,⟨36607,[]⟩,⟨36629,[]⟩,⟨36637,[]⟩,⟨36643,[]⟩,⟨36653,[]⟩,⟨36671,[]⟩,⟨36677,[]⟩,⟨36683,[]⟩,⟨36691,[]⟩,⟨36697,[]⟩,⟨36709,[]⟩,⟨36713,[]⟩,⟨36721,[]⟩,⟨36739,[]⟩,⟨36749,[]⟩,⟨36761,[]⟩,⟨36767,[]⟩,⟨36779,[]⟩,⟨36781,[]⟩,⟨36787,[]⟩,⟨36791,[]⟩,⟨36793,[]⟩,⟨36809,[]⟩,⟨36821,[]⟩,⟨36833,[]⟩,⟨36847,[]⟩,⟨36857,[]⟩,⟨36871,[]⟩,⟨36877,[]⟩,⟨36887,[]⟩,⟨36899,[]⟩,⟨36901,[]⟩,⟨36913,[]⟩,⟨36919,[]⟩,⟨36923,[]⟩,⟨36929,[]⟩,⟨36931,[]⟩,⟨36943,[]⟩,⟨36947,[]⟩,⟨36973,[]⟩,⟨36979,[]⟩,⟨36997,[]⟩,⟨37003,[]⟩,⟨37013,[]⟩,⟨37019,[]⟩,⟨37021,[]⟩,⟨37039,[]⟩,⟨37049,[]⟩,⟨37057,[]⟩,⟨37061,[]⟩,⟨37087,[]⟩,⟨37097,[]⟩,⟨37117,[]⟩,⟨37123,[]⟩,⟨37139,[]⟩,⟨37159,[]⟩]) (q := 36187) (stop := 37159) (primeBool_sound (n := 36187) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk3936 {i n j : ℕ} (hi : 1 ≤ i) (hl : 37159 ≤ n) (hu : n < 38201) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨37171,[]⟩,⟨37181,[]⟩,⟨37189,[]⟩,⟨37199,[]⟩,⟨37201,[]⟩,⟨37217,[]⟩,⟨37223,[]⟩,⟨37243,[]⟩,⟨37253,[]⟩,⟨37273,[]⟩,⟨37277,[]⟩,⟨37307,[]⟩,⟨37309,[]⟩,⟨37313,[]⟩,⟨37321,[]⟩,⟨37337,[]⟩,⟨37339,[]⟩,⟨37357,[]⟩,⟨37361,[]⟩,⟨37363,[]⟩,⟨37369,[]⟩,⟨37379,[]⟩,⟨37397,[]⟩,⟨37409,[]⟩,⟨37423,[]⟩,⟨37441,[]⟩,⟨37447,[]⟩,⟨37463,[]⟩,⟨37483,[]⟩,⟨37489,[]⟩,⟨37493,[]⟩,⟨37501,[]⟩,⟨37507,[]⟩,⟨37511,[]⟩,⟨37517,[]⟩,⟨37529,[]⟩,⟨37537,[]⟩,⟨37547,[]⟩,⟨37549,[]⟩,⟨37561,[]⟩,⟨37567,[]⟩,⟨37571,[]⟩,⟨37573,[]⟩,⟨37579,[]⟩,⟨37589,[]⟩,⟨37591,[]⟩,⟨37607,[]⟩,⟨37619,[]⟩,⟨37633,[]⟩,⟨37643,[]⟩,⟨37649,[]⟩,⟨37657,[]⟩,⟨37663,[]⟩,⟨37691,[]⟩,⟨37693,[]⟩,⟨37699,[]⟩,⟨37717,[]⟩,⟨37747,[]⟩,⟨37781,[]⟩,⟨37783,[]⟩,⟨37799,[]⟩,⟨37811,[]⟩,⟨37813,[]⟩,⟨37831,[]⟩,⟨37847,[]⟩,⟨37853,[]⟩,⟨37861,[]⟩,⟨37871,[]⟩,⟨37879,[]⟩,⟨37889,[]⟩,⟨37897,[]⟩,⟨37907,[]⟩,⟨37951,[]⟩,⟨37957,[]⟩,⟨37963,[]⟩,⟨37967,[]⟩,⟨37987,[]⟩,⟨37991,[]⟩,⟨37993,[]⟩,⟨37997,[]⟩,⟨38011,[]⟩,⟨38039,[]⟩,⟨38047,[]⟩,⟨38053,[]⟩,⟨38069,[]⟩,⟨38083,[]⟩,⟨38113,[]⟩,⟨38119,[]⟩,⟨38149,[]⟩,⟨38153,[]⟩,⟨38167,[]⟩,⟨38177,[]⟩,⟨38183,[]⟩,⟨38189,[]⟩,⟨38197,[]⟩,⟨38201,[]⟩]) (q := 37159) (stop := 38201) (primeBool_sound (n := 37159) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk4032 {i n j : ℕ} (hi : 1 ≤ i) (hl : 38201 ≤ n) (hu : n < 39217) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨38219,[]⟩,⟨38231,[]⟩,⟨38237,[]⟩,⟨38239,[]⟩,⟨38261,[]⟩,⟨38273,[]⟩,⟨38281,[]⟩,⟨38287,[]⟩,⟨38299,[]⟩,⟨38303,[]⟩,⟨38317,[]⟩,⟨38321,[]⟩,⟨38327,[]⟩,⟨38329,[]⟩,⟨38333,[]⟩,⟨38351,[]⟩,⟨38371,[]⟩,⟨38377,[]⟩,⟨38393,[]⟩,⟨38431,[]⟩,⟨38447,[]⟩,⟨38449,[]⟩,⟨38453,[]⟩,⟨38459,[]⟩,⟨38461,[]⟩,⟨38501,[]⟩,⟨38543,[]⟩,⟨38557,[]⟩,⟨38561,[]⟩,⟨38567,[]⟩,⟨38569,[]⟩,⟨38593,[]⟩,⟨38603,[]⟩,⟨38609,[]⟩,⟨38611,[]⟩,⟨38629,[]⟩,⟨38639,[]⟩,⟨38651,[]⟩,⟨38653,[]⟩,⟨38669,[]⟩,⟨38671,[]⟩,⟨38677,[]⟩,⟨38693,[]⟩,⟨38699,[]⟩,⟨38707,[]⟩,⟨38711,[]⟩,⟨38713,[]⟩,⟨38723,[]⟩,⟨38729,[]⟩,⟨38737,[]⟩,⟨38747,[]⟩,⟨38749,[]⟩,⟨38767,[]⟩,⟨38783,[]⟩,⟨38791,[]⟩,⟨38803,[]⟩,⟨38821,[]⟩,⟨38833,[]⟩,⟨38839,[]⟩,⟨38851,[]⟩,⟨38861,[]⟩,⟨38867,[]⟩,⟨38873,[]⟩,⟨38891,[]⟩,⟨38903,[]⟩,⟨38917,[]⟩,⟨38921,[]⟩,⟨38923,[]⟩,⟨38933,[]⟩,⟨38953,[]⟩,⟨38959,[]⟩,⟨38971,[]⟩,⟨38977,[]⟩,⟨38993,[]⟩,⟨39019,[]⟩,⟨39023,[]⟩,⟨39041,[]⟩,⟨39043,[]⟩,⟨39047,[]⟩,⟨39079,[]⟩,⟨39089,[]⟩,⟨39097,[]⟩,⟨39103,[]⟩,⟨39107,[]⟩,⟨39113,[]⟩,⟨39119,[]⟩,⟨39133,[]⟩,⟨39139,[]⟩,⟨39157,[]⟩,⟨39161,[]⟩,⟨39163,[]⟩,⟨39181,[]⟩,⟨39191,[]⟩,⟨39199,[]⟩,⟨39209,[]⟩,⟨39217,[]⟩]) (q := 38201) (stop := 39217) (primeBool_sound (n := 38201) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk4128 {i n j : ℕ} (hi : 1 ≤ i) (hl : 39217 ≤ n) (hu : n < 40231) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨39227,[]⟩,⟨39229,[]⟩,⟨39233,[]⟩,⟨39239,[]⟩,⟨39241,[]⟩,⟨39251,[]⟩,⟨39293,[]⟩,⟨39301,[]⟩,⟨39313,[]⟩,⟨39317,[]⟩,⟨39323,[]⟩,⟨39341,[]⟩,⟨39343,[]⟩,⟨39359,[]⟩,⟨39367,[]⟩,⟨39371,[]⟩,⟨39373,[]⟩,⟨39383,[]⟩,⟨39397,[]⟩,⟨39409,[]⟩,⟨39419,[]⟩,⟨39439,[]⟩,⟨39443,[]⟩,⟨39451,[]⟩,⟨39461,[]⟩,⟨39499,[]⟩,⟨39503,[]⟩,⟨39509,[]⟩,⟨39511,[]⟩,⟨39521,[]⟩,⟨39541,[]⟩,⟨39551,[]⟩,⟨39563,[]⟩,⟨39569,[]⟩,⟨39581,[]⟩,⟨39607,[]⟩,⟨39619,[]⟩,⟨39623,[]⟩,⟨39631,[]⟩,⟨39659,[]⟩,⟨39667,[]⟩,⟨39671,[]⟩,⟨39679,[]⟩,⟨39703,[]⟩,⟨39709,[]⟩,⟨39719,[]⟩,⟨39727,[]⟩,⟨39733,[]⟩,⟨39749,[]⟩,⟨39761,[]⟩,⟨39769,[]⟩,⟨39779,[]⟩,⟨39791,[]⟩,⟨39799,[]⟩,⟨39821,[]⟩,⟨39827,[]⟩,⟨39829,[]⟩,⟨39839,[]⟩,⟨39841,[]⟩,⟨39847,[]⟩,⟨39857,[]⟩,⟨39863,[]⟩,⟨39869,[]⟩,⟨39877,[]⟩,⟨39883,[]⟩,⟨39887,[]⟩,⟨39901,[]⟩,⟨39929,[]⟩,⟨39937,[]⟩,⟨39953,[]⟩,⟨39971,[]⟩,⟨39979,[]⟩,⟨39983,[]⟩,⟨39989,[]⟩,⟨40009,[]⟩,⟨40013,[]⟩,⟨40031,[]⟩,⟨40037,[]⟩,⟨40039,[]⟩,⟨40063,[]⟩,⟨40087,[]⟩,⟨40093,[]⟩,⟨40099,[]⟩,⟨40111,[]⟩,⟨40123,[]⟩,⟨40127,[]⟩,⟨40129,[]⟩,⟨40151,[]⟩,⟨40153,[]⟩,⟨40163,[]⟩,⟨40169,[]⟩,⟨40177,[]⟩,⟨40189,[]⟩,⟨40193,[]⟩,⟨40213,[]⟩,⟨40231,[]⟩]) (q := 39217) (stop := 40231) (primeBool_sound (n := 39217) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk4224 {i n j : ℕ} (hi : 1 ≤ i) (hl : 40231 ≤ n) (hu : n < 41263) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨40237,[]⟩,⟨40241,[]⟩,⟨40253,[]⟩,⟨40277,[]⟩,⟨40283,[]⟩,⟨40289,[]⟩,⟨40343,[]⟩,⟨40351,[]⟩,⟨40357,[]⟩,⟨40361,[]⟩,⟨40387,[]⟩,⟨40423,[]⟩,⟨40427,[]⟩,⟨40429,[]⟩,⟨40433,[]⟩,⟨40459,[]⟩,⟨40471,[]⟩,⟨40483,[]⟩,⟨40487,[]⟩,⟨40493,[]⟩,⟨40499,[]⟩,⟨40507,[]⟩,⟨40519,[]⟩,⟨40529,[]⟩,⟨40531,[]⟩,⟨40543,[]⟩,⟨40559,[]⟩,⟨40577,[]⟩,⟨40583,[]⟩,⟨40591,[]⟩,⟨40597,[]⟩,⟨40609,[]⟩,⟨40627,[]⟩,⟨40637,[]⟩,⟨40639,[]⟩,⟨40693,[]⟩,⟨40697,[]⟩,⟨40699,[]⟩,⟨40709,[]⟩,⟨40739,[]⟩,⟨40751,[]⟩,⟨40759,[]⟩,⟨40763,[]⟩,⟨40771,[]⟩,⟨40787,[]⟩,⟨40801,[]⟩,⟨40813,[]⟩,⟨40819,[]⟩,⟨40823,[]⟩,⟨40829,[]⟩,⟨40841,[]⟩,⟨40847,[]⟩,⟨40849,[]⟩,⟨40853,[]⟩,⟨40867,[]⟩,⟨40879,[]⟩,⟨40883,[]⟩,⟨40897,[]⟩,⟨40903,[]⟩,⟨40927,[]⟩,⟨40933,[]⟩,⟨40939,[]⟩,⟨40949,[]⟩,⟨40961,[]⟩,⟨40973,[]⟩,⟨40993,[]⟩,⟨41011,[]⟩,⟨41017,[]⟩,⟨41023,[]⟩,⟨41039,[]⟩,⟨41047,[]⟩,⟨41051,[]⟩,⟨41057,[]⟩,⟨41077,[]⟩,⟨41081,[]⟩,⟨41113,[]⟩,⟨41117,[]⟩,⟨41131,[]⟩,⟨41141,[]⟩,⟨41143,[]⟩,⟨41149,[]⟩,⟨41161,[]⟩,⟨41177,[]⟩,⟨41179,[]⟩,⟨41183,[]⟩,⟨41189,[]⟩,⟨41201,[]⟩,⟨41203,[]⟩,⟨41213,[]⟩,⟨41221,[]⟩,⟨41227,[]⟩,⟨41231,[]⟩,⟨41233,[]⟩,⟨41243,[]⟩,⟨41257,[]⟩,⟨41263,[]⟩]) (q := 40231) (stop := 41263) (primeBool_sound (n := 40231) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bandChunk4320 {i n j : ℕ} (hi : 1 ≤ i) (hl : 41263 ≤ n) (hu : n < 41843) (hn : n ≤ nCap i)
    (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  refine bandSound prefixSound (ss := [⟨41269,[]⟩,⟨41281,[]⟩,⟨41299,[]⟩,⟨41333,[]⟩,⟨41341,[]⟩,⟨41351,[]⟩,⟨41357,[]⟩,⟨41381,[]⟩,⟨41387,[]⟩,⟨41389,[]⟩,⟨41399,[]⟩,⟨41411,[]⟩,⟨41413,[]⟩,⟨41443,[]⟩,⟨41453,[]⟩,⟨41467,[]⟩,⟨41479,[]⟩,⟨41491,[]⟩,⟨41507,[]⟩,⟨41513,[]⟩,⟨41519,[]⟩,⟨41521,[]⟩,⟨41539,[]⟩,⟨41543,[]⟩,⟨41549,[]⟩,⟨41579,[]⟩,⟨41593,[]⟩,⟨41597,[]⟩,⟨41603,[]⟩,⟨41609,[]⟩,⟨41611,[]⟩,⟨41617,[]⟩,⟨41621,[]⟩,⟨41627,[]⟩,⟨41641,[]⟩,⟨41647,[]⟩,⟨41651,[]⟩,⟨41659,[]⟩,⟨41669,[]⟩,⟨41681,[]⟩,⟨41687,[]⟩,⟨41719,[]⟩,⟨41729,[]⟩,⟨41737,[]⟩,⟨41759,[]⟩,⟨41761,[]⟩,⟨41771,[]⟩,⟨41777,[]⟩,⟨41801,[]⟩,⟨41809,[]⟩,⟨41813,[]⟩,⟨41843,[]⟩]) (q := 41263) (stop := 41843) (primeBool_sound (n := 41263) (by decide +kernel)) (by decide +kernel) hi hl hu hn hij hjn hj

private theorem gapAll (x : ℕ) (hl : 2 ≤ x) (hh : x < 396738) : ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+112 := by
  by_cases hx : x < 3
  · exact ⟨3, by decide, hx, by omega⟩
  by_cases h0 : x < 10181
  · exact gapChunk0 x (by omega) h0
  by_cases h96 : x < 20341
  · exact gapChunk96 x (by omega) h96
  by_cases h192 : x < 30509
  · exact gapChunk192 x (by omega) h192
  by_cases h288 : x < 40499
  · exact gapChunk288 x (by omega) h288
  by_cases h384 : x < 50599
  · exact gapChunk384 x (by omega) h384
  by_cases h480 : x < 60539
  · exact gapChunk480 x (by omega) h480
  by_cases h576 : x < 70459
  · exact gapChunk576 x (by omega) h576
  by_cases h672 : x < 80429
  · exact gapChunk672 x (by omega) h672
  by_cases h768 : x < 90313
  · exact gapChunk768 x (by omega) h768
  by_cases h864 : x < 100313
  · exact gapChunk864 x (by omega) h864
  by_cases h960 : x < 110161
  · exact gapChunk960 x (by omega) h960
  by_cases h1056 : x < 120157
  · exact gapChunk1056 x (by omega) h1056
  by_cases h1152 : x < 130069
  · exact gapChunk1152 x (by omega) h1152
  by_cases h1248 : x < 140053
  · exact gapChunk1248 x (by omega) h1248
  by_cases h1344 : x < 149939
  · exact gapChunk1344 x (by omega) h1344
  by_cases h1440 : x < 159839
  · exact gapChunk1440 x (by omega) h1440
  by_cases h1536 : x < 169751
  · exact gapChunk1536 x (by omega) h1536
  by_cases h1632 : x < 179633
  · exact gapChunk1632 x (by omega) h1632
  by_cases h1728 : x < 189377
  · exact gapChunk1728 x (by omega) h1728
  by_cases h1824 : x < 199261
  · exact gapChunk1824 x (by omega) h1824
  by_cases h1920 : x < 209147
  · exact gapChunk1920 x (by omega) h1920
  by_cases h2016 : x < 219083
  · exact gapChunk2016 x (by omega) h2016
  by_cases h2112 : x < 228841
  · exact gapChunk2112 x (by omega) h2112
  by_cases h2208 : x < 238859
  · exact gapChunk2208 x (by omega) h2208
  by_cases h2304 : x < 248813
  · exact gapChunk2304 x (by omega) h2304
  by_cases h2400 : x < 258763
  · exact gapChunk2400 x (by omega) h2400
  by_cases h2496 : x < 268343
  · exact gapChunk2496 x (by omega) h2496
  by_cases h2592 : x < 278111
  · exact gapChunk2592 x (by omega) h2592
  by_cases h2688 : x < 287933
  · exact gapChunk2688 x (by omega) h2688
  by_cases h2784 : x < 297727
  · exact gapChunk2784 x (by omega) h2784
  by_cases h2880 : x < 307609
  · exact gapChunk2880 x (by omega) h2880
  by_cases h2976 : x < 317437
  · exact gapChunk2976 x (by omega) h2976
  by_cases h3072 : x < 327289
  · exact gapChunk3072 x (by omega) h3072
  by_cases h3168 : x < 337223
  · exact gapChunk3168 x (by omega) h3168
  by_cases h3264 : x < 347183
  · exact gapChunk3264 x (by omega) h3264
  by_cases h3360 : x < 357139
  · exact gapChunk3360 x (by omega) h3360
  by_cases h3456 : x < 367049
  · exact gapChunk3456 x (by omega) h3456
  by_cases h3552 : x < 376933
  · exact gapChunk3552 x (by omega) h3552
  by_cases h3648 : x < 386569
  · exact gapChunk3648 x (by omega) h3648
  by_cases h3744 : x < 396533
  · exact gapChunk3744 x (by omega) h3744
  exact gapChunk3840 x (by omega) (by omega)
private theorem bandAll {i n j : ℕ} (hi : 1 ≤ i) (hlo : 2 ≤ n) (hhu : n < 41843)
    (hn : n ≤ nCap i) (hij : i < j) (hjn : j ≤ n/2) (hj : j ≤ jCap i) : answer i n j := by
  by_cases h0 : n < 509
  · exact bandChunk0 hi (by omega) h0 hn hij hjn hj
  by_cases h96 : n < 1171
  · exact bandChunk96 hi (by omega) h96 hn hij hjn hj
  by_cases h192 : n < 1879
  · exact bandChunk192 hi (by omega) h192 hn hij hjn hj
  by_cases h288 : n < 2659
  · exact bandChunk288 hi (by omega) h288 hn hij hjn hj
  by_cases h384 : n < 3433
  · exact bandChunk384 hi (by omega) h384 hn hij hjn hj
  by_cases h480 : n < 4217
  · exact bandChunk480 hi (by omega) h480 hn hij hjn hj
  by_cases h576 : n < 5021
  · exact bandChunk576 hi (by omega) h576 hn hij hjn hj
  by_cases h672 : n < 5851
  · exact bandChunk672 hi (by omega) h672 hn hij hjn hj
  by_cases h768 : n < 6703
  · exact bandChunk768 hi (by omega) h768 hn hij hjn hj
  by_cases h864 : n < 7573
  · exact bandChunk864 hi (by omega) h864 hn hij hjn hj
  by_cases h960 : n < 8447
  · exact bandChunk960 hi (by omega) h960 hn hij hjn hj
  by_cases h1056 : n < 9319
  · exact bandChunk1056 hi (by omega) h1056 hn hij hjn hj
  by_cases h1152 : n < 10169
  · exact bandChunk1152 hi (by omega) h1152 hn hij hjn hj
  by_cases h1248 : n < 11093
  · exact bandChunk1248 hi (by omega) h1248 hn hij hjn hj
  by_cases h1344 : n < 12037
  · exact bandChunk1344 hi (by omega) h1344 hn hij hjn hj
  by_cases h1440 : n < 12911
  · exact bandChunk1440 hi (by omega) h1440 hn hij hjn hj
  by_cases h1536 : n < 13807
  · exact bandChunk1536 hi (by omega) h1536 hn hij hjn hj
  by_cases h1632 : n < 14759
  · exact bandChunk1632 hi (by omega) h1632 hn hij hjn hj
  by_cases h1728 : n < 15647
  · exact bandChunk1728 hi (by omega) h1728 hn hij hjn hj
  by_cases h1824 : n < 16607
  · exact bandChunk1824 hi (by omega) h1824 hn hij hjn hj
  by_cases h1920 : n < 17539
  · exact bandChunk1920 hi (by omega) h1920 hn hij hjn hj
  by_cases h2016 : n < 18443
  · exact bandChunk2016 hi (by omega) h2016 hn hij hjn hj
  by_cases h2112 : n < 19471
  · exact bandChunk2112 hi (by omega) h2112 hn hij hjn hj
  by_cases h2208 : n < 20399
  · exact bandChunk2208 hi (by omega) h2208 hn hij hjn hj
  by_cases h2304 : n < 21391
  · exact bandChunk2304 hi (by omega) h2304 hn hij hjn hj
  by_cases h2400 : n < 22283
  · exact bandChunk2400 hi (by omega) h2400 hn hij hjn hj
  by_cases h2496 : n < 23251
  · exact bandChunk2496 hi (by omega) h2496 hn hij hjn hj
  by_cases h2592 : n < 24151
  · exact bandChunk2592 hi (by omega) h2592 hn hij hjn hj
  by_cases h2688 : n < 25243
  · exact bandChunk2688 hi (by omega) h2688 hn hij hjn hj
  by_cases h2784 : n < 26209
  · exact bandChunk2784 hi (by omega) h2784 hn hij hjn hj
  by_cases h2880 : n < 27179
  · exact bandChunk2880 hi (by omega) h2880 hn hij hjn hj
  by_cases h2976 : n < 28183
  · exact bandChunk2976 hi (by omega) h2976 hn hij hjn hj
  by_cases h3072 : n < 29153
  · exact bandChunk3072 hi (by omega) h3072 hn hij hjn hj
  by_cases h3168 : n < 30187
  · exact bandChunk3168 hi (by omega) h3168 hn hij hjn hj
  by_cases h3264 : n < 31189
  · exact bandChunk3264 hi (by omega) h3264 hn hij hjn hj
  by_cases h3360 : n < 32233
  · exact bandChunk3360 hi (by omega) h3360 hn hij hjn hj
  by_cases h3456 : n < 33151
  · exact bandChunk3456 hi (by omega) h3456 hn hij hjn hj
  by_cases h3552 : n < 34147
  · exact bandChunk3552 hi (by omega) h3552 hn hij hjn hj
  by_cases h3648 : n < 35117
  · exact bandChunk3648 hi (by omega) h3648 hn hij hjn hj
  by_cases h3744 : n < 36187
  · exact bandChunk3744 hi (by omega) h3744 hn hij hjn hj
  by_cases h3840 : n < 37159
  · exact bandChunk3840 hi (by omega) h3840 hn hij hjn hj
  by_cases h3936 : n < 38201
  · exact bandChunk3936 hi (by omega) h3936 hn hij hjn hj
  by_cases h4032 : n < 39217
  · exact bandChunk4032 hi (by omega) h4032 hn hij hjn hj
  by_cases h4128 : n < 40231
  · exact bandChunk4128 hi (by omega) h4128 hn hij hjn hj
  by_cases h4224 : n < 41263
  · exact bandChunk4224 hi (by omega) h4224 hn hij hjn hj
  exact bandChunk4320 hi (by omega) hhu hn hij hjn hj
end BandCertificate

open OMA.R_Erdos699_erdos_699_R3_H2_R1

/-- A checked chain supplies each short prime interval. In the small-index band,
    counting bounds `n`; Lucas digits cover only the intervals left between
    successive prime witnesses. -/
theorem OMA.solution : OMA.R_Erdos699_erdos_699_R3_H2_R1.H3 := by
  constructor
  · exact BandCertificate.gapAll
  · intro n i j hi hi' hij hjn hj
    by_contra hb
    have hJ := BandCertificate.jCapSound hi hi' hj
    have ⟨hbnd, hstop⟩ := BandCertificate.nCapSound hi hi' (by omega) (counting hi hij hjn hb) hJ
    exact hb (BandCertificate.bandAll hi (by omega) hstop hbnd hij hjn hJ)
