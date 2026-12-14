import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H2_R1


/-!
# Centered red sites on 181 positions

The arithmetic-progression geometry and reflection proof adapt the checked
186-site three-gap certificate, following the adjacent-window proof by sprajs,
anmolspace's certificates and nijv's reflection proof.
-/
namespace OMA.Middle

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < N ∧
    ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

private lemma goal_reflect {N : Nat} {c : Nat → Bool}
    (h : Goal N (fun x => c (N - 1 - x))) : Goal N c := by
  obtain ⟨b, a, d, hd, hb, hm⟩ := h
  let L : Nat := if b then 2 else 13
  change a + L * d < N at hb
  refine ⟨b, N - 1 - (a + L * d), d, hd, by change N - 1 - (a + L * d) + L * d < N; omega, ?_⟩
  intro t ht
  change t.val ≤ L at ht
  have hL : L ≤ 13 := by cases b <;> decide
  have ht' : L - t.val < 14 := by omega
  have hmul := Nat.mul_le_mul_right d ht
  have hsub := hm ⟨L - t.val, ht'⟩ (by change L - t.val ≤ L; omega)
  have heq : N - 1 - (a + (L - t.val) * d) = N - 1 - (a + L * d) + t.val * d := by
    rw [Nat.sub_mul]; omega
  simpa only [heq] using hsub

private def geom (step cnt : Nat) : Nat :=
  ((1 <<< (step * cnt)) - 1) / ((1 <<< step) - 1)

private def sumAux (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k+1, acc => sumAux f k (acc ||| f k)

private def bases : Nat :=
  sumAux (fun i => geom (5 * (i + 1)) 14 <<< (1024 * i)) 14 0

private def base (di : Nat) := Nat.land (Nat.sub (Nat.shiftLeft 1 1024) 1)
  (Nat.shiftRight bases (Nat.mul 1024 di))

private def lowbit (x : Nat) := Nat.xor x (Nat.land x (Nat.sub x 1))

private def index (x : Nat) := Nat.land 255 (Nat.shiftRight 0x623b5f149b3858b15c748f116731988aa935a84d55687aae1040590a427157638c82910e3a816426782e0041955348874eada619223204a7a51bb24a9630523ca065175b776a8dab6b130d5a853d290056511c071e993f1a6d6e5d2c54211d6024278986007f83008e000c0b7ca13780697eb300618b9f23006f7509492b08150079033e9eb49234ac507d43456694847b444bb025aa0033a35e901688021f9c702f202a01000fa46c00a2724c180600af46974728369305732d12004f009a3976009d0000 (Nat.mul 8 (Nat.mod (lowbit x) 197)))

private structure Cfg where
  N : Nat
  h1 : 13 < N
  h2 : N ≤ 181
  slots : Nat
  high : Nat
  cv : Nat
  fm : Nat
  initA : Nat
  lcTab : Nat
  lcMod : Nat

private def mkCfg (N lcTab lcMod : Nat) (h1 : 13 < N := by decide) (h2 : N ≤ 181 := by decide) : Cfg :=
  let sl := sumAux (fun i => geom 5 (N - 13 * (i + 1)) <<< (5 * N * i + 65 * (i + 1))) 13 0
  let cv := sumAux (fun i => geom (5 * (i + 1)) 14 <<< (5 * N * i)) 14 0
  ⟨N, h1, h2, sl, sl <<< 4, cv, sl * 31, geom 5 N, lcTab, lcMod⟩

private def lineCode (cfg : Cfg) (x : Nat) :=
  Nat.land 16383 (Nat.shiftRight cfg.lcTab (Nat.mul 14 (Nat.mod (lowbit x) cfg.lcMod)))

private def layout (N code : Nat) : Nat :=
  let a := Nat.div (Nat.land code 1023) 5
  let i := Nat.shiftRight code 10
  if a + 13*(i+1) < N then Nat.shiftLeft (base i) (Nat.mul 5 a) else base 0

private def seek (m s : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, w => let v := Nat.land w m
              match Nat.beq v 0 with
              | true => seek m s k (Nat.add w s)
              | false => v

private def tag (p : Nat) : Nat :=
  (1 <<< (2760-5*p)) ||| ((1 <<< (4000+10*p)) |||
    (1 <<< ((if p%2=0 then 7000 else 9000)+5*(p/2))))

private def ban (m p : Nat) : Nat :=
  (m >>> (2760-10*p)) ||| ((m >>> (4000+5*p)) |||
    (m >>> ((if p%2=0 then 7000 else 9000)-5*((p+1)/2))))

private structure St where
  m : Nat
  a : Nat
  u : Nat

private def pt (x : Nat) := Nat.shiftLeft 1 (Nat.mul 5 x)
private def left (cfg : Cfg) (s : St) (p : Nat) : St :=
  let t := pt p
  ⟨Nat.lor s.m (tag p), Nat.lor (Nat.xor s.a (Nat.land s.a (ban s.m p))) t,
   Nat.xor s.u (Nat.land s.u (Nat.shiftLeft cfg.cv (Nat.add 4 (Nat.mul 5 p))))⟩
private def right (s : St) (p : Nat) : St :=
  ⟨s.m, Nat.xor s.a (Nat.land s.a (pt p)), s.u⟩
private def ins (cfg : Cfg) (s : St) (p : Nat) : St :=
  if s.a.testBit (5*p) then left cfg s p else {s with a := 0}
private def paint (cfg : Cfg) : St → List Nat → St
  | s, [] => s
  | s, p::ps => paint cfg (ins cfg s p) ps
private def clearBlue : St → List Nat → St
  | s, [] => s
  | s, p::ps => clearBlue (right s p) ps
private def initialCase (cfg : Cfg) (rs bs : List Nat) : St :=
  clearBlue (paint cfg ⟨0, cfg.initA, cfg.high⟩ rs) bs

private def Red (N : Nat) (c : Nat → Bool) (t : Nat) := t < N ∧ c t = true
private def Good (N : Nat) (c : Nat → Bool) (m : Nat) := ∀ p t, Red N c p → Red N c t →
  p ≠ t → (ban m p).testBit (5*t) = false
private def Fits (N : Nat) (c : Nat → Bool) (s : St) :=
  Good N c s.m ∧ ∀ t, Red N c t → s.a.testBit (5*t) = true
private def Closed (cfg : Cfg) (s : St) := ∀ c, ¬Goal cfg.N c → Fits cfg.N c s → False

private lemma triple {N : Nat} {c : Nat → Bool} (hn : ¬Goal N c) {u v w : Nat}
    (hu : Red N c u) (hv : Red N c v) (hw : Red N c w)
    (he : u+w=2*v) (hne : u ≠ w) : False := by
  have mono {a b e : Nat} (ha : Red N c a) (hb : Red N c b) (hc : Red N c e)
      (lt : a < e) (eq : a+e=2*b) : False := by
    apply hn
    refine ⟨true, a, b-a, by omega, ?_, ?_⟩
    · change a+2*(b-a)<N; have := hc.1; omega
    · intro t ht
      change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
      · simpa [h] using ha.2
      · simpa [h, show a+(b-a)=b by omega] using hb.2
      · simpa [h, show a+2*(b-a)=e by omega] using hc.2
  rcases lt_or_gt_of_ne hne with h | h
  · exact mono hu hv hw h he
  · exact mono hw hv hu h (by omega)

private lemma tag_good {N : Nat} (hN : N ≤ 181) {c p : _} (hn : ¬Goal N c) (hp : Red N c p) : Good N c (tag p) := by
  intro q t hq ht hne
  have pb:=hp.1; have qb:=hq.1; have tb:=ht.1
  have n1 : t+p ≠ 2*q := fun he => triple hn ht hq hp he (by rintro rfl; omega)
  have n2 : t+q ≠ 2*p := fun he => triple hn ht hp hq he (Ne.symm hne)
  have n3 : p+q ≠ 2*t := fun he => triple hn hp ht hq he (by rintro rfl; omega)
  have single (a i : Nat) : (1 <<< a : Nat).testBit i = decide (a=i) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  unfold ban tag
  by_cases ep : p%2=0 <;> by_cases eq : q%2=0 <;>
    simp only [ep, eq, if_true, if_false, Nat.testBit_or, Nat.testBit_shiftRight,
      single, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  all_goals (repeat' apply And.intro) <;> omega

private lemma joined {N : Nat} {c : Nat → Bool} {u v : Nat} (hu : Good N c u) (hv : Good N c v) :
    Good N c (Nat.lor u v) := by
  intro p t hp ht hne
  have a := hu p t hp ht hne
  have b := hv p t hp ht hne
  change (ban (u ||| v) p).testBit (5*t) = false
  unfold ban at *
  simp_all only [Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_false_iff,true_and]

private lemma ptbit (p i : Nat) : (pt p).testBit i = decide (5*p=i) := by
  simp [pt, Nat.shiftLeft_eq, Nat.testBit_two_pow]
private lemma fitsL {cfg : Cfg} {s : St} {c p} (hn : ¬Goal cfg.N c)
    (f : Fits cfg.N c s) (hp : Red cfg.N c p) : Fits cfg.N c (left cfg s p) := by
  refine ⟨joined f.1 (tag_good cfg.h2 hn hp), ?_⟩
  intro t ht
  by_cases he : p=t
  · simp [left,ptbit,he]
  · simp [left,Nat.testBit_xor, f.2 t ht, f.1 p t hp ht he]
private lemma fitsR {N : Nat} {s : St} {c p} (f : Fits N c s) (hp : ¬Red N c p) :
    Fits N c (right s p) := by
  refine ⟨f.1, ?_⟩
  intro t ht
  have he : 5*p ≠ 5*t := fun h => hp ((show t=p by omega) ▸ ht)
  simp [right,Nat.testBit_xor, f.2 t ht,ptbit,he]
private lemma fitsIns {cfg : Cfg} {s : St} {c p} (hn : ¬Goal cfg.N c)
    (f : Fits cfg.N c s) (hp : Red cfg.N c p) : Fits cfg.N c (ins cfg s p) := by
  simpa [ins, f.2 p hp] using fitsL hn f hp

private lemma bb {cfg : Cfg} {s : St} (p : Nat)
    (hl : Closed cfg (left cfg s p)) (hr : Closed cfg (right s p)) : Closed cfg s := by
  intro c hn hs
  by_cases hp : Red cfg.N c p
  · exact hl c hn (fitsL hn hs hp)
  · exact hr c hn (fitsR hs hp)

private lemma bbit : ∀ i : Fin 14, ∀ t : Fin 14,
    (base i.val).testBit (5*(t.val*(i.val+1))) = true := by decide +kernel
private lemma hits {N : Nat} (hN : 13 < N) (hN2 : N ≤ 181) {c : Nat → Bool} (hn : ¬Goal N c) (code : Nat) :
    ∃ t, (layout N code).testBit (5*t) = true ∧ Red N c t := by
  have line (a i : Nat) (hb : a+13*(i+1)<N) :
      ∃ t, ((base i) <<< (5*a)).testBit (5*t) = true ∧ Red N c t := by
    have hr : ∃ t : Fin 14, c (a+t.val*(i+1)) = true := by
      by_contra! nr
      apply hn
      exact ⟨false,a,i+1,by omega,hb,fun t _ => by simpa using nr t⟩
    obtain ⟨t,hr⟩ := hr
    have ht := Nat.mul_le_mul_right (i+1) (show t.val ≤ 13 by omega)
    refine ⟨_,?_, ⟨by omega,hr⟩⟩
    simpa [Nat.testBit_shiftLeft, Nat.mul_add, Nat.le_add_right] using bbit ⟨i,by omega⟩ t
  unfold layout
  dsimp only
  split
  · exact line _ _ ‹_›
  · simpa using line 0 0 (by omega)

private def rest (cfg : Cfg) (s : St) :=
  Nat.land (layout cfg.N (lineCode cfg (seek s.u cfg.slots 16 (Nat.sub cfg.high (Nat.land (Nat.mul s.a cfg.cv) cfg.fm))))) s.a
private def pick (mask xs : Nat) :=
  let near := Nat.land mask xs
  index (if Nat.beq near 0 then xs else near)
private def check (cfg : Cfg) (mask : Nat) : Nat → St → Bool
  | 0, _ => false
  | n+1, s =>
    let xs := rest cfg s
    if xs = 0 then true else
    let p := pick mask xs
    if xs = pt p then check cfg mask n (left cfg s p) else
    check cfg mask n (left cfg s p) && check cfg mask n (right s p)

private lemma checked {cfg : Cfg}
    (mask fuel : Nat) (s : St) (ok : check cfg mask fuel s = true) : Closed cfg s := by
  induction fuel generalizing s with
  | zero => simp [check] at ok
  | succ fuel ih =>
    simp only [check] at ok
    split at ok
    · rename_i hz
      intro c hn f
      obtain ⟨t,hb,hr⟩ := hits cfg.h1 cfg.h2 hn (lineCode cfg (seek s.u cfg.slots 16 (Nat.sub cfg.high (Nat.land (Nat.mul s.a cfg.cv) cfg.fm))))
      have bit : (rest cfg s).testBit (5*t) = true := by simp [rest, f.2 t hr]; exact hb
      simp [hz] at bit
    · split at ok
      · rename_i he
        intro c hn f
        obtain ⟨t,hb,hr⟩ := hits cfg.h1 cfg.h2 hn (lineCode cfg (seek s.u cfg.slots 16 (Nat.sub cfg.high (Nat.land (Nat.mul s.a cfg.cv) cfg.fm))))
        have bit : (rest cfg s).testBit (5*t) = true := by simp [rest, f.2 t hr]; exact hb
        rw [he,ptbit] at bit
        exact ih _ ok c hn (fitsL hn f ((show t = pick mask (rest cfg s) by have := of_decide_eq_true bit; omega) ▸ hr))
      · exact bb _ (ih _ (Bool.and_eq_true_iff.mp ok).1) (ih _ (Bool.and_eq_true_iff.mp ok).2)

private def R (a k : Nat) : Nat := geom 5 k <<< (5 * a)
private lemma k0 {cfg s} (ok : check cfg 0 70 s = true := by decide +kernel) : Closed cfg s :=
  checked 0 70 s ok
private lemma k1 {cfg s} (a : Nat) (ok : check cfg (R a 53) 70 s = true := by decide +kernel) : Closed cfg s :=
  checked (R a 53) 70 s ok
private lemma k2 {cfg s} (a : Nat) (ok : check cfg (R a 29) 70 s = true := by decide +kernel) : Closed cfg s :=
  checked (R a 29) 70 s ok
private lemma k3 {cfg s} (ok : check cfg (R 154 27) 70 s = true := by decide +kernel) : Closed cfg s :=
  checked (R 154 27) 70 s ok

private lemma initialFits {cfg : Cfg} (hinit : ∀ i : Fin cfg.N, cfg.initA.testBit (5*i.val) = true)
    (c : Nat → Bool) : Fits cfg.N c ⟨0, cfg.initA, cfg.high⟩ := by
  constructor
  · intro p t _ _ _; simp [ban]
  · intro t ht; exact hinit ⟨t, ht.1⟩

private lemma paintFits {cfg : Cfg} {c : Nat → Bool} (hn : ¬Goal cfg.N c)
    (rs : List Nat) (s : St) (f : Fits cfg.N c s) (red : ∀ p ∈ rs, Red cfg.N c p) :
    Fits cfg.N c (paint cfg s rs) := by
  induction rs generalizing s with
  | nil => exact f
  | cons p ps ih =>
    apply ih
    · exact fitsIns hn f (red p (by simp))
    · intro q hq; exact red q (by simp [hq])

private lemma clearFits {N : Nat} {c : Nat → Bool} (bs : List Nat) (s : St)
    (f : Fits N c s) (blue : ∀ p ∈ bs, ¬Red N c p) : Fits N c (clearBlue s bs) := by
  induction bs generalizing s with
  | nil => exact f
  | cons p ps ih =>
    apply ih
    · exact fitsR f (blue p (by simp))
    · intro q hq; exact blue q (by simp [hq])

private def SClosed (cfg : Cfg) (P : (Nat → Bool) → Prop) (s : St) : Prop :=
  (∀ c, P c → P (fun x => c (cfg.N - 1 - x))) →
  (∀ c, ¬Goal cfg.N c → P c → Fits cfg.N c s) →
  ∀ c, ¬Goal cfg.N c → P c → False

private lemma L {cfg P s} (h : Closed cfg s) : SClosed cfg P s :=
  fun _ hfits c hn hp => h c hn (hfits c hn hp)

private abbrev Ptt (N : Nat) (P : (Nat → Bool) → Prop) (u : Nat) (c : Nat → Bool) : Prop :=
  P c ∧ c u = true ∧ c (N - 1 - u) = true
private abbrev Pff (N : Nat) (P : (Nat → Bool) → Prop) (u : Nat) (c : Nat → Bool) : Prop :=
  P c ∧ c u = false ∧ c (N - 1 - u) = false
private def ins2 (cfg : Cfg) (s : St) (u : Nat) : St := ins cfg (ins cfg s u) (cfg.N - 1 - u)
private def right2 (N : Nat) (s : St) (u : Nat) : St := right (right s u) (N - 1 - u)
private def tf (cfg : Cfg) (s : St) (u : Nat) : St := right (ins cfg s u) (cfg.N - 1 - u)

private lemma sb {cfg P s} (u : Nat)
    (htt : SClosed cfg (Ptt cfg.N P u) (ins2 cfg s u))
    (hff : SClosed cfg (Pff cfg.N P u) (right2 cfg.N s u))
    (htf : Closed cfg (tf cfg s u))
    (hu : u < cfg.N := by decide) : SClosed cfg P s := by
  intro hsym hfits c hn hp
  have hv : cfg.N - 1 - u < cfg.N := by omega
  have huv : cfg.N - 1 - (cfg.N - 1 - u) = u := by omega
  cases hu1 : c u with
  | true =>
    cases hu2 : c (cfg.N - 1 - u) with
    | true =>
      exact htt (fun c' ⟨h1, h2, h3⟩ => ⟨hsym c' h1, h3, by simpa only [huv] using h2⟩)
        (fun c' hn' ⟨h1, h2, h3⟩ => fitsIns hn' (fitsIns hn' (hfits c' hn' h1) ⟨hu, h2⟩) ⟨hv, h3⟩)
        c hn ⟨hp, hu1, hu2⟩
    | false =>
      exact htf c hn (fitsR (fitsIns hn (hfits c hn hp) ⟨hu, hu1⟩) (fun h => by simp [Red, hu2] at h))
  | false =>
    cases hu2 : c (cfg.N - 1 - u) with
    | false =>
      exact hff (fun c' ⟨h1, h2, h3⟩ => ⟨hsym c' h1, h3, by simpa only [huv] using h2⟩)
        (fun c' hn' ⟨h1, h2, h3⟩ => fitsR (fitsR (hfits c' hn' h1) (fun h => by simp [Red, h2] at h)) (fun h => by simp [Red, h3] at h))
        c hn ⟨hp, hu1, hu2⟩
    | true =>
      let c' := fun x => c (cfg.N - 1 - x)
      have hn' : ¬Goal cfg.N c' := fun hg => hn (goal_reflect hg)
      have hp' : P c' := hsym c hp
      have h1' : c' u = true := hu2
      have h2' : c' (cfg.N - 1 - u) = false := by simpa only [c', huv] using hu1
      exact htf c' hn' (fitsR (fitsIns hn' (hfits c' hn' hp') ⟨hu, h1'⟩) (fun h => by simp [Red, h2'] at h))

private def cfg181 : Cfg := mkCfg 181 0xe2b123000000001d651f4000000000000006212aa01f957951c7601400091b98e100000000000c1e04240000000d72311800020a000038c000042e4000000000000011ea553dcc3000057700000000924000000008771b80000000000000000009c4000844c00000000000000000124400031cc0001b91c0f264000043e8000187057215b4000212c8320001d63000000070dce03b190a176668302606400000000008078c8c00000000000000000000082a8ceb55c80000000000000000082e400000000000000000000000035640000000000000000000019b814ee87d000156872468aa0a78000512c11d000185f48e8850000092272940000000000362d0780000000b17cd54b1689ae376c000000193600008aa076dd7700015fe253c9bd000000000000001190837000000001e06da00000000000000391000026cc8b4000000013d400000000000add16d520880057bc5950000000719022623e80000000000000106e0c5ac0000010d76604a5d57445a9378000083ad03293340000000e260000000000156375c800055780000000000367c00060f1d6800018230002c3c00000000000000576e4be0000caf48700004064000b0a0414000000000000000000000000000000008e10001cf0826c00029d953ba02800090c80000000000226cdef000000000002adc03c0000001c7d8370000000000052f800000006c61a8caa30000568000000000000000000a710001cfa003c00010f1cdc64ed53100000000000285000192700000000000000000000027bc000317cdd10000a8a0079c3c73fc0000001195230c00072d0676000000000011e063c0000535f02d000000000001401898da475280008140000000000012940005640e08005000000004785708c190000a120000d4f22bc00032a800054b11db000000000000002ab400000000003140000000184b500080f65a2c690000000000099f000000090f0000000110e078000034d99721a668500002887000241e07f98411c08000000203702f991330c81ae0000a1c11049e0803d57c00008911974000000000075f00003516069121d0b431b8000723000057a9d6d00014b90001d4500006fd000050947e599f73840000000000100023f060611d399c00000000000000000393803761cd89b000000047300001438000000000000014a030f0000000030765006530b699ae21f4000180c00019108d20000ab2000000000005b8542400051568b9602982847f809607d00000000000247400041a581e54d8000000000000009db000064e00010912550000035cc05000000000002f800000000000000669000013ad8a551904dc000198b114000000010965398000742400000000000000000270800024c58910000000000000091f640091cec4173980000001140000213b000158600000000000959041026c6654000b1540008399217000000063acca534c4d400000000034892c63980000000000000200023ae05f00002940000000000000000014910000d6300020c81709c1e0000c5500000000001c2800024e1642559a00000000000c96280c9130000a53014000040f20230a280dc10c9c55000068003ac16d00011040000000000000000028a557e459000000000000000000000000014b4000009100000000000c910000c0a21040000001d13179400000006d00000000000000044d800090a0000a0b400000000001014c0f00000004142814000000005dc00064b0000502914f00000000000000000120811a58500000cb904d91a400006b20000423308d5e0091084682d1ca001cc31100028050000000000000080280000b5400053840ff000042d20f14058014e71000000000000000000000043a4c306180000000000000000009ec0af51cc000000000039d800028acce1000000000018d2000081423c1d1d000000000000c8000055e000000084880000001122657800037e4000000000000002fd00009a9000102d00002a80000000000196d81900000000c006230ca000000000000cb439b1d180000000251400018340000000000000000000000000974000a26cdae000117c01f6c6e000000001046f30000d81000000035dd22100005ea000002892bd1b8456400033fc0000000000000000000010eb000248700000001b7c0000a6494a0001559000000027aa04b312c000000000007bc4e6000000027f800000020af0000000000000007aa8690000000216897740000000000000260400050b40004118000000101e0000000a1b800000005f913200000000cf027d000000000008348000916800012bc000000000000006120000518632020d470800020b400000006d50002c370000a6c4640473266957700019a90000000099d48c7140000452800000009a4000000000000000000334403c0000002c2d0000000000302353c0000000000000000003190000044c33962d289154602ee84b0d950000000000000063fd4372a024a0000068a38d4419394c000217c0000000000000210e605000037584f09321014c02800053495271a504823924000000000034b0000000113104c4000000000000f000025f000000018fa349c0001af000000018aa062c0000002c7808c1d59071c0000002441525800000002c64168000000000042f800061e000040140000000000000000000000002a3d469000000000001d10001c0a000000026e000000000001b04000000000080c9d400000000628113b000090e52bc000726c0004474000008c4e10002c32c0780000000000242400022e400035a0000000006900008870000000000000000000000000000387034305284be00020be710400000000008410a3a0000320905283c000111300000000001800000000000000000000000000242d00008be56f4000000000021e00007411990000000000000000b40a26000025800001e5833426262bf0050000000c0660ff0000000474400026180000000cd7749d8690000000000045500000000000000000005a25a000013e8000171c000064000006f40002af000047bc00000028320000d6d00000000000000000000000000000a03028475a84b42bc03216cc0000000d3b708e8a0000119f000000000006ee5550000144c00050c80000b040000190000c000000466800002d14f50000000153d882199c00000019770000db3000000000000000000000732000000000000000000a168c8274d80000000000232109b51e0000262e0a55118000717c000000069e316800000000b90000000000145f00008e60000000412c06e000195925024aa000000000014eb000000000014aa385d5b800000000af2855000118108d54fa000000000011ae15f0000000040a00000004618000058c19a000000072e4000000000000000000001230000207345c800000000827578000000000043480000001cf50000c14000088c08e800027580000000d5e19edd0e0000000337102800010e6a190000521e88c0002c73073000028d4000000284600020a05294000408c00053fd5a40870ccd21a4000000000039ec00074b00000b92c14a08e491201400070b400000005540000000000000009380003104000000000000000000002c23000000000000000000c6961b95040000000000000057d242300000000001887000000050a18c30000a7b00010550000000000000006e00000000000000000028c000000015a9134800093e90a516682039398046911866c56b881e049c63500015400002819a1cc00000000000001087370800047940003398118000022100008dc2a78dcc000184664386f8526c000135e1368168a4e023280f0c30000000000046cc00017d0a67000000063d4000000033e0000cd2000000031f59540000000567c00000000000000000b12e08271cc0006514000000000016040004320000000000000009c700018b9116886e8230000000246971a40000000d86000197c00000000029caf0002437196017c17f80000002c5000000e617819bd5370000000289600000009155c4b544d4cd08ac00000000000b2c00042a854a5104e1200000000b7c000133400000020879140d09935c540c0c8936635d51d000000034381a4330c00023fe03c0000000417cdb8167c0001744000000000066cd9310000e21103dc7864880000002882000189600002f30000000937058b00006ad00000c3326cd7c0000000082032f926d12c000000022080000000000000000000000000000000000000020661310000e8015140000ca80a000019182821226000000093ac0a53460e5d00008a0000140f33d414f000194a000154a43d556d000000023d4d9a0000000c0dc4a00000c2d0000c3724600000000000012c000000000009d8df4182115427e44c3462c0000000d220001c9605140007488000017dd3124ec15e274421700001b300005ef430c000912d91d00000000000000000000000000000000000000000000028af18ac000000000025b40006370000000000041cc0002960000000000019c4a0d00000008460000192400000020c305a000000000fa00002a336a6482000000000002e95489d5470140000c6ca21015402d61f400056cd22b4386c0f0000000235c0000001c46067c586000049b0564000753e405000000013fec19000240a149c000b01444600024b40001ccd208c000806453600002b20000000835c00000000000001c8700014500002478033590400028280000000000000000009e541051bd402800004b000080b400000030142adc000000000000010cd0000000508c1228156c46001543c1732496344c0000000000437201480a115e000000018ea4f0458e0f50000000000120d917c00072f8000000185a00000000001ceb158ca85000080a06a4504000000066195810a3c0000000000a0000aa00000000000000000046e0002109000000000004b90001864000000000024a506540003322c1e000108229880000384d0400000005514d1d00000f51259c82000185512d0a3f00000000000a4460c923f000000000000000001c32000000038fd5cc575889610dc00000000000000e6218fc00000020e116f4000000000000000000000000000085512a9145849c68f0708000241240f000096316b86627168000000285fa07800093d4a9931e00005438cbe000032500009cc0001c00148800000000000000e3a0000000810452c0000000379400000000000000c87a1e08a545a00000000000000013b00024190000000a2d000000009275654000000041e2b045590000000811800000000001a140000001d3b000000083e80001ba400051691a9000284100018be18c0a4981f5caa3834000449ce5800000000002c0a14c400083c000003c00002a500000001414000141970514c30000000185c00048d445f00018378258000006558b658c00047d0000419044b000000040dc00005c800051b80000000cfa00000002654000603c6b7000111800008730000000000000000000000000864000000036f400000005db934800000010f000000000000154000141e000000060b4000147400081e209100000000000000000000037f8000000000016924b937a9cd70000d4a442400000008cd42300004849c1943fc6cb480c428633400045dc00025c80000000d9011f40000000000a0dc25300000000000000000206e000248c00010a0371d94f91914c800006a8026cc28084800000000000000000000107d571c95e000000000000001759cd20000000 2357
private lemma init181 : ∀ i : Fin cfg181.N, cfg181.initA.testBit (5*i.val) = true := by decide +kernel

private abbrev m181_P0 : (Nat → Bool) → Prop := fun c => c 87 = true ∧ c 93 = true ∧ ∀ q, 87 < q → q < 93 → c q = false
private def m181_s0 : St := initialCase cfg181 [87,93] [88,89,90,91,92]
private abbrev m181_P2 := Pff 181 m181_P0 80
private def m181_s2 : St := right2 181 m181_s0 80
set_option maxHeartbeats 0 in
private theorem m181_t1 : SClosed cfg181 (Ptt 181 m181_P0 80) (ins2 cfg181 m181_s0 80) :=
  (sb 64 (sb 66 (sb 78 (sb 36 (sb 55 (L k0) (L k0) k0) (L k0) k0) (sb 42 (sb 85 (sb 63 (L k0) (L k0) k0) (L k0) k0) (L (k2 130)) (k1 58)) k0) (sb 78 (sb 42 (sb 51 (L k0) (L k0) k0) (L (k1 34)) k0) (L k0) (k1 70)) (k1 94)) (sb 76 (sb 62 (sb 54 (sb 36 (sb 22 (L k0) (L (k1 58)) k0) (L k0) (k1 46)) (sb 66 (sb 40 (L k0) (L k0) k0) (L k0) k0) (k1 46)) (sb 58 (sb 66 (sb 53 (L (k2 142)) (L k0) k0) (L k0) (k1 118)) (L k0) (k1 94)) (k1 34)) (sb 58 (sb 50 (sb 82 (L k0) (L k0) k0) (sb 71 (sb 70 (L (k2 130)) (L (k1 82)) (k1 58)) (sb 57 (L (k1 46)) (L (k1 46)) (k2 106)) (k1 46)) (k1 58)) (sb 55 (sb 83 (sb 59 (L k0) (L (k1 58)) k0) (sb 79 (L (k1 34)) (L (k1 58)) (k2 106)) k0) (sb 85 (sb 72 (L k0) (L (k1 46)) k0) (sb 61 (L (k1 46)) (L (k1 58)) (k1 70)) (bb 98 (k1 46) (k1 46))) (k1 94)) (bb 95 (k1 46) (bb 98 (k1 46) (bb 101 (k1 46) (bb 83 (k2 58) (k1 46)))))) (bb 95 (k2 82) (bb 101 (k1 94) (bb 83 (k1 82) (k1 46))))) (bb 95 (k1 34) (bb 98 (k2 34) (bb 101 (k1 34) (k1 58)))))
set_option maxHeartbeats 0 in
private theorem m181_t2a : SClosed cfg181 (Ptt 181 m181_P2 78) (ins2 cfg181 m181_s2 78) :=
  (sb 45 (sb 76 (sb 58 (sb 61 (sb 75 (L k0) (L k0) k0) (L k0) k0) (sb 34 (sb 60 (L k0) (L k0) k0) (sb 42 (L k0) (L k0) (k1 58)) (k1 118)) k0) (sb 68 (sb 79 (sb 48 (L k0) (L k0) k0) (sb 59 (L (k1 82)) (L (k1 34)) (k1 106)) k0) (sb 64 (sb 60 (L (k1 46)) (L (k1 46)) (k1 46)) (L k0) (k1 82)) (k1 70)) (k2 82)) (sb 27 (sb 48 (sb 76 (L k0) (sb 56 (L (k1 70)) (L (k1 34)) (k1 46)) (k1 82)) (sb 42 (sb 24 (L (k1 58)) (L k0) (k1 58)) (sb 39 (L (k1 58)) (L (k1 58)) (k2 58)) (k1 58)) (k1 58)) (sb 36 (sb 56 (sb 64 (L k0) (L k0) k0) (sb 68 (L (k1 58)) (L (k2 130)) (k1 70)) (k1 70)) (L k0) (bb 162 (bb 105 (k1 118) k3) k0)) (bb 144 (bb 105 (k1 34) (bb 141 (k1 58) (bb 165 (k1 34) (k1 58)))) (k1 70))) (bb 144 (k1 58) (bb 153 (k1 106) (bb 162 (bb 105 (k1 58) (bb 114 k3 (bb 123 (k1 58) (bb 138 (bb 60 (k1 70) (k1 70)) k0)))) (bb 171 (bb 105 (k1 70) (bb 114 (k1 70) (bb 120 (bb 123 (k1 70) (k1 70)) (bb 123 k3 (k1 118))))) k0)))))
set_option maxHeartbeats 0 in
private theorem m181_t2b : SClosed cfg181 (Pff 181 m181_P2 78) (right2 181 m181_s2 78) :=
  (sb 76 (sb 66 (sb 55 (sb 68 (sb 36 (L k0) (L (k1 34)) k0) (L (k1 82)) k0) (sb 75 (sb 54 (L (k1 10)) (L k0) (k1 10)) (L k0) (k1 46)) (k1 82)) (sb 62 (sb 60 (sb 77 (L (k1 58)) (L (k1 46)) (k1 94)) (sb 85 (L (k1 46)) (L (k1 70)) (k1 46)) (k1 106)) (sb 74 (sb 85 (L (k1 58)) (L (k2 58)) (k2 58)) (sb 86 (L (k1 58)) (L k0) (k2 106)) (bb 94 (k1 58) (k1 58))) (bb 94 (k1 70) (bb 86 (k1 58) (k1 94)))) (bb 94 (k1 70) (bb 106 (k1 118) (k1 70)))) (sb 86 (sb 77 (sb 64 (sb 65 (L k0) (L (k1 10)) k0) (sb 72 (L (k1 106)) (L k0) (k1 94)) (k1 58)) (sb 75 (sb 52 (L (k1 46)) (L (k1 34)) (k1 46)) (sb 74 (L (k2 82)) (L (bb 82 (k2 106) (bb 83 (k1 58) (bb 84 (k2 106) (bb 73 (k1 70) (k1 58)))))) (k1 82)) (k1 46)) (k1 106)) (sb 82 (sb 68 (sb 64 (L k0) (L (k1 70)) (k1 70)) (sb 64 (L (k1 58)) (L (bb 96 (k1 58) (bb 84 (k1 58) (k1 58)))) (k1 58)) (bb 97 (k1 46) (k2 106))) (sb 84 (sb 73 (L (k1 70)) (L (bb 79 (k1 70) (bb 74 (k2 70) (bb 77 (k1 106) (bb 69 (k2 130) (bb 70 (k1 46) (k1 82))))))) (k1 46)) (L k0) (bb 106 (bb 83 (k1 58) (bb 74 (bb 85 (k2 118) (k1 46)) (bb 77 (k1 94) (bb 71 (k1 46) (k1 46))))) (bb 108 (k1 70) (bb 110 (bb 95 (k1 106) (bb 101 (k2 70) (bb 103 (k1 70) (k1 58)))) (bb 112 (bb 70 (k1 58) (k1 34)) k0))))) (bb 96 (bb 95 (bb 101 (k1 58) (bb 106 (k1 46) k0)) (bb 101 (k2 70) (bb 83 (k1 58) (bb 74 (k1 58) (k1 58))))) (bb 106 (bb 95 (k1 34) (bb 101 (k1 58) (bb 83 (k1 70) (bb 74 (bb 107 (k1 46) (k1 58)) (k1 46))))) (bb 84 (bb 108 (k1 70) (bb 110 (bb 95 (k1 46) (k2 106)) (k1 46))) (bb 108 (bb 97 (k1 46) (bb 101 (k1 58) (k1 106))) (bb 110 (bb 68 (bb 112 (k1 58) (k1 82)) (k1 70)) k0)))))) (bb 96 (bb 97 (k1 70) (bb 103 (k1 70) (bb 82 (bb 98 (k1 58) (bb 101 (k1 58) (k1 58))) (bb 73 (k1 70) (bb 67 (k1 58) (k1 58)))))) (bb 98 (bb 97 (k1 82) (bb 106 (k1 58) (bb 82 (k1 34) (k1 58)))) (bb 106 (bb 84 (bb 97 (k1 118) (bb 73 (k1 46) (bb 67 (k1 46) (k1 46)))) (bb 72 (bb 108 (k2 94) (bb 112 (k1 58) (bb 116 (k1 94) (bb 120 (k1 46) (k2 106))))) (bb 64 (k1 58) (k1 70)))) (bb 108 (bb 95 (k1 58) (bb 101 (k1 58) (k2 82))) (bb 110 (bb 84 (k2 106) (bb 68 (k1 70) (k1 70))) (bb 112 (bb 84 (k1 58) (bb 68 (k1 46) (bb 72 (k1 46) (k1 46)))) (k1 82)))))))) (bb 94 (bb 86 (bb 97 (k2 118) (bb 103 (k1 70) (bb 105 (k1 46) (bb 106 (k1 46) (k1 70))))) (bb 83 (bb 96 (k2 106) (bb 97 (k1 46) (k1 46))) (bb 74 (k1 58) (k1 70)))) (bb 96 (bb 95 (bb 101 (k2 94) (k1 58)) (bb 101 (k1 58) (k1 106))) (bb 86 (bb 106 (bb 95 (k2 58) (bb 101 (k2 58) (bb 107 (k1 70) (bb 113 (k2 106) (bb 116 (k1 94) (k1 70)))))) (bb 108 (bb 95 (k1 58) (k1 58)) (bb 112 (bb 95 (k1 82) (k1 58)) (k1 58)))) (bb 82 (bb 106 (k1 46) (k1 94)) (bb 84 (bb 106 (k1 70) (k1 70)) k0))))))
set_option maxHeartbeats 0 in
private theorem m181_t2c : Closed cfg181 (tf cfg181 m181_s2 78) :=
  (bb 94 (bb 97 (k1 58) (bb 98 (bb 104 (k1 58) (bb 105 (k2 106) (k2 106))) (bb 103 (k1 46) (bb 104 (bb 83 (k1 34) (bb 74 (k1 58) (k1 58))) (bb 105 (k1 94) (bb 106 (k1 46) (k1 82))))))) (bb 98 (bb 97 (k1 94) (bb 85 (k2 58) (bb 106 (bb 79 (k1 46) (bb 82 (k1 70) (k1 94))) (bb 79 (k1 106) (k1 58))))) (bb 86 (bb 104 (bb 97 (k1 34) (k1 70)) (bb 106 (bb 97 (k1 82) (bb 73 (k1 58) (k1 46))) (k1 70))) (bb 104 (bb 97 (bb 83 (k1 70) (bb 74 k0 (bb 68 (k1 46) (k1 70)))) (bb 85 (bb 95 (k1 58) (bb 74 (k1 58) (bb 68 (k1 70) (k1 70)))) (bb 103 (bb 110 (k1 46) (bb 75 (k1 70) (k1 46))) (bb 106 (bb 79 (k1 46) (bb 73 (k1 46) (k2 82))) (bb 109 (k1 70) (bb 112 (k1 94) (k1 46))))))) (bb 106 (bb 84 (k1 70) (bb 76 (k1 82) (bb 72 (bb 112 (k1 46) (bb 116 (k1 34) (k1 46))) (bb 64 (k1 46) (k1 58))))) (bb 82 (k1 58) (k1 46)))))))
set_option maxHeartbeats 0 in
private theorem m181_t3 : Closed cfg181 (tf cfg181 m181_s0 80) :=
  (bb 97 (bb 96 (bb 102 (k2 106) (bb 103 (k1 70) (bb 104 (k2 106) (bb 108 (k1 82) (bb 109 (k2 118) (k1 82)))))) (bb 98 (bb 102 (k1 58) (bb 104 (k1 46) (bb 105 (k1 58) (bb 108 (k1 70) (bb 110 (k1 58) (k1 94)))))) (bb 102 (bb 85 (k1 70) (bb 79 (k1 58) (bb 82 (k1 58) (bb 76 (k1 58) (bb 70 (k1 118) (k1 70)))))) (bb 104 (bb 86 (k2 70) (bb 110 (k1 94) (k1 46))) (bb 108 (bb 83 (k1 70) (k1 70)) (bb 110 (k1 58) (k2 94))))))) (bb 85 (bb 96 (bb 98 (k1 106) (bb 102 (k2 106) (bb 103 (k1 70) (bb 104 (k1 58) (bb 108 (k1 70) (bb 109 (k1 118) (k1 46))))))) (bb 98 (bb 71 (k1 106) (k1 58)) (bb 102 (bb 95 (k1 58) (bb 104 (k2 106) (bb 107 (k1 94) (bb 110 (k2 118) (k1 46))))) (bb 104 (k1 70) (bb 82 (k1 118) (k1 70)))))) (bb 103 (bb 79 (k2 118) (bb 82 (k1 58) (bb 76 (k1 94) (bb 70 (k1 46) (bb 61 (k1 82) (k1 46)))))) (bb 79 (bb 96 (bb 82 (k2 106) (k2 106)) (bb 98 (bb 82 (k1 70) (k1 58)) (bb 101 (k1 94) (bb 102 (bb 109 (k2 130) (bb 112 (k1 70) (bb 115 (k1 58) (k1 58)))) (k1 46))))) (bb 82 (bb 96 (bb 109 (k1 34) (k2 106)) (bb 98 (k1 58) (bb 86 (bb 95 (k2 118) (k1 46)) (bb 102 (bb 109 (k1 58) (bb 112 (k1 70) (bb 115 (k1 58) (k1 58)))) (k1 94))))) (bb 76 (bb 109 (bb 96 (k1 70) (bb 86 (k1 46) (k1 106))) (bb 112 (bb 86 (k2 58) (k1 46)) (bb 115 (k1 46) (bb 118 (bb 96 (k1 46) (bb 86 (k2 58) (bb 102 (k1 46) (k1 46)))) k0)))) (bb 70 (bb 109 (bb 95 (k1 94) (bb 96 (k1 34) (k1 58))) (bb 112 (bb 95 (k1 106) (k1 46)) k0)) k0)))))))
private theorem m181_root : SClosed cfg181 m181_P0 m181_s0 :=
  sb 80 m181_t1 (sb 78 m181_t2a m181_t2b m181_t2c) m181_t3

theorem result181 : ∀ c : Nat → Bool, c 87 = true → c 93 = true →
    (∀ q, 87 < q → q < 93 → c q = false) → Goal 181 c := by
  intro c h87 h93 hgap
  by_contra hn
  refine m181_root ?_ ?_ c hn ⟨h87, h93, hgap⟩
  · intro c' ⟨h1, h2, h3⟩
    exact ⟨h2, h1, fun q l u => h3 (180 - q) (by omega) (by omega)⟩
  · intro c' hn' ⟨h1, h2, h3⟩
    apply clearFits
    · apply paintFits hn' _ _ (initialFits init181 c')
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨by decide, ‹_›⟩
    · intro p hp ⟨_, hc⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        exact Bool.false_ne_true ((h3 _ (by decide) (by decide)).symm.trans hc)

/-!
# Centered red sites on 180 positions

The arithmetic-progression geometry and reflection proof adapt the checked
186-site three-gap certificate, following the adjacent-window proof by sprajs,
anmolspace's certificates and nijv's reflection proof.
-/
private def cfg180 : Cfg := mkCfg 180 0x385c00000000003550000121c000000000082d0000197598b00015ea324400042f800000011c200009950000000000000000000000000000000000000000000000e44907957c16686bc00018c80002437000000073d552715dc000000000000006b2000000000011950000000387000048348d731690ff00000000b1800000008d2000284100000001bcc000000000063e853100000002502878b0a000020c8dd10000000000000000000000014000a21c8e6635d1d10000a710000000085c00040b40000000109458cd810000e30000046493d54b91410000135c00000005f946ba846000000070dd8050000000917d1b8241000033200000000a3a353c000000288270c85ae4515464000000012d248743980000000a080000000000000016cc000b16800062445ef0001cd200001db7280000000112c000000000010d2000000084c400000021042870000356485032d0000480d92245280000000814476c00000004c3711903cb0dcc69000000038980000000000080c6da000000055dc0004730000000080f00006f80001c7851a4000930c00083840000000000000044618c000000000002014000a065c00619000030f000060dc000365446e12300006566800000196d000000021f46fd0000000000000000000000a3c68a05f0e4e0001c140000d0e7190000192400080a00000000dc200000cd000000082bc000000000023fc00000000000000000643800092940dc0000000000082344ee4966050000000110e91189a4000000000009ae75a0000000000012e55c20001c7d0550000644c000000286e0000000199c0000000000653d4144230046c0c81b342809d154eccbec002c1947d18ff0000d6d9230000000146e0000000000198690c800000000000759037110400000028690000000105051d0000000000185a82e4000000053680518a543ac00000000000001d1d92a8931329400000000000000000000000000004230000000608c000000282800011ea00010f500000002104000000000000024c830149db0384000258c419558e4eb000097733d40003231cf000000003528000000000005dc00019881d1000000000004eb0000000420800000000000000000294c52200000000000000000011d0000000249c000408c0001280000000025d664000022a894500018eb28348f000020e6000055e00005d60000000000000013c00000000de500000000000000000000083d40000000000000052c35f287d00000000001c0f20780000000000000011837800000000000000000000000002a280000001069000208738e94fa000000057bc5cc0002c2d537100f00000000000000000000020a033981b80000000000000196366a4000099e0410bf68a52564d3628c06e4848a0a0325800050b400002a80000001caa000000024ec000450000007f985f717d80f421c0000000000248800000002f80000000b1b80004460087000000050f08372a64000000040006180000000000926c00000020be00018730000000000000091b917200002d57410000358f01e0af2832430c0be7438dd601e000016e0dfe050044b03d4617606400000000000884000000000052d00000000000b1cc00044241ae14600000000000000208234c400000001a90000000000063500008c30000db300000000002c410000da90000000544c0ff900005f74c4000a26c0008078c280000000000000000004e1b17ec5006f400083343070000000000053b15b412c00024d7000000000000004474000000000000004d24384a17471cd90000000054d800000001720000000000211d444c2b70002019437000000000000000a8f61f55b802305903348000000000000000000000000000000000000006259d720ba4000b014000912c00040158aa21cc0002960000000000000b64e10000000724463a8014000000000026680000000000000000017d0a03212c80a00000c826a6c1400010f00730000149c5c7000000002e607d0000d8b000000019c4c140000000000067691540000a78c4b0001c550000000244c0000000000161800012580000000000000106e74ec000510400000008c8730ccff000054f0000c19000000a000023f735dd27815681e06400000000c55000000000011fe000000082a8000000200f20f00000000000535c0a52a50073000000054c4000000029900000001781c05612e0d7000000027d000000000000000019000208c00000002a78a260000db80000e0d6208000000000041e288c179400007809ea000186951f400026cc0001a64000721d04b00000000000e3f00008e160000000000000000000056f4000000000000008eb7028000729400037e4000b12c16d75b49fe7141d2200009e5000000005294ff62f8249000086964d800048d40000245186000067b14398dc6140050000000009c4c410000000000000039da4af39b15d6048800033ac0001690280101400007bc00000000001654000000245a62311d68370000000014f000000030000000000000000093600000f000020c80002c00000090e062d84651e2c460000000335c00000000000000000000089b44c5504262d83c337000000002533460caa0000000000159a04d95f400006a30000ab7a1680000000000000000000002a364b0a76000000000018c3a0f00000001ccd12f80000000000000198124b000000005d1044c33400000000000dae00002b20002c0f0000c50000000027e4000000024e0000d9a0000000571cd9f0c58000000045a000240a72e400082580000000000000000010c80000000000000000039740000000c780000000502847300028500000000c02800000006ee40a0000726ec3218ac28a92800000000000557800000000000001c5a000021c0000568435c86e071c49100000007208000399c0000000000000000000014e1000149b00000001b4151891e00000000000000000000000000000325000193b0000000000000005655cc00000005399ce612940000001014026c00000015220000104000112700000003924000000103200009720000000000195e00000000000da4934800000005c2000000000500000000000830d595000240500000000000000908c918507800000799b384d923a00028052280000646031b0000000528060d0002428515400065dc00000008b4000006430c80000000000560400000000000001c2d0000000a05000044d994a0000000321c0000000a85098891d91a4000543800061e002802d1d36000000000018b9167c000000010e8244626000009600019725425c1e000000013e84280000545665542326f4000708c47d0000000844c00029254c800000001b0400000011680003028842518b000000026406ada1cc45f517c0001b54000000000001040000000000000000041928a00bcc2d0000005a000058b0000d860000000288400021900006104ab200000000000000547559022bc0230000000000156d00000000000000349c19a626c000633400052300002a8e0640000680180c8823385545000240f350182891f400025299b8000082d13fc4af000157260ca023910509b75dc000000049b83c0e3528aec693578513a258000000200019b1cbe534800000012300000000000033e10b555991cc0000000c2d0000a440bb8d2290f00000000000000000021558e100000000001d4f00000000000000000000063c000080ca073000000045dc0000000000000000000000000000000000046936f400032e585547940000960000000209b020a82d0000c2328480000000000152806e000000046040000000000b0280000000000000000000018b400000550000000347400000000000000000000000023d680a000000066680000b6800048980000000000000000073e8000271d4be3848000482000046a400032bc0006550000758d1ef000000000008a535dc00050a14377424d2c00000000000000914000054b10730000509621c000649c0003960000000000050640000000000000148783ac00000000002708000000019f00000002168a67000000015f1d400000000000144b453c27600000000000000424400000010fa0000000000191d71cd968000000035a18a000004e663980004028000000000006904dc00000000000c4608e82940000000012c00022580000000c73158c32025b59ae70a0621c08c000817ec64000000062bc000000144600000000000000000000042a868f567e8af000043700dc0000ca8000000000053c0000120a4190b058d20002c5500024be21e08fa0000000000000041f40002064000000018104ec00006e00000b908460002050176c00037d026c0000986a0dc00050141c20000000000280f0000000217c5fea24400047800004690e5357e42354294000467c000650065300014a50002046000000043214914154000755301429740001adc8cd29b11b317a8000000000000000000001d18275800015640000000000000061222f83028460000030c00000020d2000016800000000001cc8000284b00000000000e7b6515c191aa0aad550000075280000000000000000000028aa0000230744caa8083430c0000000000199f0000d04000000007950af13224b419600000000212330c00071040000001909000242d328095e2938000376e06907e4000000000000000004000000160400027bc694712ce710000d132af0311c014e6200024cd0000c8213d545a0000d3b533400001f40007578000000089100c82df46685547515c3c00015a441055db52a9c69a17c000b07800056a4c0a05795e500000000000a350000c640000685035c000000000093980000000000000180a61ba8b4b0f01270000000000000047e400041189e057440eb000197c11546e90001ce116f46082a00540000158b000122b0000c1e0000000520800031b8000812c64e00000006410c7d57800e6000000037a8000553e1271b18000380c88742e457263d515e000000038848000000000000043c0000cf0000000000019a4000000052bc0000000000000000000020a500000000514ce600001310001cb47258000000000f514246426e003c0000000000202d000000035c800071b896853acdef00008b90000c9b0000000114154a000000080dc00018fc000484800045511bd000000038ac5a943340000000d09924540fa19041e73ac000000000080f000045b400003e800056ce4dc81e00008028000237024409ec9091a7832f0000285525800000000000000478000156812a955400000690001432000000018724142604000000022b0000000317dcdc00000000000000000040a4168dc70aa00000000000b08e4f0000212c0000c371910000c0b440f6078d45407800000009540001cff4411d2c0000ccd72300000000000000000064c41ea51ce855000000000006cb000000000000af843905f000182d000000045f12210000000000205a0001400414000008201f475640d229ed0b4000000056b897c406400083e8000485c0004640dcc000248283fc0000000000267c9cc0002823000000000014f51b7c000c06400000004cd0000000303ccfa0280e080000000000000000002ad00000000001122000000000014c30b2c1954258a3f00000000000000298800000024b9000300f058c000000088c00015864565caf0000000089894f48700000000000 2333
private lemma init180 : ∀ i : Fin cfg180.N, cfg180.initA.testBit (5*i.val) = true := by decide +kernel

private abbrev m180_P0 : (Nat → Bool) → Prop := fun c => c 86 = true ∧ c 93 = true ∧ ∀ q, 86 < q → q < 93 → c q = false
private def m180_s0 : St := initialCase cfg180 [86,93] [87,88,89,90,91,92]
private abbrev m180_P2 := Pff 180 m180_P0 77
private def m180_s2 : St := right2 180 m180_s0 77
set_option maxHeartbeats 0 in
private theorem m180_t1 : SClosed cfg180 (Ptt 180 m180_P0 77) (ins2 cfg180 m180_s0 77) :=
  (sb 73 (sb 72 (sb 59 (sb 55 (L k0) (L k0) k0) (sb 55 (L k0) (L k0) k0) k0) (sb 64 (sb 63 (sb 50 (L k0) (L k0) k0) (sb 54 (L k0) (L k0) k0) k0) (sb 56 (sb 67 (sb 51 (L k0) (L k0) k0) (L k0) k0) (L k0) k0) (k1 58)) (k1 58)) (sb 76 (sb 57 (sb 74 (L k0) (sb 54 (L k0) (L k0) k0) k0) (sb 72 (L k0) (sb 60 (sb 55 (L (k1 58)) (L (k1 82)) (k1 58)) (sb 54 (L (k1 46)) (L k0) (k2 82)) (k2 82)) (k1 58)) (k2 82)) (sb 82 (sb 63 (sb 60 (sb 46 (L k0) (L k0) k0) (L (k1 70)) k0) (sb 59 (sb 64 (L k0) (L (k1 58)) k0) (sb 80 (L (k1 46)) (L (k1 70)) k0) (k1 118)) (k1 70)) (L k0) (k2 58)) (k1 46)) (k2 58))
set_option maxHeartbeats 0 in
private theorem m180_t2a : SClosed cfg180 (Ptt 180 m180_P2 75) (ins2 cfg180 m180_s2 75) :=
  (sb 67 (sb 56 (sb 73 (sb 54 (L k0) (L k0) k0) (sb 66 (sb 70 (L (k1 34)) (L k0) k0) (sb 52 (L (k1 58)) (L k0) k0) k0) (k1 82)) (sb 52 (sb 65 (sb 76 (L k0) (L k0) k0) (sb 47 (L (k1 70)) (L k0) k0) (k1 46)) (sb 72 (sb 54 (L (k2 130)) (L (k1 46)) (k1 34)) (L (k1 82)) (k1 58)) (k1 46)) (k1 46)) (sb 62 (sb 70 (sb 71 (sb 59 (L k0) (L (k1 34)) k0) (sb 76 (L (k1 34)) (L (k1 58)) (k1 34)) (k1 46)) (sb 73 (sb 5 (L (k1 34)) (L k0) (k1 46)) (sb 61 (L (k1 34)) (L (k2 94)) (k1 82)) (k1 94)) (k2 106)) (sb 72 (sb 60 (sb 70 (L k0) (L (k1 118)) (k1 106)) (sb 59 (L (k1 82)) (L (k1 118)) (k1 118)) (k2 118)) (L k0) (bb 127 (k1 10) (k2 106))) (bb 107 (k1 94) (k1 82))) (bb 94 (k1 46) (bb 85 (k1 106) (bb 103 (k1 94) (k1 106)))))
set_option maxHeartbeats 0 in
private theorem m180_t2b : SClosed cfg180 (Pff 180 m180_P2 75) (right2 180 m180_s2 75) :=
  (sb 73 (sb 84 (L k0) (sb 64 (sb 70 (sb 59 (L k0) (L k0) k0) (sb 65 (L (k1 106)) (L (k1 58)) (k1 58)) (k1 70)) (sb 56 (sb 67 (L (k2 58)) (L (k1 70)) (k1 70)) (sb 52 (L (k1 70)) (L (bb 76 (k1 58) (k1 58))) (k1 70)) (k2 58)) (k1 58)) (bb 103 (k1 58) (bb 107 (k1 46) (k1 46)))) (sb 71 (sb 67 (sb 76 (sb 54 (L k0) (L k0) k0) (sb 70 (L (k2 82)) (L (k1 70)) (k1 106)) k0) (sb 61 (sb 70 (L (k1 118)) (L (k1 58)) (k1 34)) (sb 76 (L (k1 34)) (L (k2 58)) (k1 70)) (k1 58)) (k1 82)) (sb 69 (sb 67 (sb 82 (L k0) (L (k1 82)) (k2 94)) (sb 82 (L (k2 58)) (L (k2 58)) (k1 82)) (k1 46)) (sb 67 (sb 76 (L (k1 46)) (L (bb 81 (k1 58) (bb 78 (k1 82) (bb 68 (k1 34) (k1 106))))) (k2 106)) (sb 65 (L (bb 74 (k1 82) (bb 76 (k1 94) (k1 70)))) (L (bb 85 (bb 94 (k1 70) (bb 96 (k1 70) (k2 106))) (bb 81 (bb 94 (k1 46) (k2 70)) (bb 83 (bb 94 (k1 58) (k1 82)) k0)))) (bb 94 (bb 74 (k1 94) (bb 76 (k1 94) (bb 68 (k1 118) (k1 70)))) (bb 96 (bb 101 (k1 94) (bb 103 (k2 58) (k1 70))) (k1 70)))) (bb 94 (bb 81 (k1 82) (bb 74 (k1 46) (bb 76 (bb 97 (k1 106) (bb 98 (k1 106) (k1 46))) (bb 68 k0 (k1 46))))) (bb 96 (bb 101 (k1 118) (bb 103 (k1 70) (k1 70))) (bb 98 (bb 99 (k1 106) (bb 101 k0 (k2 106))) (bb 114 (bb 84 (k1 46) (bb 76 (k1 70) (k1 82))) k0))))) (bb 94 (bb 99 (k1 46) (bb 107 (bb 83 (k1 58) (bb 67 (k1 94) (bb 63 (k2 106) (bb 55 (k1 106) (k2 118))))) (bb 83 (k1 58) (bb 111 (k1 82) (k1 70))))) (bb 96 (bb 97 (k2 106) (bb 85 (k1 82) (bb 82 (k1 106) (k1 46)))) (bb 98 (bb 97 (k1 46) (bb 85 (k1 70) (bb 82 (k2 106) (k1 58)))) (bb 112 (bb 95 (k1 46) (bb 97 (k1 58) (bb 101 (k2 82) (bb 105 (k1 82) (k1 34))))) (bb 114 (bb 97 (k1 94) (k1 70)) k0)))))) (bb 94 (bb 96 (bb 97 (k1 58) (bb 103 (k1 58) (k1 94))) (bb 97 (bb 80 (k1 46) (k1 46)) (bb 98 (bb 99 (k2 106) (k1 106)) (bb 99 (k1 82) (bb 103 (k1 46) (bb 105 (k1 82) (k2 58))))))) (bb 96 (bb 97 (bb 103 (k1 46) (bb 105 (k2 118) (bb 107 (k1 46) (k2 118)))) (bb 85 (k1 46) (bb 103 (k1 46) (k1 82)))) (bb 98 (bb 97 (k1 46) (bb 85 (k1 70) (k1 70))) (bb 110 (bb 97 (bb 80 (bb 99 (k1 58) (k2 118)) (bb 68 (k1 46) (k1 46))) (bb 85 (k1 46) (bb 103 (bb 67 (k1 82) (k1 34)) (k1 82)))) (bb 112 (bb 95 (k1 46) (bb 97 (k1 46) (bb 103 (k1 70) (k1 70)))) (bb 114 (bb 97 (k1 46) (bb 85 (k1 106) (k1 70))) k0))))))) (bb 94 (bb 103 (k1 58) (bb 107 (bb 67 (k1 58) (bb 71 (k1 70) (bb 63 (k1 58) (bb 55 (k1 46) (k1 58))))) (bb 111 (bb 67 (k1 58) (bb 71 (k1 94) (k1 46))) (k1 70)))) (bb 96 (bb 97 (bb 103 (k2 58) (k1 58)) (bb 85 (k1 82) (bb 103 (bb 78 (k1 58) (bb 71 (k1 82) (k1 46))) (bb 82 (k1 94) (bb 109 (bb 95 (k1 70) (k1 58)) (bb 112 (bb 98 (k1 70) (bb 101 (k1 46) (k1 58))) (k1 58))))))) (bb 98 (bb 95 (bb 105 (k2 82) (bb 107 (k1 58) (k1 94))) (bb 107 (bb 81 (k1 58) (k1 46)) (bb 111 (bb 67 (k1 58) (k2 106)) (k1 70)))) (bb 108 (bb 95 (bb 85 (k1 58) (bb 103 (k1 46) (bb 109 (k1 70) (k1 106)))) (bb 101 (k1 58) (bb 103 (bb 85 (k1 58) (bb 71 (k1 94) (k1 46))) (bb 105 (k1 70) (k1 58))))) (bb 110 (bb 95 (k1 70) (bb 97 (bb 80 (k1 58) (k1 58)) (bb 101 (k2 106) (bb 103 (bb 80 (k2 58) (bb 84 (k1 58) (k1 70))) (bb 105 (k1 94) (bb 107 (bb 85 (k1 46) (bb 82 (k1 58) (bb 109 (k1 58) (k1 70)))) k0)))))) (bb 112 (bb 95 (bb 101 (k1 58) (bb 103 (k1 70) (bb 105 (k1 94) (bb 107 (k2 118) (k1 58))))) (bb 97 (bb 103 (k1 82) (k1 58)) (bb 101 (bb 103 (k1 58) (k1 46)) (bb 103 (bb 107 (k1 58) (bb 116 (k1 70) (bb 119 (k1 70) (k1 58)))) (bb 105 (k1 46) (bb 107 (bb 67 (k1 46) (bb 71 (k1 46) (bb 63 (k1 46) (bb 55 (k1 46) (k1 46))))) k0)))))) (bb 114 (bb 80 (bb 95 (k1 46) (k1 58)) (bb 84 (k1 106) (bb 76 (k1 58) (k1 70)))) k0))))))))
set_option maxHeartbeats 0 in
private theorem m180_t2c : Closed cfg180 (tf cfg180 m180_s2 75) :=
  (bb 94 (bb 96 (bb 101 (k1 106) (bb 103 (k1 46) (bb 105 (k1 46) (bb 107 (k2 34) (k1 82))))) (bb 80 (bb 98 (k1 58) (bb 99 (k1 82) (k2 106))) (bb 76 (bb 108 (k1 58) (bb 116 (k1 106) (bb 120 (k1 94) (k1 46)))) (bb 68 (bb 108 (k1 46) (k2 106)) (bb 72 (bb 108 (k2 106) (bb 112 (k1 106) (bb 120 (k1 106) (k1 34)))) (bb 60 (bb 108 (k1 82) (k1 46)) (k1 106))))))) (bb 96 (bb 85 (k1 58) (bb 82 (bb 74 (k2 106) (bb 69 (k2 94) (k1 46))) (bb 73 (k1 58) (bb 67 (k1 106) (k1 46))))) (bb 98 (bb 85 (k1 46) (bb 82 (k1 58) (bb 73 (k1 58) (bb 76 (k2 58) (k1 58))))) (bb 106 (bb 76 (bb 99 (k1 46) (bb 69 (k1 46) (k1 46))) (bb 68 (bb 85 (k1 58) (k1 46)) (bb 72 (bb 99 (k1 34) (k1 46)) (bb 56 (k1 58) (k1 58))))) (bb 108 (bb 95 (bb 103 (k1 58) (k1 46)) (bb 99 (bb 85 (k2 58) (bb 103 (k1 46) (k1 82))) (bb 101 (k1 58) (bb 103 (k1 58) (bb 105 (k1 82) (bb 107 (bb 85 (k1 46) (k1 82)) k0)))))) (bb 110 (bb 80 (k2 82) (bb 68 (k1 46) (bb 72 (k1 82) (k1 82)))) (bb 112 (bb 95 (bb 101 (k1 46) (bb 103 (k1 70) (k2 70))) (bb 101 (k1 46) (bb 103 (bb 80 (k1 46) (k1 70)) (bb 105 (k1 46) (bb 107 (bb 80 (k2 34) (bb 76 (k1 46) (k1 58))) k0))))) (bb 114 (bb 80 (k1 46) (k1 70)) k0))))))))
set_option maxHeartbeats 0 in
private theorem m180_t3 : Closed cfg180 (tf cfg180 m180_s0 77) :=
  (bb 94 (bb 82 (bb 96 (k1 58) (k1 58)) (bb 73 (k2 70) (bb 76 (bb 84 (k1 58) (k1 58)) (bb 67 (k1 58) (bb 70 (bb 81 (k1 46) (k1 34)) (bb 64 (bb 80 (k1 46) (bb 65 (k1 70) (bb 55 (k1 94) (k1 70)))) (bb 55 (bb 80 (k1 82) (k1 82)) (bb 58 (k1 58) (bb 52 (bb 62 (k2 70) (k1 70)) k0))))))))) (bb 97 (bb 96 (bb 103 (k1 58) (bb 104 (k1 58) (bb 105 k0 (bb 107 (k2 58) (k2 94))))) (bb 98 (k1 34) (bb 104 (bb 103 (k1 58) (bb 110 (k1 34) (bb 124 (k1 58) (k1 46)))) (bb 106 (k1 82) (bb 110 (bb 80 (k1 58) (k1 58)) (bb 112 (k1 46) (k1 70))))))) (bb 82 (bb 96 (bb 103 (k1 58) (k1 58)) (bb 98 (k1 58) (bb 106 (k1 94) (bb 108 (k2 58) (bb 110 (k1 70) (k1 70)))))) (bb 73 (bb 103 (bb 67 (k1 82) (bb 71 (k1 70) (bb 63 (k1 58) (bb 55 (k1 46) (k1 58))))) (bb 106 (k1 46) (bb 112 (k1 70) (k1 70)))) (bb 76 (bb 103 (k1 70) (bb 106 (bb 105 (k1 46) (bb 115 (k1 58) (k1 46))) (bb 112 (k1 70) (k1 94)))) (bb 67 (bb 103 (bb 96 (k1 70) (bb 84 (k1 58) (bb 64 (k1 58) (k1 70)))) (bb 106 (bb 84 (k1 46) (bb 64 (k1 46) (k1 58))) (k1 34))) (bb 70 (bb 103 (bb 75 (k1 34) (k1 46)) (bb 106 (k1 58) (k1 46))) (bb 64 (bb 103 (bb 96 (k1 58) (bb 104 (k2 58) (bb 106 (k1 82) (bb 110 (k1 106) (k1 94))))) (k1 46)) k0))))))))
private theorem m180_root : SClosed cfg180 m180_P0 m180_s0 :=
  sb 77 m180_t1 (sb 75 m180_t2a m180_t2b m180_t2c) m180_t3

theorem result180 : ∀ c : Nat → Bool, c 86 = true → c 93 = true →
    (∀ q, 86 < q → q < 93 → c q = false) → Goal 180 c := by
  intro c h86 h93 hgap
  by_contra hn
  refine m180_root ?_ ?_ c hn ⟨h86, h93, hgap⟩
  · intro c' ⟨h1, h2, h3⟩
    exact ⟨h2, h1, fun q l u => h3 (179 - q) (by omega) (by omega)⟩
  · intro c' hn' ⟨h1, h2, h3⟩
    apply clearFits
    · apply paintFits hn' _ _ (initialFits init180 c')
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨by decide, ‹_›⟩
    · intro p hp ⟨_, hc⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Bool.false_ne_true ((h3 _ (by decide) (by decide)).symm.trans hc)

end OMA.Middle


theorem OMA.solution : OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1.H3 := by
  intro c p hp h91 hp_red hgap
  rcases hp with rfl | rfl
  · obtain ⟨b, a, d, hd, hlt, hap⟩ :=
      OMA.Middle.result181 (fun q => c (4 + q)) h91 hp_red
        (fun q h1 h2 => hgap (4 + q) (by omega) (by omega))
    exact ⟨b, 4 + a, d, hd, by omega, fun t ht => by simpa only [Nat.add_assoc] using hap t ht⟩
  · obtain ⟨b, a, d, hd, hlt, hap⟩ :=
      OMA.Middle.result180 (fun q => c (5 + q)) h91 hp_red
        (fun q h1 h2 => hgap (5 + q) (by omega) (by omega))
    exact ⟨b, 5 + a, d, hd, by omega, fun t ht => by simpa only [Nat.add_assoc] using hap t ht⟩
