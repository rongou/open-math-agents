import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H2_R2
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Squarefree

namespace OMA
namespace K
noncomputable section
def sq {α : Type} (n : ℕ) (k : ℕ → α) : α := Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (Nat.add m 1)) n
def cd {α : Type} (b : Bool) (t f : α) : α := Bool.rec (motive := fun _ => α) f t b
def PR : ℕ := 9915113263333105978094003707083907609946720406779887989718283986023400939730572457472203425908688426356795482341028283457864401656886258444303603246523349790548055851045476088996453294946299122881236576983320409435709471118287855585980930313102474383041904682752082598424331589373289880881751645143455405851632340915273426835295957436203071001965547221749646415189666612293456786317496621684499030115326123499386523294656889329857820769041534310341863682346969241226100059276309822740431533623225079053494348857183128152371088083143457841745737736368552296012227583004847915384683812720593773608656759254969537320661246618548948782932133458467680800437327766111026060298502489325786736730592550035638189004926804384366887817612356848444500493212418913093672244580967098392423314522311072376093833277769179036809583760501849793224808358295680573940541151250238346023562905293330821041378758997087835668540885115164440743541929472963175020811106921914725169345050041319791768867992130572874706096291763182017265256765423473065873476907269307156612314995417462742519127920405057935083378633657450248645774884434259641985779552753839121007392728056297852198374266872617659969387836164719220308387344215494113358147469783319370735207654415270874261993956843764546289395348334520984776765052341662701046844117214288146596866599400218892120733915340520084599509500772286685168139778864314323578732103967585451649477420145956749602983094496869796885650000734390192480696745358861844102992276919646690664811198270470680288256565367616970024153717870604557646117910875201000877103706051860241630990305667132642499351387031038404196536269716921025285488131821488966394946474096036122563092538984322662199286874600822292227235340936450541227865435102539139173659425261538759553843401274720927508118746421263885996867474390309515855761245030388415210380862121172883201898540723432156029036862796876764364693725013532068035578350286220079333143870401629551740504570199496865521090277202020707619364575643906339900386146192047744699815267272101096463124882067261965447972013662355772835671075320256096056373887044566775180634255853170902636314512608793007589927661340758687723055038572411034148165608476525597563354040090095551402888413008040033873605178728553808238480621225873284019426007783458255001142031177360141529222126362025041868939578424963513415172848062015367180872995501476982762799373152501981106109672169897657216664380863620563016070852896509367966242660575314995331484077741553167960032077868534948688149115284058941366355068222332755708479731510692009138163970973539107479332818747652804500703314505638933287246983914886081460670283499447802874122824519880938174892634837867696532271382003073624092028047756955947987454866409313982631933361728709214036152573801356566090283815622152843826342416587591604409198609807010707841237697982857695495166991627884722544750902380681421354268543947622409593382138898332663449790982207305424501194373912698826433622556043375933096950211191870700743646630469244753006820882136185896282779410295853458495201825254564106304182036951335898927386829892949697710339838243462841708027099865738323577374820158693530337390667843280828378460374707316606709958481901159639456831552065160515210063498483612019956023611142741361896796926019504305385451673173566423005891965877955373455101491862687880365254742946873598482623409595173156028997241548187762356864895781712342912066893247082917011302432668092954179972535436873824142219916073514073557311074396812827935561713632181423405048109762213550479457053889441997949922040114395291908048391935908655342379125350948053127826351865303745313013044748445434634044177429761596874632700932240222673709083742441163334862881814787683225995815446728890228535687241766448652633687152268944907728365703641037599566900937589448979120616729011423702890103656497527920902787606430044366758341333540464807886536228238800411622545188684571367449528690808514782128782751937058349408736374161416738774217626856335367481466454075659453455562394120251887184058916097321182460082614630838508447975383360238959655727462391945588643232475898254641946438361014136619559129888934311941472938527438425102185387945058851392298550741972484002923097313439101352237692704292885713878324702669549015833809919307096246861236194606255754518521744785
def PS : ℕ := 33426748355
def EX : ℕ := 19987409052073779464053377749811031122553874846591238034565543590284872126253214504887223668814804818637943699989875836547096606815686890544653733460792307586340201618873045877157671910095444326045606797828670488519845539671176075325277680243654854057902708731002829562217470678553219514393608977696433825792926919105091831280960778782312106054114855249112718980033693364701980578534497016058715360759131491146674762136653773998203925498909632402383721025895264337955097347252923403655703823628580390780203770623910444456947801444095270603177115829039077502081317167588130444788368973895091921763072102207517457129384044411525870349502740827474022045817814674189337573783679217917111900198169093431669322786044010272478177475744633990871466149815306050272384647386309952221245198145286660792080766846959243231013757464526220632762602812022454655397139315583577255051645259493490667115864579446899404830623082518736803733655169864354412157425492845287326311750138176266901429222517749097899675927289420533615359763861119613506821198244077572863434851955496371304183487841853290590493947658363063968579585934306782418499657409591350401067017583722051570477083919024137642461535480896671232686035155593432695828244968817940455686318379976974647142743088282502857220701155363783014106185910740140100850571048733081351169107006753852570432693038462393880692031096466839382373309590051118628314525095464294099694341567867993085094217784167597453200245842036508002412118193902855818327518445517888877236875320748731318852063630520233129334444033606091256050977979908469176217250187624869363238876561073990954352434182053505340202952657362659930190393002359774195482950036156843902381485020908495250575667801061662197980506266657546872404074179841695053457777311305665657662930414630646575250621515685470437105807376222868560406498710137532073562755232808122867011366485077025916811457310191126754138141016129784925757802234851854379118939639610156862349839138726669888359350490005222999719165710499911286904474368759289698348585349252093104271727183824227163050613727224383420177144364242652472759906731239176758695301118435701547691143717536443398661142682141312393140015675685065426588756544696467665979158886689301495471519401109642371637147135335388682998306086126906940598369557452296840721382458632415616832280275479053743830014740542681649650676675798337167295257491257369312304726388464303986062397735332133710664103041914587270197019475783264265250315557514490234108378189951634893452306465578831744023043065137121219763711587416048200088499044666275245073
def L : ℕ := 1237940039285380274899124224
def rough (q : ℕ) : Bool :=
  cd (Nat.blt q 10000) (cd (Nat.ble q 31) (Nat.ble 1 (Nat.mod q 5)) (Nat.beq (Nat.gcd q PS) 1)) (Nat.beq (Nat.gcd q PR) 1)
def cpos (q : ℕ) : Bool :=
  sq (Nat.gcd q EX) fun g => cd (Nat.ble g 1) false (Nat.blt g q)
def cc (q b : ℕ) : ℕ :=
  cd (Nat.beq (Nat.mod q 3) 2) (Nat.add (Nat.add (Nat.div L q) (Nat.div L (Nat.sub (Nat.mul 2 q) 1))) 2)
    (cd (rough (Nat.sub (Nat.mul 2 q) 1)) (Nat.add (Nat.div (Nat.mul 2 L) (Nat.sub q 1)) 1)
      (cd (Nat.beq b 0) (Nat.add (Nat.add (Nat.div L q) (Nat.div L (Nat.sub (Nat.mul 4 q) 1))) 2)
        (Nat.add (Nat.add (Nat.div L q) (Nat.div L (Nat.sub (Nat.mul 3 q) 1))) 2)))
inductive It : Type where
  | nil : It
  | cons (q c : ℕ) (t : It) : It
inductive Gs : Type where
  | nil (m t : It) : Gs
  | cons (g : It) (t : Gs) : Gs
inductive Ls : Type where
  | nil : Ls
  | cons (q : ℕ) (t : Ls) : Ls

/-- collect prime-like numbers v*st^i - 1 with v*st^i ≤ H -/
def inner (H b st : ℕ) (fuel : ℕ) : ℕ → It → (It → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℕ → It → (It → Bool) → Bool) (fun _ _ _ => false)
    (fun _ ih v acc k =>
      cd (Nat.ble v H)
        (cd (rough (Nat.sub v 1))
          (sq (Nat.sub v 1) fun q => sq (cc q b) fun c => sq (Nat.mul v st) fun v' => ih v' (It.cons q c acc) k)
          (sq (Nat.mul v st) fun v' => ih v' acc k))
        (k acc)) fuel
def k0 (X1 w : ℕ) : ℕ := Nat.add (Nat.log2 (Nat.div X1 w)) 1
def g0 (X1 H b w : ℕ) (acc : It) (k : It → Bool) : Bool :=
  sq (k0 X1 w) fun s =>
  sq (Nat.mul w (Nat.pow 2 (Nat.add s (Nat.mod (Nat.add s (Nat.mod w 3)) 2)))) fun v =>
    inner H b 4 64 v acc k
def g3 (X1 H b : ℕ) (j : ℕ) : ℕ → It → (It → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℕ → It → (It → Bool) → Bool) (fun _ acc k => k acc)
    (fun _ ih w acc k =>
      sq (Nat.mul w 3) fun w' =>
        sq (Nat.mul w' (Nat.pow 2 (k0 X1 w'))) fun v =>
          inner H b 2 128 v acc (fun acc' => ih w' acc' k)) j
def tok (X1 H b u : ℕ) (A : Ls) : Ls → It → (Ls → It → Bool) → Bool :=
  Ls.rec (motive := fun _ => Ls → It → (Ls → It → Bool) → Bool) (fun N acc k => k N acc)
    (fun a _ ih N acc k =>
      sq (Nat.mul a u) fun p =>
        cd (Nat.ble (Nat.mul 2 p) H)
          (g0 X1 H b p acc fun acc1 => g3 X1 H b b p acc1 fun acc2 => ih (Ls.cons p N) acc2 k)
          (ih N acc k)) A
def toks (X1 H b : ℕ) (U : Ls) : Ls → Gs → (Gs → Bool) → Bool :=
  Ls.rec (motive := fun _ => Ls → Gs → (Gs → Bool) → Bool) (fun _ G k => k G)
    (fun u _ ih A G k => tok X1 H b u A A It.nil fun N g => ih N (Gs.cons g G) k) U
def scan (y : ℕ) (l : It) : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  It.rec (motive := fun _ => ℕ → ℕ → (ℕ → ℕ → Bool) → Bool) (fun mx mn k => k mx mn)
    (fun q c _ ih mx mn k =>
      cd (Nat.ble q y) (ih mx mn k)
        (sq (cd (Nat.ble c mx) mx c) fun mx' => sq (cd (Nat.ble q mn) q mn) fun mn' => ih mx' mn' k)) l
def scanS (y : ℕ) (l : It) : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  It.rec (motive := fun _ => ℕ → ℕ → (ℕ → ℕ → Bool) → Bool) (fun s mn k => k s mn)
    (fun q c _ ih s mn k =>
      cd (Nat.ble q y) (ih s mn k)
        (sq (Nat.add s c) fun s' => sq (cd (Nat.ble q mn) q mn) fun mn' => ih s' mn' k)) l
def tot (y fl b : ℕ) (G : Gs) : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  Gs.rec (motive := fun _ => ℕ → ℕ → (ℕ → ℕ → Bool) → Bool)
    (fun m t s mn k => scanS y m 0 mn fun s1 mn1 => scan y t fl mn1 fun mx mn2 =>
      sq (Nat.add (Nat.add s (Nat.add s1 (Nat.mul 2 fl))) (Nat.mul b mx)) fun s' => k s' mn2)
    (fun g _ ih s mn k => scan y g fl mn fun mx mn1 => sq (Nat.add s mx) fun s' => ih s' mn1 k) G
def mem (q : ℕ) (l : Ls) : Bool :=
  Ls.rec (motive := fun _ => Bool) false (fun a _ ih => cd (Nat.beq a q) true ih) l
def bads : Ls := Ls.nil
def br (bad : Ls) (hi fl b num den : ℕ) (G : Gs) (child : ℕ → Bool) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih y => tot y fl b G 0 (Nat.add hi 1) fun s mn =>
      cd (Nat.blt (Nat.mul den (Nat.add L 1)) (Nat.mul num (Nat.sub L s))) true
        (cd (Nat.ble mn hi)
          (cd (cd (Nat.ble mn 1000) (mem mn bad) (cpos mn)) (ih mn) (cd (child mn) (ih mn) false))
          false)) fuel
def filt (q1 : ℕ) (U : Ls) : Ls → (Ls → Bool) → Bool :=
  Ls.rec (motive := fun _ => Ls → (Ls → Bool) → Bool) (fun acc k => k acc)
    (fun u _ ih acc k => cd (Nat.beq (Nat.mod q1 u) 0) (ih acc k) (ih (Ls.cons u acc) k)) U
def len (U : Ls) : ℕ := Ls.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.add ih 1) U
def d3 (fuel : ℕ) : ℕ → ℕ → (ℕ → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → (ℕ → Bool) → Bool) (fun _ b k => k b)
    (fun _ ih n b k => cd (Nat.beq (Nat.mod n 3) 0) (sq (Nat.div n 3) fun n' => sq (Nat.sub b 1) fun b' => ih n' b' k) (k b)) fuel
def rev (U : Ls) : Ls → (Ls → Bool) → Bool :=
  Ls.rec (motive := fun _ => Ls → (Ls → Bool) → Bool) (fun acc k => k acc)
    (fun u _ ih acc k => ih (Ls.cons u acc) k) U
def node (bad : Ls) (base : Ls → ℕ → ℕ → ℕ → ℕ → Bool) (fuel : ℕ) : Ls → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => Ls → ℕ → ℕ → ℕ → ℕ → Bool) base
    (fun _ ih U b X num den =>
      cd (base U b X num den) true (cd (Nat.ble num den) true
        (sq (Nat.add X (Nat.div (Nat.mul (Nat.mul 8 (Nat.add (Nat.mul 2 (Nat.add (len U) b)) 4)) den) (Nat.sub num den))) fun hi =>
         sq (Nat.add (Nat.div (Nat.mul 2 L) hi) 1) fun fl =>
         sq (Nat.add X 1) fun X1 => sq (Nat.add hi 1) fun H =>
         g0 X1 H b 1 It.nil fun m => g3 X1 H b b 1 It.nil fun t =>
         toks X1 H b U (Ls.cons 1 Ls.nil) (Gs.nil m t) fun G =>
         br bad hi fl b num den G (fun q =>
            sq (Nat.mul num q) fun num' => sq (Nat.mul den (Nat.add q 1)) fun den' =>
            d3 b (Nat.add q 1) b fun b' =>
            filt (Nat.add q 1) U Ls.nil fun U' => rev (Ls.cons q U') Ls.nil fun U'' => ih U'' b' q num' den') 400 X))) fuel

end

theorem sq_eq {α : Type} (n : ℕ) (k : ℕ → α) : sq n k = k n := by cases n <;> rfl
theorem cd_eq {α : Type} (b : Bool) (t f : α) : cd b t f = if b = true then t else f := by
  cases b <;> rfl

theorem nadd (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
theorem nmod (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem npow (a b : ℕ) : Nat.pow a b = a ^ b := rfl

def hasI : It → ℕ → ℕ → Prop
  | .nil, _, _ => False
  | .cons q c t, a, d => (a = q ∧ d = c) ∨ hasI t a d
def memL : Ls → ℕ → Prop
  | .nil, _ => False
  | .cons q t, a => a = q ∨ memL t a

theorem inner_step (H b st n v : ℕ) (acc : It) (k : It → Bool) :
    inner H b st (n+1) v acc k =
      if v ≤ H then (if rough (v-1) = true then inner H b st n (v*st) (It.cons (v-1) (cc (v-1) b) acc) k
        else inner H b st n (v*st) acc k) else k acc := by
  have h : inner H b st (n+1) v acc k = cd (Nat.ble v H)
        (cd (rough (Nat.sub v 1))
          (sq (Nat.sub v 1) fun q => sq (cc q b) fun c => sq (Nat.mul v st) fun v' => inner H b st n v' (It.cons q c acc) k)
          (sq (Nat.mul v st) fun v' => inner H b st n v' acc k))
        (k acc) := rfl
  rw [h]
  simp only [cd_eq, sq_eq, Nat.ble_eq, nsub, nmul]

theorem inner_spec (H b st : ℕ) (hst : 1 ≤ st) : ∀ (n v : ℕ) (acc : It) (k : It → Bool),
    inner H b st n v acc k = true → ∃ acc', k acc' = true ∧ (∀ q c, hasI acc q c → hasI acc' q c) ∧
      ∀ i, v * st ^ i ≤ H → rough (v * st ^ i - 1) = true →
        hasI acc' (v * st ^ i - 1) (cc (v * st ^ i - 1) b) := by
  intro n
  induction n with
  | zero => intro v acc k h; exact absurd h (by change ¬ (false = true); decide)
  | succ n ih =>
    intro v acc k h
    rw [inner_step] at h
    split_ifs at h with h1 h2
    · obtain ⟨acc', ha, hs, hi⟩ := ih _ _ _ h
      refine ⟨acc', ha, fun q c hq => hs q c (Or.inr hq), ?_⟩
      intro i hle hr
      cases i with
      | zero => simpa using hs (v-1) (cc (v-1) b) (Or.inl ⟨rfl, rfl⟩)
      | succ i =>
        have e : v * st ^ (i+1) = v * st * st ^ i := by ring
        rw [e] at hle hr ⊢
        exact hi i hle hr
    · obtain ⟨acc', ha, hs, hi⟩ := ih _ _ _ h
      refine ⟨acc', ha, hs, ?_⟩
      intro i hle hr
      cases i with
      | zero => simp at hr; exact absurd hr h2
      | succ i =>
        have e : v * st ^ (i+1) = v * st * st ^ i := by ring
        rw [e] at hle hr ⊢
        exact hi i hle hr
    · refine ⟨acc, h, fun _ _ h => h, ?_⟩
      intro i hle _
      have : 1 ≤ st ^ i := Nat.one_le_pow _ _ hst
      exact absurd (le_trans (Nat.le_mul_of_pos_right v this) hle) h1

theorem k0_le {X1 w e : ℕ} (he : 1 ≤ e) (h : X1 < 2 ^ e * w) : k0 X1 w ≤ e := by
  change Nat.log2 (X1 / w) + 1 ≤ e
  by_contra hlt
  have hle : e ≤ Nat.log2 (X1 / w) := by omega
  have hne : X1 / w ≠ 0 := by
    intro h0; rw [h0] at hle; have : Nat.log2 0 = 0 := by decide
    omega
  have h1 : 2 ^ Nat.log2 (X1 / w) ≤ X1 / w := Nat.log2_self_le hne
  have h2 : 2 ^ e ≤ X1 / w := le_trans (Nat.pow_le_pow_right (by norm_num) hle) h1
  have h3 := Nat.mul_le_mul_right w h2
  have h4 := Nat.div_mul_le_self X1 w
  omega

theorem pow2mod3 (e : ℕ) : 2 ^ e % 3 = if e % 2 = 0 then 1 else 2 := by
  induction e with
  | zero => rfl
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]; split_ifs <;> first | rfl | omega

theorem g0_spec {X1 H b w : ℕ} {acc : It} {k : It → Bool} (h : g0 X1 H b w acc k = true) :
    ∃ acc', k acc' = true ∧ (∀ q c, hasI acc q c → hasI acc' q c) ∧
      ∀ e, 1 ≤ e → w % 3 ≠ 0 → X1 < 2 ^ e * w → 2 ^ e * w ≤ H → rough (2 ^ e * w - 1) = true →
        ¬ 3 ∣ 2 ^ e * w - 1 → hasI acc' (2 ^ e * w - 1) (cc (2 ^ e * w - 1) b) := by
  simp only [g0, sq_eq, nadd, nmul, nmod, npow] at h
  obtain ⟨acc', ha, hs, hi⟩ := inner_spec H b 4 (by norm_num) _ _ _ _ h
  refine ⟨acc', ha, hs, ?_⟩
  intro e he hw hX hH hr h3
  have hk := k0_le he hX
  set s := k0 X1 w with hsdef
  have hmod : (2 ^ e * w) % 3 ≠ 1 := by omega
  rw [Nat.mul_mod, pow2mod3] at hmod
  have hst : ∃ i, e = s + (s + w % 3) % 2 + 2 * i := by
    have hw3 : w % 3 = 1 ∨ w % 3 = 2 := by omega
    rcases hw3 with h1 | h1 <;> rw [h1] at hmod ⊢ <;> split_ifs at hmod with h2
    · simp at hmod
    · exact ⟨(e - (s + (s + 1) % 2)) / 2, by omega⟩
    · exact ⟨(e - (s + (s + 2) % 2)) / 2, by omega⟩
    · simp at hmod
  obtain ⟨i, hei⟩ := hst
  have e1 : 2 ^ e * w = w * 2 ^ (s + (s + w % 3) % 2) * 4 ^ i := by
    rw [hei, pow_add, pow_mul]; norm_num; ring
  rw [e1] at hH hr ⊢
  exact hi i hH hr

theorem g3_step (X1 H b n w : ℕ) (acc : It) (k : It → Bool) :
    g3 X1 H b (n+1) w acc k =
      inner H b 2 128 (w * 3 * 2 ^ (k0 X1 (w*3))) acc (fun acc' => g3 X1 H b n (w*3) acc' k) := by
  have h : g3 X1 H b (n+1) w acc k = sq (Nat.mul w 3) fun w' =>
        sq (Nat.mul w' (Nat.pow 2 (k0 X1 w'))) fun v =>
          inner H b 2 128 v acc (fun acc' => g3 X1 H b n w' acc' k) := rfl
  rw [h]
  simp only [sq_eq, nmul, npow]

theorem g3_spec (X1 H b : ℕ) : ∀ (n w : ℕ) (acc : It) (k : It → Bool), g3 X1 H b n w acc k = true →
    ∃ acc', k acc' = true ∧ (∀ q c, hasI acc q c → hasI acc' q c) ∧
      ∀ e j, 1 ≤ e → 1 ≤ j → j ≤ n → X1 < 2 ^ e * (3 ^ j * w) → 2 ^ e * (3 ^ j * w) ≤ H →
        rough (2 ^ e * (3 ^ j * w) - 1) = true →
        hasI acc' (2 ^ e * (3 ^ j * w) - 1) (cc (2 ^ e * (3 ^ j * w) - 1) b) := by
  intro n
  induction n with
  | zero => intro w acc k h; exact ⟨acc, h, fun _ _ h => h, fun e j _ _ _ => by omega⟩
  | succ n ih =>
    intro w acc k h
    rw [g3_step] at h
    obtain ⟨acc1, h1, hs1, hi1⟩ := inner_spec H b 2 (by norm_num) _ _ _ _ h
    obtain ⟨acc2, h2, hs2, hi2⟩ := ih _ _ _ h1
    refine ⟨acc2, h2, fun q c hq => hs2 q c (hs1 q c hq), ?_⟩
    intro e j he hj1 hjn hX hH hr
    by_cases hj : j = 1
    · subst hj
      have e0 : 3 ^ 1 * w = w * 3 := by ring
      rw [e0] at hX hH hr ⊢
      have hk := k0_le he hX
      have e1 : 2 ^ e * (w * 3) = w * 3 * 2 ^ (k0 X1 (w*3)) * 2 ^ (e - k0 X1 (w*3)) := by
        rw [mul_assoc (w*3), ← pow_add, Nat.add_sub_cancel' hk]; ring
      rw [e1] at hH hr ⊢
      exact hs2 _ _ (hi1 _ hH hr)
    · have e0 : 3 ^ j * w = 3 ^ (j-1) * (w * 3) := by
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      rw [e0] at hX hH hr ⊢
      exact hi2 e (j-1) he (by omega) (by omega) hX hH hr

def Cov (X1 H b p : ℕ) (l : It) : Prop := ∀ e j, 1 ≤ e → j ≤ b → p % 3 ≠ 0 →
  X1 < 2 ^ e * (3 ^ j * p) → 2 ^ e * (3 ^ j * p) ≤ H → rough (2 ^ e * (3 ^ j * p) - 1) = true →
  ¬ 3 ∣ 2 ^ e * (3 ^ j * p) - 1 →
  hasI l (2 ^ e * (3 ^ j * p) - 1) (cc (2 ^ e * (3 ^ j * p) - 1) b)

theorem Cov.mono {X1 H b p : ℕ} {l l' : It} (h : Cov X1 H b p l)
    (hs : ∀ q c, hasI l q c → hasI l' q c) : Cov X1 H b p l' :=
  fun e j a1 a2 a3 a4 a5 a6 a7 => hs _ _ (h e j a1 a2 a3 a4 a5 a6 a7)

theorem tok_spec (X1 H b u : ℕ) (A : Ls) : ∀ (N : Ls) (acc : It) (k : Ls → It → Bool),
    tok X1 H b u A N acc k = true → ∃ N' acc', k N' acc' = true ∧ (∀ x, memL N x → memL N' x) ∧
      (∀ q c, hasI acc q c → hasI acc' q c) ∧
      ∀ a, memL A a → 2 * (a * u) ≤ H → memL N' (a * u) ∧ Cov X1 H b (a * u) acc' := by
  induction A with
  | nil => intro N acc k h; exact ⟨N, acc, h, fun _ h => h, fun _ _ h => h, fun a ha => ha.elim⟩
  | cons a t ih =>
    intro N acc k h
    have h' : sq (Nat.mul a u) (fun p => cd (Nat.ble (Nat.mul 2 p) H)
        (g0 X1 H b p acc fun acc1 => g3 X1 H b b p acc1 fun acc2 => tok X1 H b u t (Ls.cons p N) acc2 k)
        (tok X1 H b u t N acc k)) = true := h
    simp only [sq_eq, cd_eq, Nat.ble_eq, nmul] at h'
    split_ifs at h' with hp
    · obtain ⟨acc1, h1, s1, i1⟩ := g0_spec h'
      obtain ⟨acc2, h2, s2, i2⟩ := g3_spec _ _ _ _ _ _ _ h1
      obtain ⟨N', acc', hk, hN, hacc, hA⟩ := ih _ _ _ h2
      refine ⟨N', acc', hk, fun x hx => hN x (Or.inr hx),
        fun q c hq => hacc q c (s2 q c (s1 q c hq)), ?_⟩
      intro x hx hle
      rcases hx with rfl | hx
      · refine ⟨hN _ (Or.inl rfl), ?_⟩
        intro e j he hj hp3 hX hH hr h3
        rcases Nat.eq_zero_or_pos j with rfl | hjp
        · simp only [pow_zero, one_mul] at hX hH hr h3 ⊢
          exact hacc _ _ (s2 _ _ (i1 e he hp3 hX hH hr h3))
        · exact hacc _ _ (i2 e j he hjp hj hX hH hr)
      · exact hA x hx hle
    · obtain ⟨N', acc', hk, hN, hacc, hA⟩ := ih _ _ _ h'
      refine ⟨N', acc', hk, hN, hacc, ?_⟩
      intro x hx hle
      rcases hx with rfl | hx
      · exact absurd hle hp
      · exact hA x hx hle

def Qs (D : List ℕ) (s : ℕ) : Prop := Squarefree s ∧ ∀ r, r.Prime → r ∣ s → r ∈ D

def Base (X1 H b : ℕ) (m t : It) : Prop :=
  (∀ e, 1 ≤ e → X1 < 2 ^ e * 1 → 2 ^ e * 1 ≤ H → rough (2 ^ e * 1 - 1) = true → ¬ 3 ∣ 2 ^ e * 1 - 1 →
    hasI m (2 ^ e * 1 - 1) (cc (2 ^ e * 1 - 1) b)) ∧
  (∀ e j, 1 ≤ e → 1 ≤ j → j ≤ b → X1 < 2 ^ e * (3 ^ j * 1) → 2 ^ e * (3 ^ j * 1) ≤ H →
    rough (2 ^ e * (3 ^ j * 1) - 1) = true →
    hasI t (2 ^ e * (3 ^ j * 1) - 1) (cc (2 ^ e * (3 ^ j * 1) - 1) b))

def GP (X1 H b : ℕ) : List ℕ → Gs → Prop
  | [], .nil m t => Base X1 H b m t
  | u :: D, .cons g G => (∀ s, Qs D s → 2 * (s * u) ≤ H → Cov X1 H b (s * u) g) ∧ GP X1 H b D G
  | [], .cons _ _ => False
  | _ :: _, .nil _ _ => False

theorem toks_spec (X1 H b : ℕ) (U : Ls) : ∀ (D : List ℕ) (A : Ls) (G : Gs) (k : Gs → Bool),
    (∀ u, memL U u → u.Prime) → (∀ u ∈ D, u.Prime) →
    GP X1 H b D G → (∀ s, Qs D s → 2 * s ≤ H → memL A s) → toks X1 H b U A G k = true →
    ∃ D' G', k G' = true ∧ GP X1 H b D' G' ∧ (∀ x, x ∈ D' ↔ memL U x ∨ x ∈ D) := by
  induction U with
  | nil => intro D A G k _ _ hG _ h; exact ⟨D, G, h, hG, fun x => by simp [memL]⟩
  | cons u t ih =>
    intro D A G k hU hD hG hA h
    have h' : tok X1 H b u A A It.nil (fun N g => toks X1 H b t N (Gs.cons g G) k) = true := h
    obtain ⟨N', acc', hk, hN, -, hT⟩ := tok_spec _ _ _ _ _ _ _ _ h'
    have hu : u.Prime := hU u (Or.inl rfl)
    obtain ⟨D', G', hk', hG', hD'⟩ := ih (u :: D) N' (Gs.cons acc' G) k
      (fun x hx => hU x (Or.inr hx))
      (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exacts [hu, hD x hx])
      ⟨fun s hs hle => (hT s (hA s hs (le_trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right s hu.pos)) hle)) hle).2, hG⟩
      (by
        intro s hs hle
        by_cases hus : u ∣ s
        · obtain ⟨s', rfl⟩ := hus
          have hq : Qs D s' := by
            refine ⟨hs.1.squarefree_of_dvd (Dvd.intro_left u rfl), fun r hr hrs => ?_⟩
            rcases List.mem_cons.mp (hs.2 r hr (Dvd.dvd.mul_left hrs u)) with rfl | hm
            · exfalso
              have := hs.1 r (mul_dvd_mul_left r hrs)
              exact hr.one_lt.ne' (Nat.isUnit_iff.mp this)
            · exact hm
          rw [mul_comm]
          rw [mul_comm u] at hle
          exact (hT s' (hA s' hq (le_trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right s' hu.pos)) hle)) hle).1
        · refine hN s (hA s ⟨hs.1, fun r hr hrs => ?_⟩ hle)
          rcases List.mem_cons.mp (hs.2 r hr hrs) with rfl | hm
          · exact absurd hrs hus
          · exact hm) hk
    refine ⟨D', G', hk', hG', fun x => ?_⟩
    rw [hD', List.mem_cons]
    simp only [memL]; tauto

theorem scan_spec (y : ℕ) (l : It) : ∀ (mx mn : ℕ) (k : ℕ → ℕ → Bool), scan y l mx mn k = true →
    ∃ mx' mn', k mx' mn' = true ∧ mx ≤ mx' ∧ mn' ≤ mn ∧ ∀ q c, hasI l q c → y < q → c ≤ mx' ∧ mn' ≤ q := by
  induction l with
  | nil => intro mx mn k h; exact ⟨mx, mn, h, le_rfl, le_rfl, fun _ _ h => h.elim⟩
  | cons q c t ih =>
    intro mx mn k h
    have h' : cd (Nat.ble q y) (scan y t mx mn k) (sq (cd (Nat.ble c mx) mx c) fun mx' =>
      sq (cd (Nat.ble q mn) q mn) fun mn' => scan y t mx' mn' k) = true := h
    simp only [sq_eq, cd_eq, Nat.ble_eq] at h'
    by_cases h1 : q ≤ y
    · rw [if_pos h1] at h'
      obtain ⟨mx', mn', hk, a, b, hc⟩ := ih _ _ _ h'
      refine ⟨mx', mn', hk, a, b, fun q' c' hq hy => ?_⟩
      rcases hq with ⟨rfl, rfl⟩ | hq
      · omega
      · exact hc _ _ hq hy
    · rw [if_neg h1] at h'
      obtain ⟨mx', mn', hk, a, b, hc⟩ := ih _ _ _ h'
      have a1 : mx ≤ mx' ∧ c ≤ mx' := by split_ifs at a <;> omega
      have b1 : mn' ≤ mn ∧ mn' ≤ q := by split_ifs at b <;> omega
      refine ⟨mx', mn', hk, a1.1, b1.1, fun q' c' hq hy => ?_⟩
      rcases hq with ⟨rfl, rfl⟩ | hq
      · exact ⟨a1.2, b1.2⟩
      · exact hc _ _ hq hy

theorem scanS_spec (y : ℕ) (l : It) : ∀ (s mn : ℕ) (k : ℕ → ℕ → Bool), scanS y l s mn k = true →
    ∃ s' mn', k s' mn' = true ∧ mn' ≤ mn ∧ (∀ q c, hasI l q c → y < q → mn' ≤ q) ∧
      ∀ (M : Finset ℕ) (f : ℕ → ℕ), (∀ q ∈ M, hasI l q (f q) ∧ y < q) → s + ∑ q ∈ M, f q ≤ s' := by
  induction l with
  | nil =>
    intro s mn k h
    refine ⟨s, mn, h, le_rfl, fun _ _ h => h.elim, fun M f hM => ?_⟩
    have : M = ∅ := Finset.eq_empty_of_forall_notMem fun q hq => (hM q hq).1.elim
    simp [this]
  | cons q c t ih =>
    intro s mn k h
    have h' : cd (Nat.ble q y) (scanS y t s mn k) (sq (Nat.add s c) fun s' =>
      sq (cd (Nat.ble q mn) q mn) fun mn' => scanS y t s' mn' k) = true := h
    simp only [sq_eq, cd_eq, Nat.ble_eq, nadd] at h'
    by_cases h1 : q ≤ y
    · rw [if_pos h1] at h'
      obtain ⟨s', mn', hk, b, hc, hM⟩ := ih _ _ _ h'
      refine ⟨s', mn', hk, b, fun q' c' hq hy => ?_, fun M f hf => hM M f fun x hx => ?_⟩
      · rcases hq with ⟨rfl, rfl⟩ | hq
        · omega
        · exact hc _ _ hq hy
      · obtain ⟨hq, hy⟩ := hf x hx
        rcases hq with ⟨rfl, _⟩ | hq
        · omega
        · exact ⟨hq, hy⟩
    · rw [if_neg h1] at h'
      obtain ⟨s', mn', hk, b, hc, hM⟩ := ih _ _ _ h'
      have b1 : mn' ≤ mn ∧ mn' ≤ q := by split_ifs at b <;> omega
      refine ⟨s', mn', hk, b1.1, fun q' c' hq hy => ?_, fun M f hf => ?_⟩
      · rcases hq with ⟨rfl, rfl⟩ | hq
        · exact b1.2
        · exact hc _ _ hq hy
      · by_cases hqM : q ∈ M ∧ f q = c
        · have h2 := hM (M.erase q) f fun x hx => by
            obtain ⟨hne, hxM⟩ := Finset.mem_erase.mp hx
            obtain ⟨hq, hy⟩ := hf x hxM
            rcases hq with ⟨rfl, _⟩ | hq
            · exact absurd rfl hne
            · exact ⟨hq, hy⟩
          rw [← Finset.add_sum_erase M f hqM.1, hqM.2]; omega
        · have h2 := hM M f fun x hx => by
            obtain ⟨hq, hy⟩ := hf x hx
            rcases hq with ⟨rfl, hc'⟩ | hq
            · exact absurd ⟨hx, hc'⟩ hqM
            · exact ⟨hq, hy⟩
          omega
def lprod : List ℕ → ℕ
  | [] => 1
  | a :: t => a * lprod t
def PL : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103,
107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211,
223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331,
337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587,
593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709,
719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853,
857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991,
997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097,
1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223,
1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321,
1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459,
1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571,
1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693,
1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811,
1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949,
1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069,
2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203,
2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311,
2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423,
2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579,
2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693,
2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801,
2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939,
2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079,
3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221,
3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347,
3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491,
3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607,
3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727,
3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863,
3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003,
4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129,
4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259,
4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409,
4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547,
4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673,
4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813,
4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967,
4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087,
5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233,
5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399,
5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507,
5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653,
5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791,
5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897,
5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073,
6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211,
6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329,
6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473,
6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637,
6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779,
6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907,
6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027,
7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207,
7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349,
7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517,
7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621,
7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757,
7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919,
7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087,
8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231,
8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369,
8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537,
8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677,
8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803,
8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941,
8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091,
9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227,
9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377,
9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491,
9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649,
9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791,
9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929,
9931, 9941, 9949, 9967, 9973]

theorem beqq (a b : ℕ) : (Nat.beq a b = true) = (a = b) :=
  propext ⟨Nat.eq_of_beq_eq_true, by rintro rfl; exact Nat.beq_refl a⟩
theorem bltt (a b : ℕ) : (Nat.blt a b = true) = (a < b) := by
  change (Nat.ble (a+1) b = true) = _
  rw [Nat.ble_eq]; rfl
theorem dvd_lprod {q : ℕ} (hq : q.Prime) : ∀ l : List ℕ, q ∣ lprod l → ∃ a ∈ l, q ∣ a
  | [], h => absurd h (by simpa [lprod] using hq.one_lt.ne')
  | a :: t, h => by
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨x, hx, hd⟩ := dvd_lprod hq t h
      exact ⟨x, by simp [hx], hd⟩
set_option maxRecDepth 100000 in
theorem PL_prod : Nat.beq (lprod PL) PR = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem PL_lt : PL.all (fun a => Nat.blt a 10000 && Nat.blt 0 a) = true := by decide +kernel
theorem PS_prod : lprod [5,7,11,13,17,19,23,29,31] = PS := by decide +kernel

theorem rough_of_prime {q : ℕ} (hq : q.Prime) (h5 : 5 < q) : rough q = true := by
  unfold rough
  simp only [cd_eq, bltt, Nat.ble_eq, nmod]
  split_ifs with h1 h2
  · rw [Nat.ble_eq]; by_contra h
    have : 5 ∣ q := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hq).mp this
    omega
  · rw [beqq]; refine (Nat.Prime.coprime_iff_not_dvd hq).mpr fun hd => ?_
    rw [← PS_prod] at hd
    obtain ⟨a, ha, hd⟩ := dvd_lprod hq _ hd
    have := Nat.le_of_dvd (by simp at ha; omega) hd
    simp at ha; omega
  · rw [beqq]; refine (Nat.Prime.coprime_iff_not_dvd hq).mpr fun hd => ?_
    rw [← (beqq _ _).mp PL_prod] at hd
    obtain ⟨a, ha, hd⟩ := dvd_lprod hq _ hd
    have h3 := List.all_eq_true.mp PL_lt a ha
    simp only [Bool.and_eq_true, bltt] at h3
    have := Nat.le_of_dvd h3.2 hd
    omega

theorem cpos_sound {q : ℕ} (h : cpos q = true) : ¬ q.Prime := by
  intro hq
  simp only [cpos, sq_eq, cd_eq, Nat.ble_eq] at h
  split_ifs at h with h1
  rw [bltt] at h
  rcases (Nat.dvd_prime hq).mp (Nat.gcd_dvd_left q EX) with h2 | h2
  · exact h1 h2.le
  · rw [h2] at h; simp at h

noncomputable def cR (q b : ℕ) : ℝ :=
  if q % 3 = 2 then 1 / (q:ℝ) + 1 / ((2*q-1 : ℕ) : ℝ)
  else if rough (2*q-1) = true then 2 / ((q-1 : ℕ) : ℝ)
  else if b = 0 then 1 / (q:ℝ) + 1 / ((4*q-1 : ℕ) : ℝ) else 1 / (q:ℝ) + 1 / ((3*q-1 : ℕ) : ℝ)

theorem divbd (x d : ℕ) (hd : 0 < d) : (x:ℝ) / d ≤ ((x / d : ℕ) : ℝ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  have := (Nat.lt_div_mul_add (a := x) hd).le
  have h : ((x:ℕ):ℝ) ≤ ((x / d * d + d : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at h ⊢
  linarith

theorem cR_le_cc {q b : ℕ} (hq : 2 ≤ q) : (L:ℝ) * cR q b ≤ (cc q b : ℕ) := by
  unfold cR cc
  simp only [cd_eq, beqq, nadd, nmul, nsub, ndiv, nmod]
  have e1 := divbd L q (by omega)
  split_ifs with h1 h2 h3
  · have e2 := divbd L (2*q-1) (by omega)
    push_cast at *
    rw [mul_add, mul_one_div, mul_one_div]; linarith
  · have e2 := divbd (2*L) (q-1) (by omega)
    push_cast at *
    rw [mul_div_assoc', mul_comm (L:ℝ)]; linarith
  · have e2 := divbd L (4*q-1) (by omega)
    push_cast at *
    rw [mul_add, mul_one_div, mul_one_div]; linarith
  · have e2 := divbd L (3*q-1) (by omega)
    push_cast at *
    rw [mul_add, mul_one_div, mul_one_div]; linarith

theorem one_div_le_cR {q b : ℕ} (hq : 2 ≤ q) : 1 / (q:ℝ) ≤ cR q b := by
  unfold cR
  split_ifs
  · have : (0:ℝ) ≤ 1 / ((2*q-1 : ℕ) : ℝ) := by positivity
    linarith
  · have h0 : (0:ℝ) < ((q-1 : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
    have h1 : ((q-1 : ℕ):ℝ) ≤ q := by exact_mod_cast (by omega : q - 1 ≤ q)
    rw [div_le_div_iff₀ (by linarith) h0]; linarith
  · have : (0:ℝ) ≤ 1 / ((4*q-1 : ℕ) : ℝ) := by positivity
    linarith
  · have : (0:ℝ) ≤ 1 / ((3*q-1 : ℕ) : ℝ) := by positivity
    linarith

theorem cR_le {q b : ℕ} (hq : 2 ≤ q) : cR q b ≤ 2 / ((q-1 : ℕ) : ℝ) := by
  have h0 : (0:ℝ) < ((q-1 : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
  have key : ∀ n : ℕ, q - 1 ≤ n → 1 / (q:ℝ) + 1 / (n:ℝ) ≤ 2 / ((q-1 : ℕ) : ℝ) := by
    intro n hn
    have a1 : 1 / (q:ℝ) ≤ 1 / ((q-1 : ℕ):ℝ) :=
      one_div_le_one_div_of_le h0 (by exact_mod_cast (by omega : q - 1 ≤ q))
    have a2 : 1 / (n:ℝ) ≤ 1 / ((q-1 : ℕ):ℝ) :=
      one_div_le_one_div_of_le h0 (by exact_mod_cast hn)
    have : (2:ℝ) / ((q-1 : ℕ):ℝ) = 1 / ((q-1 : ℕ):ℝ) + 1 / ((q-1 : ℕ):ℝ) := by ring
    linarith
  unfold cR
  split_ifs
  · exact key _ (by omega)
  · exact le_rfl
  · exact key _ (by omega)
  · exact key _ (by omega)

theorem cR_child {q p b : ℕ} (hq : q.Prime) (h5 : 5 < q) (hp : p.Prime) (hqp : q < p) (hd : q ∣ p + 1)
    (hb : b = 0 → ¬ 3 ∣ p + 1) : 1 / (q:ℝ) + cR p b ≤ cR q b := by
  obtain ⟨t, ht⟩ := hd
  have h3q : ¬ 3 ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h; omega
  have h3p : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
  have oq : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have op : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have et : t % 2 = 0 := by
    have h : (p + 1) % 2 = (q % 2) * (t % 2) % 2 := by rw [ht, Nat.mul_mod]
    rw [oq] at h; omega
  have t0 : t ≠ 0 := by rintro rfl; omega
  have h3t : (q * t) % 3 ≠ 1 := by rw [← ht]; omega
  have main : ∀ m : ℕ, 2 ≤ m → q * m ≤ q * t → cR p b ≤ 2 / ((q * m - 2 : ℕ) : ℝ) := by
    intro m hm hle
    refine (cR_le (by omega)).trans ?_
    have h0 : 0 < q * m - 2 := by
      have := Nat.mul_le_mul h5.le hm; omega
    exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast h0)
      (by exact_mod_cast (by omega : q * m - 2 ≤ p - 1))
  have half : ∀ m : ℕ, 1 ≤ m → 2 / ((q * (2*m) - 2 : ℕ) : ℝ) = 1 / ((m * q - 1 : ℕ) : ℝ) := by
    intro m hm
    have e : q * (2*m) - 2 = 2 * (m * q - 1) := by
      have : q * (2*m) = 2 * (m * q) := by ring
      omega
    rw [e]; push_cast
    rw [show (2:ℝ) / (2 * ((m * q - 1 : ℕ):ℝ)) = (2/2) / ((m * q - 1 : ℕ):ℝ) by rw [div_div]]
    norm_num
  have t2 : 2 ≤ t := by omega
  conv_rhs => unfold cR
  split_ifs with h1 h2 h4
  · have t4 : 4 ≤ t := by
      by_contra hlt
      have : t = 2 := by omega
      subst this; omega
    have := main (2*2) (by norm_num) (Nat.mul_le_mul_left q t4)
    rw [half 2 (by norm_num)] at this
    exact add_le_add_right this _
  · have := main (2*1) (by norm_num) (Nat.mul_le_mul_left q t2)
    rw [half 1 (by norm_num)] at this
    have h0 : (0:ℝ) < ((q-1 : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
    have a1 : 1 / (q:ℝ) ≤ 1 / ((q-1 : ℕ):ℝ) :=
      one_div_le_one_div_of_le h0 (by exact_mod_cast (by omega : q - 1 ≤ q))
    have : (2:ℝ) / ((q-1 : ℕ):ℝ) = 1 / ((q-1 : ℕ):ℝ) + 1 / ((q-1 : ℕ):ℝ) := by ring
    rw [one_mul] at *
    linarith
  all_goals
    have q1 : q % 3 = 1 := by omega
    have t2' : t ≠ 2 := by
      rintro rfl
      have : p = 2 * q - 1 := by omega
      exact h2 (this ▸ rough_of_prime hp (by omega))
    have t4' : t ≠ 4 := by rintro rfl; omega
  · have t6 : t ≠ 6 := by rintro rfl; exact hb h4 ⟨q * 2, by omega⟩
    have := main (2*4) (by norm_num) (Nat.mul_le_mul_left q (by omega))
    rw [half 4 (by norm_num)] at this
    exact add_le_add_right this _
  · have := main (2*3) (by norm_num) (Nat.mul_le_mul_left q (by omega))
    rw [half 3 (by norm_num)] at this
    exact add_le_add_right this _

theorem chain_sum (b : ℕ) (W : Finset ℕ) : (∀ q ∈ W, q.Prime ∧ 5 < q) →
    (∀ m ∈ W, ∀ q ∈ W, ∀ q' ∈ W, m ∣ q + 1 → m ∣ q' + 1 → q = q') →
    (b = 0 → ∀ q ∈ W, ¬ 3 ∣ q + 1) →
    ∑ q ∈ W, 1 / (q:ℝ) ≤ ∑ q ∈ W.filter (fun q => ∀ r ∈ W, ¬ r ∣ q + 1), cR q b := by
  induction W using Finset.induction_on_min with
  | empty => intro _ _ _; simp
  | insert m W hm ih =>
    intro hP h1 h3
    have hmW : m ∉ W := fun h => lt_irrefl _ (hm m h)
    have ih' := ih (fun q hq => hP q (Finset.mem_insert_of_mem hq))
      (fun a ha q hq q' hq' => h1 a (Finset.mem_insert_of_mem ha) q (Finset.mem_insert_of_mem hq) q' (Finset.mem_insert_of_mem hq'))
      (fun hb q hq => h3 hb q (Finset.mem_insert_of_mem hq))
    obtain ⟨hmp, hm5⟩ := hP m (Finset.mem_insert_self _ _)
    have nn : ∀ q ∈ insert m W, 0 ≤ cR q b := fun q hq =>
      le_trans (by positivity) (one_div_le_cR (hP q hq).1.two_le)
    have hlt : ∀ r ∈ W, ¬ r ∣ m + 1 := by
      intro r hr hd
      have hrm := hm r hr
      have : r = m + 1 := le_antisymm (Nat.le_of_dvd (by omega) hd) hrm
      have hrp := (hP r (Finset.mem_insert_of_mem hr)).1
      have o1 := hmp.eq_two_or_odd.resolve_left (by omega)
      have o2 := hrp.eq_two_or_odd.resolve_left (by omega)
      omega
    have hroot : m ∈ (insert m W).filter (fun q => ∀ r ∈ insert m W, ¬ r ∣ q + 1) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, fun r hr hd => ?_⟩
      rcases Finset.mem_insert.mp hr with rfl | hr
      · have : r ∣ 1 := (Nat.dvd_add_right (dvd_refl r)).mp hd
        exact hmp.one_lt.ne' (Nat.dvd_one.mp this)
      · exact hlt r hr hd
    set C := W.filter (fun q => m ∣ q + 1) with hC
    have hCs : ∑ q ∈ C, cR q b ≤ cR m b - 1 / (m:ℝ) := by
      rcases C.eq_empty_or_nonempty with hE | ⟨c, hc⟩
      · rw [hE]; simp only [Finset.sum_empty]
        have := one_div_le_cR (q := m) (b := b) hmp.two_le; linarith
      · obtain ⟨hcW, hcd⟩ := Finset.mem_filter.mp hc
        have : C = {c} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hc, fun x hx => by
          obtain ⟨hxW, hxd⟩ := Finset.mem_filter.mp hx
          exact h1 m (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem hxW) c (Finset.mem_insert_of_mem hcW) hxd hcd⟩
        rw [this, Finset.sum_singleton]
        have := cR_child hmp hm5 (hP c (Finset.mem_insert_of_mem hcW)).1 (hm c hcW) hcd
          (fun hb => h3 hb c (Finset.mem_insert_of_mem hcW))
        linarith
    have hsub : W.filter (fun q => ∀ r ∈ W, ¬ r ∣ q + 1) ⊆
        ((insert m W).filter (fun q => ∀ r ∈ insert m W, ¬ r ∣ q + 1)).erase m ∪ C := by
      intro q hq
      obtain ⟨hqW, hqr⟩ := Finset.mem_filter.mp hq
      by_cases hd : m ∣ q + 1
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqW, hd⟩)
      · refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => hmW (h ▸ hqW), Finset.mem_filter.mpr
          ⟨Finset.mem_insert_of_mem hqW, fun r hr => ?_⟩⟩)
        rcases Finset.mem_insert.mp hr with rfl | hr
        exacts [hd, hqr r hr]
    have hU : ∑ q ∈ W.filter (fun q => ∀ r ∈ W, ¬ r ∣ q + 1), cR q b ≤
        ∑ q ∈ ((insert m W).filter (fun q => ∀ r ∈ insert m W, ¬ r ∣ q + 1)).erase m, cR q b + ∑ q ∈ C, cR q b := by
      have hmemU : ∀ q ∈ ((insert m W).filter (fun q => ∀ r ∈ insert m W, ¬ r ∣ q + 1)).erase m ∪ C, q ∈ insert m W := by
        intro q hq
        rcases Finset.mem_union.mp hq with h | h
        · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => nn q (hmemU q hq)).trans ?_
      rw [← Finset.sum_union_inter]
      have : 0 ≤ ∑ q ∈ ((insert m W).filter (fun q => ∀ r ∈ insert m W, ¬ r ∣ q + 1)).erase m ∩ C, cR q b :=
        Finset.sum_nonneg fun q hq => nn q (Finset.mem_insert_of_mem (Finset.mem_filter.mp (Finset.mem_inter.mp hq).2).1)
      linarith
    rw [Finset.sum_insert hmW, ← Finset.add_sum_erase _ _ hroot]
    linarith
def Root (X b : ℕ) (D : List ℕ) (q : ℕ) : Prop :=
  q.Prime ∧ X < q ∧ ∃ e j s, 1 ≤ e ∧ j ≤ b ∧ Qs D s ∧ s % 3 ≠ 0 ∧ q + 1 = 2 ^ e * (3 ^ j * s)

theorem root_dvd {e j s u : ℕ} (hu : u.Prime) (h2 : u ≠ 2) (h3 : u ≠ 3)
    (h : u ∣ 2 ^ e * (3 ^ j * s)) : u ∣ s := by
  rcases (Nat.Prime.dvd_mul hu).mp h with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hu Nat.prime_two).mp (hu.dvd_of_dvd_pow h)) h2
  rcases (Nat.Prime.dvd_mul hu).mp h with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hu Nat.prime_three).mp (hu.dvd_of_dvd_pow h)) h3
  · exact h

theorem tot_spec (X hi b fl y : ℕ) (h5 : 5 ≤ X) (gR : ℕ → ℝ)
    (h1 : ∀ q, q.Prime → 5 < q → gR q ≤ (cc q b : ℕ)) (h2 : ∀ q, hi < q → gR q ≤ fl)
    (hmer : ∀ M : Finset ℕ, (∀ q ∈ M, hi < q ∧ ∃ e, q + 1 = 2 ^ e) → ∑ q ∈ M, gR q ≤ 2 * fl) :
    ∀ (D : List ℕ) (G : Gs) (s mn : ℕ) (k : ℕ → ℕ → Bool) (R : Finset ℕ),
      GP (X+1) (hi+1) b D G → (∀ u ∈ D, u.Prime ∧ u ≠ 2 ∧ u ≠ 3) →
      (∀ q ∈ R, Root X b D q ∧ y < q) →
      (∀ u ∈ D, ∀ q ∈ R, ∀ q' ∈ R, u ∣ q + 1 → u ∣ q' + 1 → q = q') →
      (R.filter (fun q => 3 ∣ q + 1)).card ≤ b →
      tot y fl b G s mn k = true →
      ∃ s' mn', k s' mn' = true ∧ mn' ≤ mn ∧ (∀ q ∈ R, q ≤ hi → mn' ≤ q) ∧
        (s:ℝ) + ∑ q ∈ R, gR q ≤ s' := by
  intro D
  induction D with
  | nil =>
    intro G s mn k R hG _ hR _ h3c h
    cases G with
    | cons _ _ => exact hG.elim
    | nil m t =>
    have h' : scanS y m 0 mn (fun s1 mn1 => scan y t fl mn1 fun mx mn2 =>
      sq (Nat.add (Nat.add s (Nat.add s1 (Nat.mul 2 fl))) (Nat.mul b mx)) fun s' => k s' mn2) = true := h
    obtain ⟨s1, mn1, h', hmn1, hm1, hS⟩ := scanS_spec _ _ _ _ _ h'
    obtain ⟨mx, mn2, h', hfl, hmn2, hm2⟩ := scan_spec _ _ _ _ _ h'
    simp only [sq_eq, nadd, nmul] at h'
    have hrep : ∀ q ∈ R, q.Prime ∧ X < q ∧ y < q ∧ ∃ e j, 1 ≤ e ∧ j ≤ b ∧ q + 1 = 2 ^ e * (3 ^ j * 1) := by
      intro q hq
      obtain ⟨⟨hp, hX, e, j, s, he, hj, hs, -, heq⟩, hy⟩ := hR q hq
      have : s = 1 := by
        by_contra hne
        obtain ⟨r, hr, hrs⟩ := Nat.exists_prime_and_dvd hne
        simpa using hs.2 r hr hrs
      subst this
      exact ⟨hp, hX, hy, e, j, he, hj, heq⟩
    have hmem : ∀ q ∈ R, q ≤ hi → (3 ∣ q + 1 → hasI t q (cc q b)) ∧ (¬ 3 ∣ q + 1 → hasI m q (cc q b)) := by
      intro q hq hle
      obtain ⟨hp, hX, hy, e, j, he, hj, heq⟩ := hrep q hq
      have hr := rough_of_prime hp (by omega)
      have hq1 : q = 2 ^ e * (3 ^ j * 1) - 1 := by omega
      refine ⟨fun hd => ?_, fun hd => ?_⟩
      · have hj1 : 1 ≤ j := by
          by_contra h0
          have : j = 0 := by omega
          subst this
          rw [heq] at hd
          have := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ 2 ^ e by simpa using hd)
          omega
        have := hG.2 e j he hj1 hj (by omega) (by omega) (by rw [← hq1]; exact hr)
        rw [← hq1] at this; exact this
      · have hj0 : j = 0 := by
          by_contra h0
          refine hd (heq ▸ ?_)
          exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_pow_self 3 h0) 1) _
        subst hj0
        rw [pow_zero, one_mul] at heq hq1
        have h3q : ¬ 3 ∣ q := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
        have := hG.1 e he (by omega) (by omega) (by rw [← hq1]; exact hr) (by rw [← hq1]; exact h3q)
        rw [← hq1] at this; exact this
    refine ⟨_, mn2, h', by omega, ?_, ?_⟩
    · intro q hq hle
      obtain ⟨a1, a2⟩ := hmem q hq hle
      by_cases hd : 3 ∣ q + 1
      · exact (hm2 q _ (a1 hd) (hR q hq).2).2
      · exact le_trans hmn2 (hm1 q _ (a2 hd) (hR q hq).2)
    · rw [← Finset.sum_filter_add_sum_filter_not R (fun q => 3 ∣ q + 1)]
      have hT : ∑ q ∈ R.filter (fun q => 3 ∣ q + 1), gR q ≤ (b:ℝ) * mx := by
        refine (Finset.sum_le_card_nsmul _ _ (mx:ℝ) fun q hq => ?_).trans ?_
        · obtain ⟨hqR, hd⟩ := Finset.mem_filter.mp hq
          obtain ⟨hp, hX, hy, -⟩ := hrep q hqR
          by_cases hle : q ≤ hi
          · exact (h1 q hp (by omega)).trans (by exact_mod_cast (hm2 q _ ((hmem q hqR hle).1 hd) hy).1)
          · exact (h2 q (by omega)).trans (by exact_mod_cast hfl)
        · rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h3c) (by positivity)
      have hM : ∑ q ∈ R.filter (fun q => ¬ 3 ∣ q + 1), gR q ≤ (s1:ℝ) + 2 * fl := by
        rw [← Finset.sum_filter_add_sum_filter_not (R.filter (fun q => ¬ 3 ∣ q + 1)) (fun q => q ≤ hi)]
        refine add_le_add ?_ (hmer _ ?_)
        · have := hS ((R.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => q ≤ hi)) (fun q => cc q b) (by
            intro q hq
            obtain ⟨hq1, hle⟩ := Finset.mem_filter.mp hq
            obtain ⟨hqR, hd⟩ := Finset.mem_filter.mp hq1
            exact ⟨(hmem q hqR hle).2 hd, (hR q hqR).2⟩)
          rw [zero_add] at this
          refine le_trans (Finset.sum_le_sum fun q hq => ?_) (by push_cast at this; exact_mod_cast this : (∑ q ∈ (R.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => q ≤ hi), ((cc q b : ℕ):ℝ)) ≤ s1)
          obtain ⟨hp, hX, -⟩ := hrep q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
          exact h1 q hp (by omega)
        · intro q hq
          obtain ⟨hq1, hle⟩ := Finset.mem_filter.mp hq
          obtain ⟨hqR, hd⟩ := Finset.mem_filter.mp hq1
          obtain ⟨hp, hX, hy, e, j, he, hj, heq⟩ := hrep q hqR
          refine ⟨by omega, e, ?_⟩
          have hj0 : j = 0 := by
            by_contra h0
            refine hd (heq ▸ ?_)
            exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_pow_self 3 h0) 1) _
          subst hj0; simpa using heq
      push_cast
      linarith
  | cons u D ih =>
    intro G s mn k R hG hD hR hone h3c h
    cases G with
    | nil _ _ => exact hG.elim
    | cons g G =>
    obtain ⟨hcov, hG⟩ := hG
    have h' : scan y g fl mn (fun mx mn1 => sq (Nat.add s mx) fun s' => tot y fl b G s' mn1 k) = true := h
    obtain ⟨mx, mn1, h', hfl, hmn1, hm1⟩ := scan_spec _ _ _ _ _ h'
    simp only [sq_eq, nadd] at h'
    obtain ⟨hup, hu2, hu3⟩ := hD u (by simp)
    set R2 := R.filter (fun q => ¬ u ∣ q + 1) with hR2
    obtain ⟨s', mn', hk, hmn, hmin, hsum⟩ := ih G (s+mx) mn1 k R2 hG (fun x hx => hD x (by simp [hx]))
      (by
        intro q hq
        obtain ⟨hqR, hd⟩ := Finset.mem_filter.mp hq
        obtain ⟨⟨hp, hX, e, j, s, he, hj, hs, hs3, heq⟩, hy⟩ := hR q hqR
        refine ⟨⟨hp, hX, e, j, s, he, hj, ⟨hs.1, fun r hr hrs => ?_⟩, hs3, heq⟩, hy⟩
        rcases List.mem_cons.mp (hs.2 r hr hrs) with rfl | hm
        · exact absurd (heq ▸ Dvd.dvd.mul_left (Dvd.dvd.mul_left hrs _) _) hd
        · exact hm)
      (fun x hx q hq q' hq' => hone x (by simp [hx]) q (Finset.mem_filter.mp hq).1 q' (Finset.mem_filter.mp hq').1)
      ((Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans h3c) h'
    have hR1 : ∀ q ∈ R, u ∣ q + 1 → q ≤ hi → hasI g q (cc q b) := by
      intro q hqR hd hle
      obtain ⟨⟨hp, hX, e, j, s, he, hj, hs, hs3, heq⟩, hy⟩ := hR q hqR
      have hus : u ∣ s := root_dvd hup hu2 hu3 (heq ▸ hd)
      obtain ⟨s', rfl⟩ := hus
      have hq' : Qs D s' := by
        refine ⟨hs.1.squarefree_of_dvd (Dvd.intro_left u rfl), fun r hr hrs => ?_⟩
        rcases List.mem_cons.mp (hs.2 r hr (Dvd.dvd.mul_left hrs u)) with rfl | hm
        · exfalso
          have := hs.1 r (mul_dvd_mul_left r hrs)
          exact hr.one_lt.ne' (Nat.isUnit_iff.mp this)
        · exact hm
      rw [mul_comm u] at heq hs3
      have hle2 : 2 * (s' * u) ≤ hi + 1 := by
        calc 2 * (s' * u) ≤ 2 ^ e * (3 ^ j * (s' * u)) :=
              Nat.mul_le_mul (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) he)
                (Nat.le_mul_of_pos_left _ (by positivity))
          _ ≤ hi + 1 := by omega
      have hr := rough_of_prime hp (by omega)
      have hq1 : q = 2 ^ e * (3 ^ j * (s' * u)) - 1 := by omega
      have h3q : ¬ 3 ∣ q := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
      have := hcov s' hq' hle2 e j he hj hs3 (by omega) (by omega) (by rw [← hq1]; exact hr) (by rw [← hq1]; exact h3q)
      rw [← hq1] at this; exact this
    refine ⟨s', mn', hk, by omega, ?_, ?_⟩
    · intro q hq hle
      by_cases hd : u ∣ q + 1
      · exact le_trans hmn (hm1 q _ (hR1 q hq hd hle) (hR q hq).2).2
      · exact hmin q (Finset.mem_filter.mpr ⟨hq, hd⟩) hle
    · have hS1 : ∑ q ∈ R.filter (fun q => u ∣ q + 1), gR q ≤ (mx:ℝ) := by
        rcases (R.filter (fun q => u ∣ q + 1)).eq_empty_or_nonempty with hE | ⟨c, hc⟩
        · rw [hE]; simp
        · obtain ⟨hcR, hcd⟩ := Finset.mem_filter.mp hc
          have : R.filter (fun q => u ∣ q + 1) = {c} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hc, fun x hx => by
            obtain ⟨hxR, hxd⟩ := Finset.mem_filter.mp hx
            exact hone u (by simp) x hxR c hcR hxd hcd⟩
          rw [this, Finset.sum_singleton]
          obtain ⟨⟨hp, hX, -⟩, hy⟩ := hR c hcR
          by_cases hle : c ≤ hi
          · exact (h1 c hp (by omega)).trans (by exact_mod_cast (hm1 c _ (hR1 c hcR hcd hle) hy).1)
          · exact (h2 c (by omega)).trans (by exact_mod_cast hfl)
      rw [← Finset.sum_filter_add_sum_filter_not R (fun q => u ∣ q + 1)]
      push_cast at hsum
      linarith

theorem mers_sum : ∀ (M : Finset ℕ) (x : ℕ), 2 ≤ x → (∀ q ∈ M, x < q ∧ ∃ e, q + 1 = 2 ^ e) →
    ∑ q ∈ M, 2 / ((q - 1 : ℕ) : ℝ) ≤ 4 / (x:ℝ) := by
  intro M
  induction M using Finset.induction_on_min with
  | empty => intro x hx _; simp; positivity
  | insert m M hm ih =>
    intro x hx h
    have hmM : m ∉ M := fun h => lt_irrefl _ (hm m h)
    obtain ⟨hxm, e, he⟩ := h m (Finset.mem_insert_self _ _)
    have := ih (2 * m) (by omega) (fun q hq => by
      obtain ⟨h1, e', he'⟩ := h q (Finset.mem_insert_of_mem hq)
      refine ⟨?_, e', he'⟩
      have h2 := hm q hq
      have : e < e' := by
        by_contra hle
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : e' ≤ e)
        omega
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : e + 1 ≤ e')
      rw [pow_succ] at this; omega)
    rw [Finset.sum_insert hmM]
    have x0 : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have a1 : 2 / ((m - 1 : ℕ) : ℝ) ≤ 2 / (x:ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) x0 (by exact_mod_cast (by omega : x ≤ m - 1))
    have a2 : 4 / ((2 * m : ℕ) : ℝ) ≤ 2 / (x:ℝ) := by
      push_cast
      have m0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      rw [div_le_div_iff₀ (by positivity) x0]
      have : (x:ℝ) ≤ m := by exact_mod_cast hxm.le
      nlinarith
    have : (4:ℝ) / x = 2 / x + 2 / x := by ring
    linarith

theorem prod_bound (V : Finset ℕ) : (∏ q ∈ V, (1 + 1 / (q:ℝ))) * (1 - ∑ q ∈ V, 1 / (q:ℝ)) ≤ 1 := by
  set S := ∑ q ∈ V, 1 / (q:ℝ) with hS
  have h1 : ∏ q ∈ V, (1 + 1 / (q:ℝ)) ≤ Real.exp S := by
    rw [hS, Real.exp_sum]
    exact Finset.prod_le_prod (fun q _ => by positivity) fun q _ => by
      have := Real.add_one_le_exp (1 / (q:ℝ)); linarith
  have h2 : 1 - S ≤ Real.exp (-S) := by have := Real.add_one_le_exp (-S); linarith
  have hp : 0 ≤ ∏ q ∈ V, (1 + 1 / (q:ℝ)) := Finset.prod_nonneg fun q _ => by positivity
  calc _ ≤ (∏ q ∈ V, (1 + 1 / (q:ℝ))) * Real.exp (-S) := mul_le_mul_of_nonneg_left h2 hp
    _ ≤ Real.exp S * Real.exp (-S) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

theorem final_contra {a num den s : ℕ} {V : Finset ℕ} (ha : 90 ≤ a) (hpos : ∀ q ∈ V, 0 < q)
    (hE : den * ((2 ^ a + 1) * ∏ q ∈ V, (q + 1)) = num * (2 ^ a * ∏ q ∈ V, q))
    (hs : (L:ℝ) * ∑ q ∈ V, 1 / (q:ℝ) ≤ s) (h : den * (L + 1) < num * (L - s)) : False := by
  have hL : L = 2 ^ 90 := by norm_num [L]
  have hLp : (0:ℝ) < L := by rw [hL]; positivity
  have hsL : s < L := by
    by_contra h0
    rw [Nat.sub_eq_zero_of_le (by omega)] at h; omega
  set W := ∏ q ∈ V, (1 + 1 / (q:ℝ)) with hW
  have hW0 : 0 < W := Finset.prod_pos fun q _ => by positivity
  have hb := prod_bound V
  rw [← hW] at hb
  have hprod : (∏ q ∈ V, ((q:ℝ) + 1)) = W * ∏ q ∈ V, (q:ℝ) := by
    rw [hW, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have : (q:ℝ) ≠ 0 := by exact_mod_cast (hpos q hq).ne'
    field_simp
  have hQ : (0:ℝ) < ∏ q ∈ V, (q:ℝ) := Finset.prod_pos fun q hq => by exact_mod_cast hpos q hq
  have hE' : (den:ℝ) * ((2 ^ a + 1) * ∏ q ∈ V, ((q:ℝ) + 1)) = num * (2 ^ a * ∏ q ∈ V, (q:ℝ)) := by
    have := congrArg (fun n : ℕ => (n:ℝ)) hE
    push_cast at this; exact this
  rw [hprod] at hE'
  have hE2 : (den:ℝ) * ((2 ^ a + 1) * W) = num * 2 ^ a := by
    apply mul_right_cancel₀ hQ.ne'
    linarith
  have h2a : (L:ℝ) ≤ 2 ^ a := by
    have : L ≤ 2 ^ a := hL ▸ Nat.pow_le_pow_right (by norm_num) ha
    exact_mod_cast this
  have h' : (den:ℝ) * (L + 1) < num * ((L:ℝ) - s) := by
    have : ((den * (L + 1) : ℕ):ℝ) < ((num * (L - s) : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hsL.le] at this
    push_cast at this; exact this
  have hWs : W * ((L:ℝ) - s) ≤ L := by
    have : W * (1 - ∑ q ∈ V, 1 / (q:ℝ)) * L ≤ 1 * L := mul_le_mul_of_nonneg_right hb hLp.le
    have h3 : W * ((L:ℝ) - s) ≤ W * ((L:ℝ) - L * ∑ q ∈ V, 1 / (q:ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hW0.le
    nlinarith
  have hd0 : (0:ℝ) ≤ den := by positivity
  have h2p : (0:ℝ) < 2 ^ a := by positivity
  -- num 2^a (L-s) = den (2^a+1) W (L-s) ≤ den (2^a+1) L ≤ den 2^a (L+1)
  have c1 : (num:ℝ) * 2 ^ a * ((L:ℝ) - s) ≤ den * (2 ^ a + 1) * L := by
    rw [← hE2]
    have : (den:ℝ) * (2 ^ a + 1) * (W * ((L:ℝ) - s)) ≤ den * (2 ^ a + 1) * L :=
      mul_le_mul_of_nonneg_left hWs (by positivity)
    linarith
  have c2 : (den:ℝ) * (2 ^ a + 1) * L ≤ den * (L + 1) * 2 ^ a := by
    have : (den:ℝ) * L ≤ den * 2 ^ a := mul_le_mul_of_nonneg_left h2a hd0
    linarith
  have c3 : (den:ℝ) * (L + 1) * 2 ^ a < num * ((L:ℝ) - s) * 2 ^ a := mul_lt_mul_of_pos_right h' h2p
  linarith

structure St (bad : Ls) (V : Finset ℕ) (U : Ls) (b X : ℕ) : Prop where
  pr : ∀ q ∈ V, q.Prime ∧ X < q ∧ ¬ memL bad q
  cov : ∀ q ∈ V, ∀ r, r.Prime → r ∣ q + 1 → r = 2 ∨ r = 3 ∨ memL U r ∨ r ∈ V
  one : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → ∀ q ∈ V, ∀ q' ∈ V, r ∣ q + 1 → r ∣ q' + 1 → q = q'
  sqf : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → ∀ q ∈ V, ¬ r * r ∣ q + 1
  three : ∑ q ∈ V, (q + 1).factorization 3 ≤ b
  Up : ∀ u, memL U u → u.Prime ∧ u ≠ 2 ∧ u ≠ 3

theorem St.root {bad : Ls} {V : Finset ℕ} {U : Ls} {b X : ℕ} (h5 : 5 ≤ X) (S : St bad V U b X) {D : List ℕ}
    (hD : ∀ x, x ∈ D ↔ memL U x) {q : ℕ} (hq : q ∈ V) (hr : ∀ r ∈ V, ¬ r ∣ q + 1) : Root X b D q := by
  obtain ⟨hp, hX, -⟩ := S.pr q hq
  have hn : q + 1 ≠ 0 := by omega
  set s := ordCompl[3] (ordCompl[2] (q+1)) with hs
  have hn2 : ordCompl[2] (q+1) ≠ 0 := (Nat.ordCompl_pos 2 hn).ne'
  have e1 : 2 ^ (q+1).factorization 2 * ordCompl[2] (q+1) = q + 1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  have e2 : 3 ^ (ordCompl[2] (q+1)).factorization 3 * s = ordCompl[2] (q+1) := Nat.ordProj_mul_ordCompl_eq_self _ _
  have e3 : q + 1 = 2 ^ (q+1).factorization 2 * (3 ^ (ordCompl[2] (q+1)).factorization 3 * s) := by rw [e2, e1]
  have hsd : s ∣ q + 1 := by rw [e3]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_left dvd_rfl _) _
  have h3s : ¬ 3 ∣ s := Nat.not_dvd_ordCompl Nat.prime_three hn2
  have h2s : ¬ 2 ∣ s := fun h => Nat.not_dvd_ordCompl Nat.prime_two hn (h.trans (Nat.ordCompl_dvd _ _))
  have hj : (ordCompl[2] (q+1)).factorization 3 ≤ b := by
    have : (ordCompl[2] (q+1)).factorization 3 ≤ (q+1).factorization 3 :=
      (Nat.factorization_le_iff_dvd hn2 hn).mpr (Nat.ordCompl_dvd _ _) 3
    exact this.trans ((Finset.single_le_sum (f := fun q => (q+1).factorization 3) (fun _ _ => Nat.zero_le _) hq).trans S.three)
  refine ⟨hp, hX, _, _, s, ?_, hj, ⟨?_, ?_⟩, by omega, e3⟩
  · by_contra h0
    have h0 : (q+1).factorization 2 = 0 := by omega
    have : ¬ 2 ∣ q + 1 := by
      intro hd
      exact (Nat.prime_two.factorization_pos_of_dvd hn hd).ne' h0
    have h2 : q ≠ 2 := by omega
    have := hp.eq_two_or_odd.resolve_left h2
    omega
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro r hrp hd
    have hrs : r ∣ s := (Dvd.intro_left r rfl).trans hd
    exact S.sqf r hrp (fun h => h2s (h ▸ hrs)) (fun h => h3s (h ▸ hrs)) q hq (hd.trans hsd)
  · intro r hrp hrs
    rcases S.cov q hq r hrp (hrs.trans hsd) with h | h | h | h
    · exact absurd (h ▸ hrs) h2s
    · exact absurd (h ▸ hrs) h3s
    · exact (hD r).mpr h
    · exact absurd (hrs.trans hsd) (hr r h)

theorem mem_sound (q : ℕ) (l : Ls) : mem q l = true → memL l q := by
  induction l with
  | nil => intro h; exact absurd h (by change ¬ (false = true); decide)
  | cons a t ih =>
    intro h
    have h' : cd (Nat.beq a q) true (mem q t) = true := h
    simp only [cd_eq, beqq] at h'
    split_ifs at h' with h1
    · exact Or.inl h1.symm
    · exact Or.inr (ih h')

theorem rev_spec (U : Ls) : ∀ (acc : Ls) (k : Ls → Bool), rev U acc k = true →
    ∃ U', k U' = true ∧ ∀ x, memL U' x ↔ memL U x ∨ memL acc x := by
  induction U with
  | nil => intro acc k h; exact ⟨acc, h, fun x => by simp [memL]⟩
  | cons u t ih =>
    intro acc k h
    obtain ⟨U', hk, hU⟩ := ih (Ls.cons u acc) k h
    exact ⟨U', hk, fun x => by rw [hU]; simp only [memL]; tauto⟩

theorem filt_spec (q1 : ℕ) (U : Ls) : ∀ (acc : Ls) (k : Ls → Bool), filt q1 U acc k = true →
    ∃ U', k U' = true ∧ ∀ x, memL U' x ↔ (memL U x ∧ ¬ x ∣ q1) ∨ memL acc x := by
  induction U with
  | nil => intro acc k h; exact ⟨acc, h, fun x => by simp [memL]⟩
  | cons u t ih =>
    intro acc k h
    have h' : cd (Nat.beq (Nat.mod q1 u) 0) (filt q1 t acc k) (filt q1 t (Ls.cons u acc) k) = true := h
    simp only [cd_eq, beqq, nmod, ← Nat.dvd_iff_mod_eq_zero] at h'
    split_ifs at h' with h1
    · obtain ⟨U', hk, hU⟩ := ih _ _ h'
      refine ⟨U', hk, fun x => ?_⟩
      rw [hU]; simp only [memL]
      constructor
      · rintro (⟨a, b⟩ | h)
        · exact Or.inl ⟨Or.inr a, b⟩
        · exact Or.inr h
      · rintro (⟨rfl | a, b⟩ | h)
        · exact absurd h1 b
        · exact Or.inl ⟨a, b⟩
        · exact Or.inr h
    · obtain ⟨U', hk, hU⟩ := ih _ _ h'
      refine ⟨U', hk, fun x => ?_⟩
      rw [hU]; simp only [memL]
      constructor
      · rintro (⟨a, b⟩ | rfl | h)
        · exact Or.inl ⟨Or.inr a, b⟩
        · exact Or.inl ⟨Or.inl rfl, h1⟩
        · exact Or.inr h
      · rintro (⟨rfl | a, b⟩ | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨a, b⟩
        · exact Or.inr (Or.inr h)

theorem d3_spec : ∀ (f n b : ℕ) (k : ℕ → Bool), n ≠ 0 → d3 f n b k = true →
    ∃ b', k b' = true ∧ b - n.factorization 3 ≤ b' := by
  intro f
  induction f with
  | zero => intro n b k _ h; exact ⟨b, h, Nat.sub_le _ _⟩
  | succ f ih =>
    intro n b k hn h
    have h' : cd (Nat.beq (Nat.mod n 3) 0) (sq (Nat.div n 3) fun n' => sq (Nat.sub b 1) fun b' => d3 f n' b' k) (k b) = true := h
    simp only [cd_eq, beqq, sq_eq, nmod, ndiv, nsub] at h'
    split_ifs at h' with h1
    · have hd : 3 ∣ n := Nat.dvd_of_mod_eq_zero h1
      obtain ⟨m, rfl⟩ := hd
      have hm : m ≠ 0 := by rintro rfl; simp at hn
      rw [Nat.mul_div_cancel_left m (by norm_num)] at h'
      obtain ⟨b', hk, hb⟩ := ih m (b-1) k hm h'
      refine ⟨b', hk, ?_⟩
      rw [Nat.factorization_mul (by norm_num) hm]
      simp [Nat.Prime.factorization Nat.prime_three]
      omega
    · exact ⟨b, h', Nat.sub_le _ _⟩

theorem St.child {bad : Ls} {V : Finset ℕ} {U U' : Ls} {b b' X q : ℕ} (h5 : 5 ≤ X) (S : St bad V U b X)
    (hq : q ∈ V) (hmin : ∀ v ∈ V, q ≤ v) (hb : b - (q+1).factorization 3 ≤ b')
    (hU : ∀ x, memL U' x ↔ x = q ∨ (memL U x ∧ ¬ x ∣ q + 1)) : St bad (V.erase q) U' b' q := by
  have sub : ∀ v ∈ V.erase q, v ∈ V := fun v hv => Finset.mem_of_mem_erase hv
  obtain ⟨hp, hX, -⟩ := S.pr q hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨a1, a2, a3⟩ := S.pr v (sub v hv)
    exact ⟨a1, lt_of_le_of_ne (hmin v (sub v hv)) (Finset.ne_of_mem_erase hv).symm, a3⟩
  · intro v hv r hr hd
    rcases S.cov v (sub v hv) r hr hd with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨-, r2, r3⟩ := S.Up r h
      refine Or.inr (Or.inr (Or.inl ((hU r).mpr (Or.inr ⟨h, fun hdq => ?_⟩))))
      exact Finset.ne_of_mem_erase hv (S.one r hr r2 r3 v (sub v hv) q hq hd hdq)
    · by_cases hrq : r = q
      · exact Or.inr (Or.inr (Or.inl ((hU r).mpr (Or.inl hrq))))
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hrq, h⟩)))
  · intro r hr r2 r3 v hv v' hv'
    exact S.one r hr r2 r3 v (sub v hv) v' (sub v' hv')
  · intro r hr r2 r3 v hv
    exact S.sqf r hr r2 r3 v (sub v hv)
  · have h1 := S.three
    rw [← Finset.add_sum_erase V _ hq] at h1
    omega
  · intro u hu
    rcases (hU u).mp hu with rfl | ⟨h, -⟩
    · exact ⟨hp, by omega, by omega⟩
    · exact S.Up u h

theorem br_spec {bad : Ls} {V : Finset ℕ} {U : Ls} {b X hi fl num den a : ℕ} {G : Gs} {D : List ℕ}
    {child : ℕ → Bool} (h5 : 5 ≤ X) (hXhi : X ≤ hi) (hfl : 2 * L / hi + 1 ≤ fl)
    (S : St bad V U b X) (ha : 90 ≤ a) (hG : GP (X+1) (hi+1) b D G) (hD : ∀ x, x ∈ D ↔ memL U x)
    (hE : den * ((2 ^ a + 1) * ∏ q ∈ V, (q + 1)) = num * (2 ^ a * ∏ q ∈ V, q))
    (hchild : ∀ q ∈ V, (∀ v ∈ V, q ≤ v) → child q = true → False) :
    ∀ (f y : ℕ), (∀ v ∈ V, y < v) → br bad hi fl b num den G child f y = true → False := by
  intro f
  induction f with
  | zero => intro y _ h; exact absurd h (by change ¬ (false = true); decide)
  | succ f ih =>
    intro y hy h
    have h' : tot y fl b G 0 (Nat.add hi 1) (fun s mn =>
      cd (Nat.blt (Nat.mul den (Nat.add L 1)) (Nat.mul num (Nat.sub L s))) true
        (cd (Nat.ble mn hi)
          (cd (cd (Nat.ble mn 1000) (mem mn bad) (cpos mn)) (br bad hi fl b num den G child f mn)
            (cd (child mn) (br bad hi fl b num den G child f mn) false))
          false)) = true := h
    have hhi : (0:ℝ) < hi := by exact_mod_cast (by omega : 0 < hi)
    have hLp : (0:ℝ) < L := by norm_num [L]
    have hfl' : 2 * (L:ℝ) / hi ≤ fl := by
      have e := divbd (2 * L) hi (by omega)
      have : ((2 * L / hi : ℕ):ℝ) + 1 ≤ fl := by exact_mod_cast hfl
      push_cast at e; linarith
    have hcf : ∀ q, hi < q → (L:ℝ) * cR q b ≤ 2 * L / ((q-1:ℕ):ℝ) := by
      intro q hq
      have := mul_le_mul_of_nonneg_left (cR_le (q := q) (b := b) (by omega)) hLp.le
      rw [mul_div_assoc'] at this
      rwa [mul_comm 2 (L:ℝ)]
    set R := V.filter (fun q => ∀ r ∈ V, ¬ r ∣ q + 1) with hR
    obtain ⟨s, mn, hk, hmn, hmin, hsum⟩ := tot_spec X hi b fl y h5 (fun q => (L:ℝ) * cR q b)
      (fun q hq h => cR_le_cc (by omega))
      (fun q hq => by
        refine (hcf q hq).trans (le_trans ?_ hfl')
        exact div_le_div_of_nonneg_left (by positivity) hhi (by exact_mod_cast (by omega : hi ≤ q - 1)))
      (fun M hM => by
        have e := mers_sum M hi (by omega) hM
        have : ∑ q ∈ M, (L:ℝ) * cR q b ≤ L * ∑ q ∈ M, (2 / ((q-1:ℕ):ℝ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (cR_le (by have := (hM q hq).1; omega)) hLp.le
        have e2 := mul_le_mul_of_nonneg_left e hLp.le
        have e3 : (L:ℝ) * (4 / hi) = 2 * (2 * L / hi) := by ring
        exact this.trans (by linarith))
      D G 0 (hi+1) _ R hG (fun u hu => S.Up u ((hD u).mp hu))
      (fun q hq => by
        obtain ⟨hqV, hr⟩ := Finset.mem_filter.mp hq
        exact ⟨S.root h5 hD hqV hr, hy q hqV⟩)
      (fun u hu q hq q' hq' => by
        obtain ⟨u1, u2, u3⟩ := S.Up u ((hD u).mp hu)
        exact S.one u u1 u2 u3 q (Finset.mem_filter.mp hq).1 q' (Finset.mem_filter.mp hq').1)
      (by
        rw [Finset.card_eq_sum_ones]
        refine le_trans ?_ S.three
        refine le_trans (Finset.sum_le_sum (g := fun q => (q+1).factorization 3) fun q hq => ?_)
          (Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
        exact Nat.prime_three.factorization_pos_of_dvd (by omega) (Finset.mem_filter.mp hq).2) h'
    simp only [cd_eq, bltt, nmul, nadd, nsub] at hk
    by_cases hok : den * (L + 1) < num * (L - s)
    · refine final_contra ha (fun q hq => (S.pr q hq).1.pos) hE ?_ hok
      have hc := chain_sum b V (fun q hq => ⟨(S.pr q hq).1, by have := (S.pr q hq).2.1; omega⟩)
        (fun m hm q hq q' hq' => S.one m (S.pr m hm).1 (by have := (S.pr m hm).2.1; omega) (by have := (S.pr m hm).2.1; omega) q hq q' hq')
        (fun hb q hq hd => by
          have h1 := Finset.single_le_sum (f := fun q => (q+1).factorization 3) (fun _ _ => Nat.zero_le _) hq
          have h2 := S.three
          have h3 := Nat.prime_three.factorization_pos_of_dvd (by omega : q + 1 ≠ 0) hd
          have h4 : (q+1).factorization 3 ≤ _ := h1
          omega)
      have h1 := mul_le_mul_of_nonneg_left hc hLp.le
      rw [Finset.mul_sum (V.filter _)] at h1
      simp only [Nat.cast_zero, zero_add] at hsum
      rw [← hR] at h1
      exact h1.trans hsum
    · rw [if_neg hok] at hk
      by_cases h1 : mn.ble hi = true
      swap
      · rw [if_neg h1] at hk; exact absurd hk (by simp)
      rw [if_pos h1] at hk
      rw [Nat.ble_eq] at h1
      · have hmnV : ∀ v ∈ V, mn ≤ v := by
          intro v hv
          obtain ⟨q, hqV, hqm⟩ := V.exists_min_image id ⟨v, hv⟩
          have hqv : q ≤ v := hqm v hv
          by_cases hqh : q ≤ hi
          · refine (hmin q (Finset.mem_filter.mpr ⟨hqV, fun r hr hd => ?_⟩) hqh).trans hqv
            have h6 : q ≤ r := hqm r hr
            have h7 := Nat.le_of_dvd (by omega) hd
            have hq5 := (S.pr q hqV).2.1
            rcases (by omega : r = q ∨ r = q + 1) with rfl | rfl
            · have : r ∣ 1 := (Nat.dvd_add_right (dvd_refl r)).mp hd
              exact (S.pr r hr).1.one_lt.ne' (Nat.dvd_one.mp this)
            · have o1 := (S.pr q hqV).1.eq_two_or_odd.resolve_left (by omega)
              have o2 := (S.pr _ hr).1.eq_two_or_odd.resolve_left (by omega)
              omega
          · omega
        have goOn : ∀ z, (∀ v ∈ V, z < v) → br bad hi fl b num den G child f z = true → False := ih
        have hmnX : mn ∈ V ∨ ((∀ v ∈ V, mn < v)) := by
          by_cases hin : mn ∈ V
          · exact Or.inl hin
          · exact Or.inr fun v hv => lt_of_le_of_ne (hmnV v hv) (fun h => hin (h ▸ hv))
        by_cases h2 : (if mn.ble 1000 = true then mem mn bad else cpos mn) = true
        · rw [if_pos h2] at hk
          rcases hmnX with hin | hgt
          · split_ifs at h2
            · exact (S.pr mn hin).2.2 (mem_sound _ _ h2)
            · exact cpos_sound h2 (S.pr mn hin).1
          · exact goOn mn hgt hk
        · rw [if_neg h2] at hk
          by_cases h3 : child mn = true
          · rw [if_pos h3] at hk
            rcases hmnX with hin | hgt
            · exact hchild mn hin hmnV h3
            · exact goOn mn hgt hk
          · rw [if_neg h3] at hk; exact absurd hk (by simp)

theorem node_spec {bad : Ls} {base : Ls → ℕ → ℕ → ℕ → ℕ → Bool} {a : ℕ} (ha : 90 ≤ a)
    (hbase : ∀ (U : Ls) (b X num den : ℕ) (V : Finset ℕ), 5 ≤ X → St bad V U b X → 0 < den →
      den * ((2 ^ a + 1) * ∏ q ∈ V, (q + 1)) = num * (2 ^ a * ∏ q ∈ V, q) → base U b X num den = true → False) : ∀ (f : ℕ) (U : Ls) (b X num den : ℕ) (V : Finset ℕ),
    5 ≤ X → St bad V U b X → 0 < den →
    den * ((2 ^ a + 1) * ∏ q ∈ V, (q + 1)) = num * (2 ^ a * ∏ q ∈ V, q) →
    node bad base f U b X num den = true → False := by
  intro f
  induction f with
  | zero => intro U b X num den V x1 x2 x3 x4 h; exact hbase U b X num den V x1 x2 x3 x4 h
  | succ f ih =>
    intro U b X num den V h5 S hd hE h
    have h' : cd (base U b X num den) true (cd (Nat.ble num den) true
        (sq (Nat.add X (Nat.div (Nat.mul (Nat.mul 8 (Nat.add (Nat.mul 2 (Nat.add (len U) b)) 4)) den) (Nat.sub num den))) fun hi =>
         sq (Nat.add (Nat.div (Nat.mul 2 L) hi) 1) fun fl =>
         sq (Nat.add X 1) fun X1 => sq (Nat.add hi 1) fun H =>
         g0 X1 H b 1 It.nil fun m => g3 X1 H b b 1 It.nil fun t =>
         toks X1 H b U (Ls.cons 1 Ls.nil) (Gs.nil m t) fun G =>
         br bad hi fl b num den G (fun q =>
            sq (Nat.mul num q) fun num' => sq (Nat.mul den (Nat.add q 1)) fun den' =>
            d3 b (Nat.add q 1) b fun b' =>
            filt (Nat.add q 1) U Ls.nil fun U' => rev (Ls.cons q U') Ls.nil fun U'' => node bad base f U'' b' q num' den') 400 X)) = true := h
    by_cases hbs : base U b X num den = true
    · exact hbase U b X num den V h5 S hd hE hbs
    rw [cd_eq, if_neg hbs] at h'
    by_cases hle : num ≤ den
    · have hQ : 0 < ∏ q ∈ V, q := Finset.prod_pos fun q hq => (S.pr q hq).1.pos
      have hQ2 : ∏ q ∈ V, q ≤ ∏ q ∈ V, (q + 1) := Finset.prod_le_prod' fun q _ => by omega
      have h2 : 0 < 2 ^ a := by positivity
      have : num * (2 ^ a * ∏ q ∈ V, q) < den * ((2 ^ a + 1) * ∏ q ∈ V, (q + 1)) := by
        calc num * (2 ^ a * ∏ q ∈ V, q) ≤ den * (2 ^ a * ∏ q ∈ V, q) := Nat.mul_le_mul_right _ hle
          _ < den * ((2 ^ a + 1) * ∏ q ∈ V, q) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (by omega) hQ) hd
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hQ2)
      omega
    · simp only [cd_eq, Nat.ble_eq, if_neg hle, sq_eq, nadd, nmul, ndiv, nsub] at h'
      obtain ⟨m, hm, -, hm1⟩ := g0_spec h'
      obtain ⟨t, ht, -, ht1⟩ := g3_spec _ _ _ _ _ _ _ hm
      set hi := X + (8 * (2 * (len U + b) + 4) * den) / (num - den) with hhi
      have hB : Base (X+1) (hi+1) b m t :=
        ⟨fun e he hX hH hr h3 => hm1 e he (by norm_num) hX hH hr h3,
         fun e j he hj hjb hX hH hr => ht1 e j he hj hjb hX hH hr⟩
      obtain ⟨D, G, hk, hG, hD⟩ := toks_spec (X+1) (hi+1) b U [] (Ls.cons 1 Ls.nil) (Gs.nil m t) _
        (fun u hu => (S.Up u hu).1) (fun u hu => by simp at hu) hB
        (fun s hs _ => by
          have : s = 1 := by
            by_contra hne
            obtain ⟨r, hr, hrs⟩ := Nat.exists_prime_and_dvd hne
            simpa using hs.2 r hr hrs
          exact Or.inl this) ht
      refine br_spec h5 (Nat.le_add_right _ _) le_rfl S ha hG (fun x => by rw [hD]; simp) hE ?_ 400 X
        (fun v hv => (S.pr v hv).2.1) hk
      intro q hq hmin hc
      try simp only [sq_eq] at hc
      obtain ⟨b', hc, hb'⟩ := d3_spec _ _ _ _ (by omega) hc
      obtain ⟨U1, hc, hU1⟩ := filt_spec _ _ _ _ hc
      obtain ⟨U2, hc, hU2⟩ := rev_spec _ _ _ hc
      refine ih U2 b' q _ _ (V.erase q) (by have := (S.pr q hq).2.1; omega)
        (S.child h5 hq hmin hb' fun x => by rw [hU2]; simp only [memL, hU1]; tauto) (by positivity) ?_ hc
      rw [← Finset.mul_prod_erase V (fun q => q) hq, ← Finset.mul_prod_erase V (fun q => q + 1) hq] at hE
      calc den * (q + 1) * ((2 ^ a + 1) * ∏ q ∈ V.erase q, (q + 1))
          = den * ((2 ^ a + 1) * ((q + 1) * ∏ q ∈ V.erase q, (q + 1))) := by ring
        _ = num * (2 ^ a * (q * ∏ q ∈ V.erase q, q)) := hE
        _ = _ := by ring

noncomputable section
def lseq (A : Ls) : Ls → Bool :=
  Ls.rec (motive := fun _ => Ls → Bool) (fun B => Ls.rec (motive := fun _ => Bool) true (fun _ _ _ => false) B)
    (fun a _ ih B => Ls.rec (motive := fun _ => Bool) false (fun b t _ => cd (Nat.beq a b) (ih t) false) B) A
end
theorem lseq_sound (A : Ls) : ∀ B, lseq A B = true → A = B := by
  induction A with
  | nil => intro B h; cases B with
    | nil => rfl
    | cons b t => exact absurd h (by change ¬ (false = true); decide)
  | cons a A ih => intro B h; cases B with
    | nil => exact absurd h (by change ¬ (false = true); decide)
    | cons b t =>
      have h' : cd (Nat.beq a b) (lseq A t) false = true := h
      simp only [cd_eq, beqq] at h'
      split_ifs at h' with h1
      rw [h1, ih t h']
inductive Sts : Type where
  | nil : Sts
  | cons (U : Ls) (b X num den : ℕ) (t : Sts) : Sts
noncomputable def look (K : Sts) (U : Ls) (b X num den : ℕ) : Bool :=
  Sts.rec (motive := fun _ => Bool) false (fun U' b' X' num' den' _ ih =>
    cd (Nat.beq num num') (cd (Nat.beq den den') (cd (Nat.beq X X') (cd (Nat.beq b b') (lseq U U') false) false) false) ih) K
def nob (_ : Ls) (_ _ _ _ : ℕ) : Bool := false
def Good (bad : Ls) (a : ℕ) (U : Ls) (b X num den : ℕ) : Prop := ∀ V : Finset ℕ, 5 ≤ X → St bad V U b X → 0 < den →
  den * ((2 ^ a + 1) * ∏ q ∈ V, (q + 1)) = num * (2 ^ a * ∏ q ∈ V, q) → False
def AllG (bad : Ls) (a : ℕ) : Sts → Prop
  | .nil => True
  | .cons U b X num den t => Good bad a U b X num den ∧ AllG bad a t
theorem look_sound {bad : Ls} {a : ℕ} (K : Sts) (hK : AllG bad a K) (U : Ls) (b X num den : ℕ)
    (h : look K U b X num den = true) : Good bad a U b X num den := by
  induction K with
  | nil => exact absurd h (by change ¬ (false = true); decide)
  | cons U' b' X' num' den' t ih =>
    have h' : cd (Nat.beq num num') (cd (Nat.beq den den') (cd (Nat.beq X X') (cd (Nat.beq b b') (lseq U U') false) false) false) (look t U b X num den) = true := h
    simp only [cd_eq, beqq] at h'
    split_ifs at h' with h1 h2 h3 h4
    · rw [h1, h2, h3, h4, lseq_sound _ _ h']; exact hK.1
    · exact ih hK.2 h'
theorem good_of_node {bad : Ls} {a : ℕ} (ha : 90 ≤ a) {f : ℕ} {U : Ls} {b X num den : ℕ}
    (h : node bad nob f U b X num den = true) : Good bad a U b X num den :=
  fun V x1 x2 x3 x4 => node_spec ha (fun _ _ _ _ _ _ _ _ _ _ h => absurd h (by unfold nob; simp)) f U b X num den V x1 x2 x3 x4 h
theorem good_of_nodeK {bad : Ls} {a : ℕ} (ha : 90 ≤ a) (K : Sts) (hK : AllG bad a K) {f : ℕ} {U : Ls} {b X num den : ℕ}
    (h : node bad (look K) f U b X num den = true) : Good bad a U b X num den :=
  fun V x1 x2 x3 x4 => node_spec ha (fun U b X num den V x1 x2 x3 x4 h => look_sound K hK U b X num den h V x1 x2 x3 x4) f U b X num den V x1 x2 x3 x4 h

theorem setup1 {P : Finset ℕ} {A B : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : A * ∏ p ∈ P, (p + 1) = B * ∏ p ∈ P, p) {q r : ℕ} (hq : q ∈ P) (hr : r.Prime) (hd : r ∣ q + 1) :
    r ∣ B ∨ r ∈ P := by
  have : r ∣ B * ∏ p ∈ P, p := hE ▸ Dvd.dvd.mul_left (hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hq)) A
  rcases (Nat.Prime.dvd_mul hr).mp this with h | h
  · exact Or.inl h
  · obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp h
    exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr (hP p hp)).mp hd ▸ hp)

theorem sqf_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {r : ℕ} (hr : r.Prime) : ¬ r * r ∣ ∏ p ∈ P, p := by
  intro h
  have hrP : r ∈ P := by
    obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp ((Dvd.intro_left r rfl).trans h)
    exact (Nat.prime_dvd_prime_iff_eq hr (hP p hp)).mp hd ▸ hp
  rw [← Finset.mul_prod_erase P (fun p => p) hrP] at h
  have h2 := Nat.dvd_of_mul_dvd_mul_left hr.pos h
  obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp h2
  exact Finset.ne_of_mem_erase hp ((Nat.prime_dvd_prime_iff_eq hr (hP p (Finset.mem_of_mem_erase hp))).mp hd).symm

theorem setup2 {P : Finset ℕ} {A B : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : A * ∏ p ∈ P, (p + 1) = B * ∏ p ∈ P, p) {r : ℕ} (hr : r.Prime) (hB : ¬ r ∣ B) :
    ¬ r * r ∣ ∏ p ∈ P, (p + 1) := by
  intro h
  have h1 : r * r ∣ B * ∏ p ∈ P, p := hE ▸ Dvd.dvd.mul_left h A
  have hc : Nat.Coprime (r * r) B := by
    have := (Nat.Prime.coprime_iff_not_dvd hr).mpr hB
    exact Nat.Coprime.mul_left this this
  exact sqf_prod hP hr (hc.dvd_of_dvd_mul_left h1)

theorem setup3 {P : Finset ℕ} {A B : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : A * ∏ p ∈ P, (p + 1) = B * ∏ p ∈ P, p) {r q q' : ℕ} (hr : r.Prime) (hB : ¬ r ∣ B)
    (hq : q ∈ P) (hq' : q' ∈ P) (h1 : r ∣ q + 1) (h2 : r ∣ q' + 1) : q = q' := by
  by_contra hne
  refine setup2 hP hE hr hB ?_
  rw [← Finset.mul_prod_erase P (fun p => p + 1) hq]
  exact mul_dvd_mul h1 (h2.trans (Finset.dvd_prod_of_mem (fun p => p + 1) (Finset.mem_erase.mpr ⟨fun h => hne h.symm, hq'⟩)))

theorem setup4 {P : Finset ℕ} {A B : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : A * ∏ p ∈ P, (p + 1) = B * ∏ p ∈ P, p) {r q : ℕ} (hr : r.Prime) (hB : ¬ r ∣ B)
    (hq : q ∈ P) : ¬ r * r ∣ q + 1 := fun h =>
  setup2 hP hE hr hB (h.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hq))

theorem not_dvd_B {r a m : ℕ} (hr : r.Prime) (h2 : r ≠ 2) (hm : ¬ r ∣ m) : ¬ r ∣ 2 ^ (a + 1) * m := by
  intro h
  rcases (Nat.Prime.dvd_mul hr).mp h with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
  · exact hm h

/-- passing from P to V = P \ C -/
theorem mkSt {bad : Ls} {P C : Finset ℕ} {A m a b X : ℕ} {U : Ls} {Bt : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : A * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * m * ∏ p ∈ P, p) (hC : C ⊆ P)
    (hm : ∀ r, r.Prime → r ∣ m → r = 3 ∨ ∀ q ∈ P, ¬ r ∣ q + 1)
    (hX : ∀ q ∈ P, q ∉ C → X < q ∧ ¬ memL bad q)
    (hUC : ∀ c ∈ C, memL U c ∨ (∃ c' ∈ C, c ∣ c' + 1) ∨ ∀ q ∈ P, q ∉ C → ¬ c ∣ q + 1)
    (hU : ∀ u, memL U u → u.Prime ∧ u ≠ 2 ∧ u ≠ 3)
    (hC3 : ∀ c ∈ C, c ≠ 2 ∧ c ≠ 3 ∧ ¬ c ∣ m)
    (hthree : ∑ q ∈ P, (q + 1).factorization 3 ≤ Bt)
    (hb : Bt ≤ b + ∑ q ∈ C, (q + 1).factorization 3) : St bad (P \ C) U b X := by
  have hm' : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → ∀ q ∈ P, r ∣ q + 1 → ¬ r ∣ 2 ^ (a+1) * m := by
    intro r hr h2 h3 q hq hd
    refine not_dvd_B hr h2 fun h => ?_
    rcases hm r hr h with h | h
    · exact h3 h
    · exact h q hq hd
  refine ⟨?_, ?_, ?_, ?_, ?_, hU⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hq
    exact ⟨hP q h1, hX q h1 h2⟩
  · intro q hq r hr hd
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hq
    by_cases r2 : r = 2
    · exact Or.inl r2
    by_cases r3 : r = 3
    · exact Or.inr (Or.inl r3)
    refine Or.inr (Or.inr ?_)
    have hB := hm' r hr r2 r3 q h1 hd
    rcases setup1 hP hE h1 hr hd with h | h
    · exact absurd h hB
    · by_cases hrC : r ∈ C
      · rcases hUC r hrC with h | ⟨c', hc', hd'⟩ | h
        · exact Or.inl h
        · exact absurd (setup3 hP hE hr hB h1 (hC hc') hd hd' ▸ hc') h2
        · exact absurd hd (h q h1 h2)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨h, hrC⟩)
  · intro r hr r2 r3 q hq q' hq' hd hd'
    exact setup3 hP hE hr (hm' r hr r2 r3 q (Finset.mem_sdiff.mp hq).1 hd) (Finset.mem_sdiff.mp hq).1 (Finset.mem_sdiff.mp hq').1 hd hd'
  · intro r hr r2 r3 q hq hd
    have h1 := (Finset.mem_sdiff.mp hq).1
    exact setup4 hP hE hr (hm' r hr r2 r3 q h1 ((Dvd.intro_left r rfl).trans hd)) h1 hd
  · rw [← Finset.sum_sdiff hC] at hthree
    omega

theorem fac3 (n k : ℕ) (h : ¬ 3 ∣ k) (hn : n = 3 * k) : n.factorization 3 = 1 := by
  subst hn
  have hk : k ≠ 0 := by rintro rfl; simp at h
  rw [Nat.factorization_mul (by norm_num) hk, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h,
    Nat.Prime.factorization Nat.prime_three]
  simp
def BAD : Ls := (Ls.cons 5 (Ls.cons 19 (Ls.cons 23 (Ls.cons 37 (Ls.cons 47 (Ls.cons 7 (Ls.cons 17 (Ls.cons 67 (Ls.cons 83 (Ls.cons 331 (Ls.cons 661 (Ls.cons 257 (Ls.cons 43 (Ls.cons 11 (Ls.cons 31 Ls.nil)))))))))))))))
noncomputable def K0 : Sts := Sts.nil
set_option maxRecDepth 1000000 in
theorem ck0 : node BAD (look K0) 60 (Ls.cons 37 (Ls.cons 47 (Ls.cons 127 (Ls.cons 283 (Ls.cons 367 (Ls.cons 383 Ls.nil)))))) 0 383 99549171265459761693 99284105585196269568 = true := by decide +kernel
theorem gd0 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 37 (Ls.cons 47 (Ls.cons 127 (Ls.cons 283 (Ls.cons 367 (Ls.cons 383 Ls.nil)))))) 0 383 99549171265459761693 99284105585196269568 := good_of_nodeK ha K0 (True.intro) ck0
noncomputable def K1 : Sts := (Sts.cons (Ls.cons 37 (Ls.cons 47 (Ls.cons 127 (Ls.cons 283 (Ls.cons 367 (Ls.cons 383 Ls.nil)))))) 0 383 99549171265459761693 99284105585196269568 Sts.nil)
set_option maxRecDepth 1000000 in
theorem ck1 : node BAD (look K1) 60 (Ls.cons 23 (Ls.cons 37 (Ls.cons 47 (Ls.cons 71 Ls.nil)))) 1 71 19705281993 19327352832 = true := by decide +kernel
theorem gd1 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 23 (Ls.cons 37 (Ls.cons 47 (Ls.cons 71 Ls.nil)))) 1 71 19705281993 19327352832 := good_of_nodeK ha K1 (And.intro (gd0 ha) (True.intro)) ck1
noncomputable def K2 : Sts := Sts.nil
set_option maxRecDepth 1000000 in
theorem ck2 : node BAD (look K2) 60 (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 383 (Ls.cons 547 (Ls.cons 16381 (Ls.cons 131071 (Ls.cons 524287 Ls.nil)))))))) 1 524287 680942737655417038545603190483784672247 680940470312702487491477430899790839808 = true := by decide +kernel
theorem gd2 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 383 (Ls.cons 547 (Ls.cons 16381 (Ls.cons 131071 (Ls.cons 524287 Ls.nil)))))))) 1 524287 680942737655417038545603190483784672247 680940470312702487491477430899790839808 := good_of_nodeK ha K2 (True.intro) ck2
noncomputable def K3 : Sts := Sts.nil
set_option maxRecDepth 1000000 in
theorem ck3 : node BAD (look K3) 60 (Ls.cons 47 (Ls.cons 383 (Ls.cons 547 (Ls.cons 8191 (Ls.cons 18541 Ls.nil))))) 1 18541 11215732273940888246121299271 11215508209482558604069306368 = true := by decide +kernel
theorem gd3 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 47 (Ls.cons 383 (Ls.cons 547 (Ls.cons 8191 (Ls.cons 18541 Ls.nil))))) 1 18541 11215732273940888246121299271 11215508209482558604069306368 := good_of_nodeK ha K3 (True.intro) ck3
noncomputable def K4 : Sts := (Sts.cons (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 383 (Ls.cons 547 (Ls.cons 16381 (Ls.cons 131071 (Ls.cons 524287 Ls.nil)))))))) 1 524287 680942737655417038545603190483784672247 680940470312702487491477430899790839808 (Sts.cons (Ls.cons 47 (Ls.cons 383 (Ls.cons 547 (Ls.cons 8191 (Ls.cons 18541 Ls.nil))))) 1 18541 11215732273940888246121299271 11215508209482558604069306368 Sts.nil))
set_option maxRecDepth 1000000 in
theorem ck4 : node BAD (look K4) 60 (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 383 (Ls.cons 547 (Ls.cons 8191 Ls.nil)))))) 1 8191 604915175769423884694531 604870467559193107759104 = true := by decide +kernel
theorem gd4 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 383 (Ls.cons 547 (Ls.cons 8191 Ls.nil)))))) 1 8191 604915175769423884694531 604870467559193107759104 := good_of_nodeK ha K4 (And.intro (gd2 ha) (And.intro (gd3 ha) (True.intro))) ck4
noncomputable def K5 : Sts := (Sts.cons (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 383 (Ls.cons 547 (Ls.cons 8191 Ls.nil)))))) 1 8191 604915175769423884694531 604870467559193107759104 Sts.nil)
set_option maxRecDepth 1000000 in
theorem ck5 : node BAD (look K5) 60 (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 137 (Ls.cons 383 Ls.nil))))) 1 383 135011333786430303 134738552914182144 = true := by decide +kernel
theorem gd5 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 137 (Ls.cons 383 Ls.nil))))) 1 383 135011333786430303 134738552914182144 := good_of_nodeK ha K5 (And.intro (gd4 ha) (True.intro)) ck5
noncomputable def K6 : Sts := Sts.nil
set_option maxRecDepth 1000000 in
theorem ck6 : node BAD (look K6) 60 (Ls.cons 73 (Ls.cons 127 (Ls.cons 1093 (Ls.cons 6007 (Ls.cons 6143 (Ls.cons 8191 Ls.nil)))))) 1 8191 47840306371429102784209244027885751 47835184139099959300675511733190656 = true := by decide +kernel
theorem gd6 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 73 (Ls.cons 127 (Ls.cons 1093 (Ls.cons 6007 (Ls.cons 6143 (Ls.cons 8191 Ls.nil)))))) 1 8191 47840306371429102784209244027885751 47835184139099959300675511733190656 := good_of_nodeK ha K6 (True.intro) ck6
noncomputable def K7 : Sts := (Sts.cons (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 137 (Ls.cons 383 Ls.nil))))) 1 383 135011333786430303 134738552914182144 (Sts.cons (Ls.cons 73 (Ls.cons 127 (Ls.cons 1093 (Ls.cons 6007 (Ls.cons 6143 (Ls.cons 8191 Ls.nil)))))) 1 8191 47840306371429102784209244027885751 47835184139099959300675511733190656 Sts.nil))
set_option maxRecDepth 1000000 in
theorem ck7 : node BAD (look K7) 60 (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 137 Ls.nil)))) 2 137 352510009886241 350881648214016 = true := by decide +kernel
theorem gd7 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 137 Ls.nil)))) 2 137 352510009886241 350881648214016 := good_of_nodeK ha K7 (And.intro (gd5 ha) (And.intro (gd6 ha) (True.intro))) ck7
noncomputable def K8 : Sts := Sts.nil
set_option maxRecDepth 1000000 in
theorem ck8 : node BAD (look K8) 60 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 281 (Ls.cons 367 Ls.nil))))) 1 367 50682337662787078401 50661695895732486144 = true := by decide +kernel
theorem gd8 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 281 (Ls.cons 367 Ls.nil))))) 1 367 50682337662787078401 50661695895732486144 := good_of_nodeK ha K8 (True.intro) ck8
noncomputable def K9 : Sts := Sts.nil
set_option maxRecDepth 1000000 in
theorem ck9 : node BAD (look K9) 60 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 751 (Ls.cons 98047 Ls.nil)))))) 1 98047 5086550246053679150202755271 5086492630205213492681637888 = true := by decide +kernel
theorem gd9 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 751 (Ls.cons 98047 Ls.nil)))))) 1 98047 5086550246053679150202755271 5086492630205213492681637888 := good_of_nodeK ha K9 (True.intro) ck9
noncomputable def K10 : Sts := Sts.nil
set_option maxRecDepth 1000000 in
theorem ck10 : node BAD (look K10) 60 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 383 (Ls.cons 751 (Ls.cons 131071 (Ls.cons 149503 Ls.nil))))))) 1 149503 1016589335513650775646632496932409 1016582007893823816869598701027328 = true := by decide +kernel
theorem gd10 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 383 (Ls.cons 751 (Ls.cons 131071 (Ls.cons 149503 Ls.nil))))))) 1 149503 1016589335513650775646632496932409 1016582007893823816869598701027328 := good_of_nodeK ha K10 (True.intro) ck10
noncomputable def K11 : Sts := Sts.nil
set_option maxRecDepth 1000000 in
theorem ck11 : node BAD (look K11) 60 (Ls.cons 47 (Ls.cons 73 (Ls.cons 367 (Ls.cons 8191 (Ls.cons 12241 (Ls.cons 388111 Ls.nil)))))) 1 388111 77111609432669128294786186639039660775595993 77111385482573085032973980877272366073249792 = true := by decide +kernel
theorem gd11 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 47 (Ls.cons 73 (Ls.cons 367 (Ls.cons 8191 (Ls.cons 12241 (Ls.cons 388111 Ls.nil)))))) 1 388111 77111609432669128294786186639039660775595993 77111385482573085032973980877272366073249792 := good_of_nodeK ha K11 (True.intro) ck11
noncomputable def K12 : Sts := Sts.nil
set_option maxRecDepth 1000000 in
theorem ck12 : node BAD (look K12) 60 (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 8191 (Ls.cons 391711 Ls.nil))))))) 1 391711 77826873349325983838332312030746009677822793 77826645479010358567723502487421448085307392 = true := by decide +kernel
theorem gd12 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 8191 (Ls.cons 391711 Ls.nil))))))) 1 391711 77826873349325983838332312030746009677822793 77826645479010358567723502487421448085307392 := good_of_nodeK ha K12 (True.intro) ck12
noncomputable def K13 : Sts := (Sts.cons (Ls.cons 47 (Ls.cons 73 (Ls.cons 367 (Ls.cons 8191 (Ls.cons 12241 (Ls.cons 388111 Ls.nil)))))) 1 388111 77111609432669128294786186639039660775595993 77111385482573085032973980877272366073249792 (Sts.cons (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 8191 (Ls.cons 391711 Ls.nil))))))) 1 391711 77826873349325983838332312030746009677822793 77826645479010358567723502487421448085307392 Sts.nil))
set_option maxRecDepth 1000000 in
theorem ck13 : node BAD (look K13) 60 (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 8191 (Ls.cons 12241 Ls.nil))))))) 1 12241 198684421293570984318368164362874695063 198683332343687092985978225041411670016 = true := by decide +kernel
theorem gd13 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 8191 (Ls.cons 12241 Ls.nil))))))) 1 12241 198684421293570984318368164362874695063 198683332343687092985978225041411670016 := good_of_nodeK ha K13 (And.intro (gd11 ha) (And.intro (gd12 ha) (True.intro))) ck13
noncomputable def K14 : Sts := Sts.nil
set_option maxRecDepth 1000000 in
theorem ck14 : node BAD (look K14) 60 (Ls.cons 367 (Ls.cons 6121 (Ls.cons 8191 (Ls.cons 13723 (Ls.cons 131071 (Ls.cons 388111 Ls.nil)))))) 1 388111 11330747088782393386486708916838042735208027786509 11330700673145339770085732412195324056456373731328 = true := by decide +kernel
theorem gd14 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 367 (Ls.cons 6121 (Ls.cons 8191 (Ls.cons 13723 (Ls.cons 131071 (Ls.cons 388111 Ls.nil)))))) 1 388111 11330747088782393386486708916838042735208027786509 11330700673145339770085732412195324056456373731328 := good_of_nodeK ha K14 (True.intro) ck14
noncomputable def K15 : Sts := (Sts.cons (Ls.cons 367 (Ls.cons 6121 (Ls.cons 8191 (Ls.cons 13723 (Ls.cons 131071 (Ls.cons 388111 Ls.nil)))))) 1 388111 11330747088782393386486708916838042735208027786509 11330700673145339770085732412195324056456373731328 Sts.nil)
set_option maxRecDepth 1000000 in
theorem ck15 : node BAD (look K15) 60 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 6121 (Ls.cons 8191 (Ls.cons 13723 Ls.nil)))))) 1 13723 222738854130518308782041199211806996189 222735668443453819975458679992512151552 = true := by decide +kernel
theorem gd15 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 6121 (Ls.cons 8191 (Ls.cons 13723 Ls.nil)))))) 1 13723 222738854130518308782041199211806996189 222735668443453819975458679992512151552 := good_of_nodeK ha K15 (And.intro (gd14 ha) (True.intro)) ck15
noncomputable def K16 : Sts := (Sts.cons (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 8191 (Ls.cons 12241 Ls.nil))))))) 1 12241 198684421293570984318368164362874695063 198683332343687092985978225041411670016 (Sts.cons (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 6121 (Ls.cons 8191 (Ls.cons 13723 Ls.nil)))))) 1 13723 222738854130518308782041199211806996189 222735668443453819975458679992512151552 Sts.nil))
set_option maxRecDepth 1000000 in
theorem ck16 : node BAD (look K16) 60 (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 6121 (Ls.cons 8191 Ls.nil))))))) 1 8191 16231061293486723659698404081600743 16229646491070665984804625473077248 = true := by decide +kernel
theorem gd16 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 6121 (Ls.cons 8191 Ls.nil))))))) 1 8191 16231061293486723659698404081600743 16229646491070665984804625473077248 := good_of_nodeK ha K16 (And.intro (gd13 ha) (And.intro (gd15 ha) (True.intro))) ck16
noncomputable def K17 : Sts := Sts.nil
set_option maxRecDepth 1000000 in
theorem ck17 : node BAD (look K17) 60 (Ls.cons 47 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 9343 (Ls.cons 12241 Ls.nil)))))) 1 12241 226627829098502466913260134250071819799 226623175954518090437131412937860186112 = true := by decide +kernel
theorem gd17 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 47 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 9343 (Ls.cons 12241 Ls.nil)))))) 1 12241 226627829098502466913260134250071819799 226623175954518090437131412937860186112 := good_of_nodeK ha K17 (True.intro) ck17
noncomputable def K18 : Sts := (Sts.cons (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 6121 (Ls.cons 8191 Ls.nil))))))) 1 8191 16231061293486723659698404081600743 16229646491070665984804625473077248 (Sts.cons (Ls.cons 47 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 9343 (Ls.cons 12241 Ls.nil)))))) 1 12241 226627829098502466913260134250071819799 226623175954518090437131412937860186112 Sts.nil))
set_option maxRecDepth 1000000 in
theorem ck18 : node BAD (look K18) 60 (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 6121 Ls.nil)))))) 1 6121 1981572615490992999596923950873 1981158018929524656348220882944 = true := by decide +kernel
theorem gd18 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 6121 Ls.nil)))))) 1 6121 1981572615490992999596923950873 1981158018929524656348220882944 := good_of_nodeK ha K18 (And.intro (gd16 ha) (And.intro (gd17 ha) (True.intro))) ck18
noncomputable def K19 : Sts := (Sts.cons (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 6121 Ls.nil)))))) 1 6121 1981572615490992999596923950873 1981158018929524656348220882944 Sts.nil)
set_option maxRecDepth 1000000 in
theorem ck19 : node BAD (look K19) 60 (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 3061 Ls.nil)))))) 1 3061 323733477453192778891835313 323612874702633887021924352 = true := by decide +kernel
theorem gd19 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 3061 Ls.nil)))))) 1 3061 323733477453192778891835313 323612874702633887021924352 := good_of_nodeK ha K19 (And.intro (gd18 ha) (True.intro)) ck19
noncomputable def K20 : Sts := Sts.nil
set_option maxRecDepth 1000000 in
theorem ck20 : node BAD (look K20) 60 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 733 (Ls.cons 2251 Ls.nil))))) 1 2251 167547588936627352119151509 167484324282754272312950784 = true := by decide +kernel
theorem gd20 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 733 (Ls.cons 2251 Ls.nil))))) 1 2251 167547588936627352119151509 167484324282754272312950784 := good_of_nodeK ha K20 (True.intro) ck20
noncomputable def K21 : Sts := (Sts.cons (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 751 (Ls.cons 98047 Ls.nil)))))) 1 98047 5086550246053679150202755271 5086492630205213492681637888 (Sts.cons (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 383 (Ls.cons 751 (Ls.cons 131071 (Ls.cons 149503 Ls.nil))))))) 1 149503 1016589335513650775646632496932409 1016582007893823816869598701027328 (Sts.cons (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 (Ls.cons 3061 Ls.nil)))))) 1 3061 323733477453192778891835313 323612874702633887021924352 (Sts.cons (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 733 (Ls.cons 2251 Ls.nil))))) 1 2251 167547588936627352119151509 167484324282754272312950784 Sts.nil))))
set_option maxRecDepth 1000000 in
theorem ck21 : node BAD (look K21) 60 (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 Ls.nil))))) 2 367 180364190970772521 179651403885576192 = true := by decide +kernel
theorem gd21 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 Ls.nil))))) 2 367 180364190970772521 179651403885576192 := good_of_nodeK ha K21 (And.intro (gd9 ha) (And.intro (gd10 ha) (And.intro (gd19 ha) (And.intro (gd20 ha) (True.intro))))) ck21
noncomputable def K22 : Sts := Sts.nil
set_option maxRecDepth 1000000 in
theorem ck22 : node BAD (look K22) 60 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 1471 (Ls.cons 6121 (Ls.cons 8191 (Ls.cons 9007 Ls.nil))))))) 0 9007 329899824001551223442955371869395340375419 329819655014569645535166869485898541563904 = true := by decide +kernel
theorem gd22 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 1471 (Ls.cons 6121 (Ls.cons 8191 (Ls.cons 9007 Ls.nil))))))) 0 9007 329899824001551223442955371869395340375419 329819655014569645535166869485898541563904 := good_of_nodeK ha K22 (True.intro) ck22
noncomputable def K23 : Sts := Sts.nil
set_option maxRecDepth 1000000 in
theorem ck23 : node BAD (look K23) 60 (Ls.cons 23 (Ls.cons 73 (Ls.cons 191 (Ls.cons 751 (Ls.cons 761 (Ls.cons 3061 Ls.nil)))))) 0 3061 504134178290876453017034581929 503907456286962175208834727936 = true := by decide +kernel
theorem gd23 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 23 (Ls.cons 73 (Ls.cons 191 (Ls.cons 751 (Ls.cons 761 (Ls.cons 3061 Ls.nil)))))) 0 3061 504134178290876453017034581929 503907456286962175208834727936 := good_of_nodeK ha K23 (True.intro) ck23
noncomputable def K24 : Sts := (Sts.cons (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 1471 (Ls.cons 6121 (Ls.cons 8191 (Ls.cons 9007 Ls.nil))))))) 0 9007 329899824001551223442955371869395340375419 329819655014569645535166869485898541563904 (Sts.cons (Ls.cons 23 (Ls.cons 73 (Ls.cons 191 (Ls.cons 751 (Ls.cons 761 (Ls.cons 3061 Ls.nil)))))) 0 3061 504134178290876453017034581929 503907456286962175208834727936 Sts.nil))
set_option maxRecDepth 1000000 in
theorem ck24 : node BAD (look K24) 60 (Ls.cons 23 (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 383 Ls.nil)))))) 1 383 188227479950424729 187462334489296896 = true := by decide +kernel
theorem gd24 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 23 (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 383 Ls.nil)))))) 1 383 188227479950424729 187462334489296896 := good_of_nodeK ha K24 (And.intro (gd22 ha) (And.intro (gd23 ha) (True.intro))) ck24
noncomputable def K25 : Sts := Sts.nil
set_option maxRecDepth 1000000 in
theorem ck25 : node BAD (look K25) 60 (Ls.cons 73 (Ls.cons 127 (Ls.cons 281 (Ls.cons 733 (Ls.cons 3061 Ls.nil))))) 1 3061 349111809169981551029780078139 348874904734108244827573321728 = true := by decide +kernel
theorem gd25 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 73 (Ls.cons 127 (Ls.cons 281 (Ls.cons 733 (Ls.cons 3061 Ls.nil))))) 1 3061 349111809169981551029780078139 348874904734108244827573321728 := good_of_nodeK ha K25 (True.intro) ck25
noncomputable def K26 : Sts := (Sts.cons (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 137 Ls.nil)))) 2 137 352510009886241 350881648214016 (Sts.cons (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 281 (Ls.cons 367 Ls.nil))))) 1 367 50682337662787078401 50661695895732486144 (Sts.cons (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 367 Ls.nil))))) 2 367 180364190970772521 179651403885576192 (Sts.cons (Ls.cons 23 (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 (Ls.cons 191 (Ls.cons 383 Ls.nil)))))) 1 383 188227479950424729 187462334489296896 (Sts.cons (Ls.cons 73 (Ls.cons 127 (Ls.cons 281 (Ls.cons 733 (Ls.cons 3061 Ls.nil))))) 1 3061 349111809169981551029780078139 348874904734108244827573321728 Sts.nil)))))
set_option maxRecDepth 1000000 in
theorem ck26 : node BAD (look K26) 60 (Ls.cons 23 (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 Ls.nil)))) 3 127 2573065765593 2542620639232 = true := by decide +kernel
theorem gd26 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 23 (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 Ls.nil)))) 3 127 2573065765593 2542620639232 := good_of_nodeK ha K26 (And.intro (gd7 ha) (And.intro (gd8 ha) (And.intro (gd21 ha) (And.intro (gd24 ha) (And.intro (gd25 ha) (True.intro)))))) ck26
noncomputable def K27 : Sts := (Sts.cons (Ls.cons 23 (Ls.cons 37 (Ls.cons 47 (Ls.cons 71 Ls.nil)))) 1 71 19705281993 19327352832 (Sts.cons (Ls.cons 23 (Ls.cons 47 (Ls.cons 73 (Ls.cons 127 Ls.nil)))) 3 127 2573065765593 2542620639232 Sts.nil))
set_option maxRecDepth 1000000 in
theorem ck27 : node BAD (look K27) 60 (Ls.cons 23 (Ls.cons 37 (Ls.cons 47 Ls.nil))) 3 12 277539183 268435456 = true := by decide +kernel
theorem gd27 {a : ℕ} (ha : 90 ≤ a) : Good BAD a (Ls.cons 23 (Ls.cons 37 (Ls.cons 47 Ls.nil))) 3 12 277539183 268435456 := good_of_nodeK ha K27 (And.intro (gd1 ha) (And.intro (gd26 ha) (True.intro))) ck27
theorem mainB : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H2_R2.H1
  refine ⟨0, ?_⟩
  intro a R _ ha _ _ hR h257 hE h3 h5 h19 h23 h31 h37 h47
  exfalso
  have hP : ∀ p ∈ R, p.Prime := fun p hp => (hR p hp).1
  set C : Finset ℕ := {5, 19, 23, 37, 47} with hCd
  have hC : C ⊆ R := by
    intro x hx
    simp only [hCd, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hS : St BAD (R \ C) (Ls.cons 23 (Ls.cons 37 (Ls.cons 47 Ls.nil))) 3 12 := by
    refine mkSt (A := (2 ^ a + 1) * 2 ^ 18) (m := 3 ^ 6 * 257) (a := a) (Bt := 6) hP hE hC ?_ ?_ ?_ ?_ ?_ h3 ?_
    · intro r hr hd
      rcases (Nat.Prime.dvd_mul hr).mp hd with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow h))
      · have := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 257)).mp h
        subst this; exact Or.inr h257
    · intro q hq hqC
      obtain ⟨hp, h2, hno⟩ := hR q hq
      have q31 : q ≠ 31 := by rintro rfl; exact h31 hq
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hno
      simp only [hCd, Finset.mem_insert, Finset.mem_singleton, not_or] at hqC
      refine ⟨?_, ?_⟩
      · by_contra hlt
        have hlt : q ≤ 12 := by omega
        interval_cases q <;> first | omega | (exact absurd hp (by norm_num))
      · intro h
        simp only [BAD, memL, or_false] at h
        tauto
    · intro c hc
      simp only [hCd, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨19, by simp [hCd], by norm_num⟩)
      · exact Or.inr (Or.inl ⟨37, by simp [hCd], by norm_num⟩)
      · exact Or.inl (by simp [memL])
      · exact Or.inl (by simp [memL])
      · exact Or.inl (by simp [memL])
    · intro u hu
      simp only [memL, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> norm_num
    · intro c hc
      simp only [hCd, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · have e1 := fac3 (5+1) 2 (by norm_num) (by norm_num)
      have e2 := fac3 (23+1) 8 (by norm_num) (by norm_num)
      have e3 := fac3 (47+1) 16 (by norm_num) (by norm_num)
      rw [hCd]
      rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
        Finset.sum_insert (by norm_num), Finset.sum_singleton, e1, e2, e3]
      omega
  refine gd27 (a := a) (by omega) (R \ C) (by norm_num) hS (by norm_num) ?_
  rw [← Finset.prod_sdiff hC, ← Finset.prod_sdiff (f := fun p => p) hC] at hE
  have c1 : ∏ p ∈ C, (p + 1) = 6 * 20 * 24 * 38 * 48 := by rw [hCd]; simp
  have c2 : ∏ p ∈ C, p = 5 * 19 * 23 * 37 * 47 := by rw [hCd]; simp
  rw [c1, c2, pow_succ 2 a] at hE
  generalize ∏ p ∈ R \ C, (p + 1) = x at hE ⊢
  generalize ∏ p ∈ R \ C, p = y at hE ⊢
  generalize 2 ^ a = z at hE ⊢
  have hE2 : 268435456 * ((z + 1) * x) * 5130 = 277539183 * (z * y) * 5130 := by
    linarith
  exact Nat.eq_of_mul_eq_mul_right (by norm_num) hE2
end K
end OMA
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H2_R2.H1 := OMA.K.mainB
