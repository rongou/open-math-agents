import OMAReductions.R_oeis_a059958_R1_H2_R1

open Finset

private def witness : ℕ := 567969628457303709
private def cap : ℕ := witness*(witness+1)


private def allowed : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201]

private def nonsquare (value : ℕ) : Bool :=
  decide ((4*value+1).sqrt^2 ≠ 4*value+1)

private def search (test : ℕ → Bool) (bound : ℕ) : List ℕ → ℕ → ℕ → Bool
  | _, 0, acc => (List.range (bound/acc)).all fun i => test (acc*(i+1))
  | [], _+1, _ => true
  | p::ps, k+1, acc =>
    if bound < acc*((p::ps).take (k+1)).prod then true
    else search test bound ps k (acc*p) && search test bound ps (k+1) acc

private abbrev reject := search nonsquare

private theorem filterSound {p mask value : ℕ} (hp : 0 < p)
    (accepted : ∀ r : Fin p, mask.testBit (r.val ^ 2 % p) = true)
    (excluded : mask.testBit (value % p) = false) :
    value.sqrt ^ 2 ≠ value := by
  intro equality
  have observed := accepted ⟨value.sqrt % p, Nat.mod_lt _ hp⟩
  have same : (value.sqrt % p) ^ 2 % p = value % p := by
    rw [← Nat.pow_mod, equality]
  change mask.testBit ((value.sqrt % p) ^ 2 % p) = true at observed
  rw [same, excluded] at observed
  contradiction

private def mask1213 : ℕ := 98612726722087898337929594097478254639453494441963269800663001703357452711832559835622253556718224401946285802596696939142597435079585780331548492546230704251278864741891991333542314396890266492472136888801034199697088257246267962416869494469913723257183761296075747833142202415233992463540290026225481513153976732560021237782188652544566808488563484216813588922011
set_option maxRecDepth 8192 in
private theorem valid1213 : ∀ r : Fin 1213, mask1213.testBit (r.val ^ 2 % 1213) = true := by decide +kernel

private def mask1217 : ℕ := 1847040356833524904207437502148937874101839432295346936559642243007869834265468761103587078912708528393707627896830376122245730248882640972688832126244852371771081683148649511085517802553930697740854125798285592540099281985861613928741701105765529488244604678181155920561994948690983244242276664741824967753036849233358814483092842714773272310387852133394556841198359
set_option maxRecDepth 8192 in
private theorem valid1217 : ∀ r : Fin 1217, mask1217.testBit (r.val ^ 2 % 1217) = true := by decide +kernel

private def mask1223 : ℕ := 4659613462812167158706272175508304897469954207822335884402495522913561392423329263539260740306467467421140663131686901905633264715469360890717367286866123549177147577466755507139578021119330061026478925507027445774462375863772798414050692464850486742959708832234567362266036567686517436183984318023542149330911913276350273731756690262983886394992781233502624800013279
set_option maxRecDepth 8192 in
private theorem valid1223 : ∀ r : Fin 1223, mask1223.testBit (r.val ^ 2 % 1223) = true := by decide +kernel

private def mask1229 : ℕ := 5723551414955849595665103315045150070952901364274844694901439769519773590528609768504345834959797555628080965573535099812630660570377661563707003277510717326390026015465153540394764893313766813729705991347542303798964224201452594149818102587701735302372851707884514222462983216221449472699482943033415399984783203434760018061905341043772120119298084840743409916184691443
set_option maxRecDepth 8192 in
private theorem valid1229 : ∀ r : Fin 1229, mask1229.testBit (r.val ^ 2 % 1229) = true := by decide +kernel

private def mask1231 : ℕ := 5210269222643758248874259075317387097467996923606860910174739800958700950098899617372023182532587151964526075880766191068480761996195529649387020302506731044910918365134660540807190197721229902658730295999304351015676615870470645352354227528010991304983555484814769163530281530560828119577014341760163247451906695917491188993673264172976840032240170706418270416546918327
set_option maxRecDepth 8192 in
private theorem valid1231 : ∀ r : Fin 1231, mask1231.testBit (r.val ^ 2 % 1231) = true := by decide +kernel

private def mask1237 : ℕ := 1635827092785990993867510412577836554453971236224757439484746527596224711028971059984151106061601085331645648365107526882111658201352589714347891149284182414039216028400921537329285760542674312122516669883920226319839783570229352435535497715491294409974090959461838584028040171791266544992222306346290619534975542924434091545512631057400487241973466708780749411474586426907
set_option maxRecDepth 8192 in
private theorem valid1237 : ∀ r : Fin 1237, mask1237.testBit (r.val ^ 2 % 1237) = true := by decide +kernel

private def mask1249 : ℕ := 9612063300006987521571830310992437929024783199387417972294689294986047291791013072985881018206373586154993516768486087818544640510891269893438847207958000548986477544814096223855564625772824248617761726015319218849952487477689487842656734650897338378462007781529193493315816672288290131165186073691120781876457935478327600981516260735084972630248155095692221212663584692615039
set_option maxRecDepth 8192 in
private theorem valid1249 : ∀ r : Fin 1249, mask1249.testBit (r.val ^ 2 % 1249) = true := by decide +kernel

private def mask1259 : ℕ := 2691721850683247487273459729200524875764579020198370808168371901448330416856762487263947694715751048578920078790126956182317820568085133198114401730106780090358144360078779019553079015823440912416780348198590867458098258484792558237306571260846305833630046300980911181233563446547776101457863034260878161827097021270580321598452009202388460639944872069013646489950910191274005179
set_option maxRecDepth 8192 in
private theorem valid1259 : ∀ r : Fin 1259, mask1259.testBit (r.val ^ 2 % 1259) = true := by decide +kernel

private def mask1277 : ℕ := 1513787096360635857917450090449159855211648476774805726561936628202614382193470817196540148774714795846145278261303172196988509441808375928788576922597795064203016936841924912242289490149682849002737901894456464361156162034675434493616775624576577885352549137718183074910653867774889657586587451182055589918451457225653977588434212050185269914184937015312903919496256717301088393096787
set_option maxRecDepth 8192 in
private theorem valid1277 : ∀ r : Fin 1277, mask1277.testBit (r.val ^ 2 % 1277) = true := by decide +kernel

private def mask1279 : ℕ := 1472854769358758368391092232726157628668317827899201107518189053466373235584628580357195087417480059432066936355855207899136055177283044499051200024913112952852732058682528623936216139479847383180908656434056448922644039836839290873980715623141430582422686206457378651139515896062751451114929380050479084868065503954436900738171413531654985619113420717921018074178536891523097842632631
set_option maxRecDepth 8192 in
private theorem valid1279 : ∀ r : Fin 1279, mask1279.testBit (r.val ^ 2 % 1279) = true := by decide +kernel

private def mask1283 : ℕ := 51395193309149164034040242155251206394194956425484998336176846457351412938539865636687078571801886560507269574937132361594839173618603955725815052948702610596870225633258941282661676186803544011744304290720340831272874851301657390975783312807289846136660292514373412546398936102934486811294099770983446749599279375911830574402036076938837476130230862167017827404662045655950774357425691
set_option maxRecDepth 8192 in
private theorem valid1283 : ∀ r : Fin 1283, mask1283.testBit (r.val ^ 2 % 1283) = true := by decide +kernel

private def mask1289 : ℕ := 9149458323689300670589577265116574254546733640829218920679250355904548473250689658066842721614565295078323105012478578938770952600877525358516915624852656826068070845450451283444300210335443464292608837676660372537049594858036644691837443935768618582013842886298400186737077406258354809237206547355984020487240857886071397133995703402432621741565031585656984654835844753888334268621211575
set_option maxRecDepth 8192 in
private theorem valid1289 : ∀ r : Fin 1289, mask1289.testBit (r.val ^ 2 % 1289) = true := by decide +kernel

private def fast (v : ℕ) : Bool :=
  Bool.not (mask1213.testBit ((4 * v + 1) % 1213)) ||
  Bool.not (mask1217.testBit ((4 * v + 1) % 1217)) ||
  Bool.not (mask1223.testBit ((4 * v + 1) % 1223)) ||
  Bool.not (mask1229.testBit ((4 * v + 1) % 1229)) ||
  Bool.not (mask1231.testBit ((4 * v + 1) % 1231)) ||
  Bool.not (mask1237.testBit ((4 * v + 1) % 1237)) ||
  Bool.not (mask1249.testBit ((4 * v + 1) % 1249)) ||
  Bool.not (mask1259.testBit ((4 * v + 1) % 1259)) ||
  Bool.not (mask1277.testBit ((4 * v + 1) % 1277)) ||
  Bool.not (mask1279.testBit ((4 * v + 1) % 1279)) ||
  Bool.not (mask1283.testBit ((4 * v + 1) % 1283)) ||
  Bool.not (mask1289.testBit ((4 * v + 1) % 1289)) ||
  nonsquare v

private theorem fast_sound {v : ℕ} (h : fast v = true) : nonsquare v = true := by
  simp only [fast, Bool.or_eq_true] at h
  rcases h with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact decide_eq_true (filterSound (by decide) valid1213 (by simpa using h))
  · exact decide_eq_true (filterSound (by decide) valid1217 (by simpa using h))
  · exact decide_eq_true (filterSound (by decide) valid1223 (by simpa using h))
  · exact decide_eq_true (filterSound (by decide) valid1229 (by simpa using h))
  · exact decide_eq_true (filterSound (by decide) valid1231 (by simpa using h))
  · exact decide_eq_true (filterSound (by decide) valid1237 (by simpa using h))
  · exact decide_eq_true (filterSound (by decide) valid1249 (by simpa using h))
  · exact decide_eq_true (filterSound (by decide) valid1259 (by simpa using h))
  · exact decide_eq_true (filterSound (by decide) valid1277 (by simpa using h))
  · exact decide_eq_true (filterSound (by decide) valid1279 (by simpa using h))
  · exact decide_eq_true (filterSound (by decide) valid1283 (by simpa using h))
  · exact decide_eq_true (filterSound (by decide) valid1289 (by simpa using h))
  · exact h

private def wheelMask : ℕ := 19319780682253503370128437718259512647280265096255093793531648787434359929899831631145538072568238741939017336426719655354534154198216825677705003451099593540192859984579611093964538841615215688934339086343412602422849995057871118904349997236082144813507547455223919216631356692137795491274893395965443606321737437919419986017851996000292616488614667666006219282786940939253886435281676484548623131144625047624088900313255099499738353491220195115482230643943861298118910111001929610621415363626293157013038278737778872951644058554398992490511407584850583098067216718760591475913562555014056927995638610154347214407925546169180506396602698009733606546138421704966042682069691343370175161570402238137948855434009197659961184920128572884743609406923225919628453829933643809934086914237915703405095017119038364260751602221449282100406432379810822009489007057395043853278819884086234754789195827449353478487442328974123852735142286256613076315296963253285647452210903787416977114099279624427487875731278942833203906717275590458417938012921102631515353686390911079514872163251571761087587842934310014291911328224157660672792619488406946783039829603273248327603706455500939537434031344342157908188549015116122424661806849440022499894650887222824641596471919487147436066818104062384189610799878178247165344836472056718883880791755554247743957704951589539938779043588475835193231696053283062037468010680088531540572084892087997210422124426963772761517847629064465087967836592288973452891919659828921788599963554823397883760415651817337356601498782796494616386080306993524327920323813296501977325630500762158758325905948063747190033379644113498782785758590713253888843976845091551850200311474438980183171622542716514662174425845588472703250539623388737060855121954965486725370927696763849710548523354055340777542873254272306826792776454417189436856602968574487171346740447592049255711441331869982680129244488792424730474517251149638179363321488796974527637686148063766550582656842154444833513204998836789015794782192528762136402468015822326028614216397026271981517344741792544706907786540975796389651512427238177332396298940499505097665567591243989186796745504887793020285480258925886767621646642009873251367454477977511590971880211460831362438489830192564840165979760703705831695696924637731869466038168015568903287239082796671412949666463903703115271300706344397846048258135608482653607500587803589952702666967215874588356326483761686266744106047077991876048703257225909193746467704365911857631490832478011633536535485215088277688583715219071460931760090667218226494619158203145495439475451158025953215946589567056565946100293237813677492209805382897215318663382153023478399760616174693250065353900383770112662425781765745653743237623436990819075572927528689432138731179588637071677261868165726431483317576676611382740727010437987594480242948729534736870019271224206864804754036014758443238083832532611996334157504700146895196577027569912633228320116682825238185213638074562272405047531124396049154322374420106087318603506896594667855431620534956001356503603060488684193976964660412799798141911876033915196707285582836453338213826826035731

private def wheel (v : ℕ) : Bool :=
  Bool.not (wheelMask.testBit ((4*v+1) % 10403)) || fast v


private def wheelRange (lo n : ℕ) : Bool :=
  (List.range' lo n).all fun r => wheelMask.testBit (r ^ 2 % 10403)

private theorem wheelRange_sound {lo n r : ℕ}
    (checked : wheelRange lo n = true) (hlo : lo ≤ r) (hhi : r < lo+n) :
    wheelMask.testBit (r ^ 2 % 10403) = true := by
  have hm : r ∈ List.range' lo n := by
    rw [List.mem_range']
    exact ⟨r-lo, by omega, by simp; omega⟩
  exact List.all_eq_true.mp checked r hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def wheelChunk0 : wheelRange 0 1000 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def wheelChunk1 : wheelRange 1000 1000 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def wheelChunk2 : wheelRange 2000 1000 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def wheelChunk3 : wheelRange 3000 1000 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def wheelChunk4 : wheelRange 4000 1000 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def wheelChunk5 : wheelRange 5000 1000 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def wheelChunk6 : wheelRange 6000 1000 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def wheelChunk7 : wheelRange 7000 1000 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def wheelChunk8 : wheelRange 8000 1000 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def wheelChunk9 : wheelRange 9000 1000 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def wheelChunk10 : wheelRange 10000 403 = true := by decide +kernel

private theorem validWheel (r : Fin 10403) : wheelMask.testBit (r.val ^ 2 % 10403) = true := by
  have hr := r.isLt
  by_cases h0 : r.val < 1000
  · exact wheelRange_sound wheelChunk0 (by omega) h0
  by_cases h1 : r.val < 2000
  · exact wheelRange_sound wheelChunk1 (by omega) h1
  by_cases h2 : r.val < 3000
  · exact wheelRange_sound wheelChunk2 (by omega) h2
  by_cases h3 : r.val < 4000
  · exact wheelRange_sound wheelChunk3 (by omega) h3
  by_cases h4 : r.val < 5000
  · exact wheelRange_sound wheelChunk4 (by omega) h4
  by_cases h5 : r.val < 6000
  · exact wheelRange_sound wheelChunk5 (by omega) h5
  by_cases h6 : r.val < 7000
  · exact wheelRange_sound wheelChunk6 (by omega) h6
  by_cases h7 : r.val < 8000
  · exact wheelRange_sound wheelChunk7 (by omega) h7
  by_cases h8 : r.val < 9000
  · exact wheelRange_sound wheelChunk8 (by omega) h8
  by_cases h9 : r.val < 10000
  · exact wheelRange_sound wheelChunk9 (by omega) h9
  exact wheelRange_sound wheelChunk10 (by omega) hr

private theorem wheel_sound {v : ℕ} (h : wheel v = true) : nonsquare v = true := by
  simp only [wheel, Bool.or_eq_true] at h
  rcases h with hw | hf
  · exact decide_eq_true (filterSound (by decide) validWheel (by simpa using hw))
  · exact fast_sound hf

private theorem wheelSearch_sound {bound : ℕ} {xs : List ℕ} {k acc : ℕ}
    (h : search wheel bound xs k acc = true) : reject bound xs k acc = true := by
  induction xs generalizing k acc with
  | nil =>
    cases k with
    | zero =>
      simp only [search, List.all_eq_true] at h ⊢
      exact fun i hi => wheel_sound (h i hi)
    | succ k => rfl
  | cons p ps ih =>
    cases k with
    | zero =>
      simp only [search, List.all_eq_true] at h ⊢
      exact fun i hi => wheel_sound (h i hi)
    | succ k =>
      simp only [search] at h ⊢
      split_ifs at h ⊢ with hp
      · rfl
      · obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
        exact Bool.and_eq_true_iff.mpr ⟨ih hl, ih hr⟩

private def limits (bound : ℕ) (xs : List ℕ) : List ℕ :=
  (List.range 25).map fun i => bound / (xs.take i).prod

private def prepare (bound : ℕ) : List ℕ → List (ℕ × List ℕ)
  | [] => []
  | p :: ps => (p, limits bound (p :: ps)) :: prepare bound ps

private def cachedSearch (test : ℕ → Bool) (bound : ℕ) : List (ℕ × List ℕ) → ℕ → ℕ → Bool
  | _, 0, acc => (List.range (bound/acc)).all fun i => test (acc*(i+1))
  | [], _+1, _ => true
  | (p, row) :: ps, k+1, acc =>
    if row.getD (k+1) 0 < acc then true
    else cachedSearch test bound ps k (acc*p) && cachedSearch test bound ps (k+1) acc

private theorem cached_limit {k : ℕ} (hk : k < 25) (bound : ℕ) (xs : List ℕ) :
    (limits bound xs).getD k 0 = bound / (xs.take k).prod := by
  rw [limits, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

private theorem prod_positive {xs : List ℕ} (h : ∀ n ∈ xs, 0 < n) :
    0 < xs.prod := by
  induction xs with
  | nil => decide
  | cons p ps ih =>
    exact Nat.mul_pos (h p (by simp)) (ih fun n hn => h n (by simp [hn]))

private theorem cached_eq (test : ℕ → Bool) (bound : ℕ) (xs : List ℕ)
    (h : ∀ n ∈ xs, 0 < n) (k acc : ℕ) (hk : k < 25) :
    cachedSearch test bound (prepare bound xs) k acc = search test bound xs k acc := by
  induction xs generalizing k acc with
  | nil => cases k <;> rfl
  | cons p ps ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hp : 0 < ((p :: ps).take (k+1)).prod :=
        prod_positive fun n hn => h n (List.mem_of_mem_take hn)
      have guard : bound / ((p :: ps).take (k+1)).prod < acc ↔
          bound < acc * ((p :: ps).take (k+1)).prod := by
        simpa only [not_le] using not_congr (Nat.le_div_iff_mul_le hp)
      have ht : ∀ n ∈ ps, 0 < n := fun n hn => h n (by simp [hn])
      simp only [prepare, cachedSearch, search, cached_limit hk, guard]
      rw [ih ht k (acc*p) (by omega), ih ht (k+1) acc hk]


private def checkMultipliers (test : ℕ → Bool) (acc : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => test acc
  | n+2 => test (acc*(n+2)) && checkMultipliers test acc (n+1)

private theorem checkMultipliers_eq (test : ℕ → Bool) (acc n : ℕ) :
    checkMultipliers test acc n = (List.range n).all (fun i => test (acc*(i+1))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.all_append, ← ih]
    cases n with
    | zero => simp [checkMultipliers]
    | succ n => simp [checkMultipliers, Bool.and_comm]

private def fastCached (test : ℕ → Bool) (bound : ℕ) :
    List (ℕ × List ℕ) → ℕ → ℕ → Bool
  | _, 0, acc => checkMultipliers test acc (bound / acc)
  | [], _+1, _ => true
  | (p, row) :: ps, k+1, acc =>
    bif Nat.blt (row.getD (k+1) 0) acc then true
    else fastCached test bound ps k (acc*p) && fastCached test bound ps (k+1) acc

private theorem fastCached_eq (test : ℕ → Bool) (bound : ℕ)
    (xs : List (ℕ × List ℕ)) (k acc : ℕ) :
    fastCached test bound xs k acc = cachedSearch test bound xs k acc := by
  induction xs generalizing k acc with
  | nil => cases k <;> simp [fastCached, cachedSearch, checkMultipliers_eq]
  | cons a xs ih =>
    cases k with
    | zero => simp [fastCached, cachedSearch, checkMultipliers_eq]
    | succ k =>
      obtain ⟨p, row⟩ := a
      by_cases h : row.getD (k+1) 0 < acc
      · have hb : Nat.blt (row.getD (k+1) 0) acc = true := Nat.blt_eq.mpr h
        simp only [List.getD_eq_getElem?_getD] at h hb
        simp [fastCached, cachedSearch, h, hb]
      · have hb : Nat.blt (row.getD (k+1) 0) acc = false :=
          Bool.eq_false_iff.mpr (fun hh => h (Nat.blt_eq.mp hh))
        simp only [List.getD_eq_getElem?_getD] at h hb
        simp [fastCached, cachedSearch, h, hb, ih]


private theorem smallest_product (T S : Finset ℕ) (B : ℕ)
    (hc : T.card=S.card) (hT : ∀ p∈T,p≤B) (hS : ∀ p∈S\T, B≤p) :
    (∏ p∈T,p) ≤ ∏ p∈S,p := by
  have hd : (T\S).card = (S\T).card := Finset.card_sdiff_comm hc
  have ha := Finset.prod_le_pow_card (T\S) id B
    (fun p hp => hT p (mem_sdiff.mp hp).1)
  have hb := Finset.pow_card_le_prod (S\T) id B hS
  change (∏ p ∈ T\S,p) ≤ B^(T\S).card at ha
  change B^(S\T).card ≤ (∏ p ∈ S\T,p) at hb
  rw [hd] at ha
  have hmul := Nat.mul_le_mul_right (∏ p∈T∩S,p) (ha.trans hb)
  rw [← prod_union (Finset.disjoint_sdiff_inter T S),sdiff_union_inter] at hmul
  rw [inter_comm T S,← prod_union (Finset.disjoint_sdiff_inter S T),sdiff_union_inter] at hmul
  exact hmul

private theorem lower_product_of_sorted {xs ys : List ℕ} (sub : ys.Sublist xs)
    (sorted : xs.Pairwise (·≤·)) : (xs.take ys.length).prod ≤ ys.prod := by
  induction sub with
  | slnil => simp
  | @cons ys xs a h ih =>
    have hs := List.pairwise_cons.mp sorted
    cases ys with
    | nil => simp
    | cons b tl =>
      have hlen := h.length_le
      have hk : tl.length < xs.length := by simpa using hlen
      apply le_trans _ (ih hs.2)
      rw [List.length_cons, List.take_succ_cons, List.prod_cons,
        List.take_succ_eq_append_getElem hk, List.prod_append, List.prod_singleton]
      rw [mul_comm a]
      exact Nat.mul_le_mul_left _ (hs.1 _ (List.getElem_mem _))
  | cons_cons a h ih =>
    have hs := List.pairwise_cons.mp sorted
    simp only [List.length_cons,List.take_succ_cons,List.prod_cons]
    exact Nat.mul_le_mul_left _ (ih hs.2)


private theorem reject_leaf {bound acc q : ℕ} {xs : List ℕ} (ha : 0 < acc) (hq : 0 < q)
    (hCap : acc*q ≤ bound) (h : reject bound xs 0 acc = true) :
    nonsquare (acc*q) = true := by
  have hq' : q ≤ bound/acc := by
    apply (Nat.le_div_iff_mul_le ha).2
    simpa [Nat.mul_comm] using hCap
  have hmem : q-1 ∈ List.range (bound/acc) := by
    apply List.mem_range.mpr
    omega
  simp only [reject, search, List.all_eq_true] at h
  simpa [Nat.sub_add_cancel hq] using h (q-1) hmem

private theorem reject_sound (bound : ℕ) {xs ys : List ℕ} (sub : ys.Sublist xs)
    (sorted : xs.Pairwise (·≤·)) (acc q : ℕ) (ha : 0 < acc*ys.prod)
    (hq : 0 < q) (hCap : (acc*ys.prod)*q ≤ bound)
    (h : reject bound xs ys.length acc = true) :
    nonsquare ((acc*ys.prod)*q) = true := by
  have hlower : acc*ys.prod ≤ bound := le_trans
    (Nat.le_mul_of_pos_right _ hq) hCap
  induction sub generalizing acc with
  | slnil => simpa using reject_leaf (by simpa using ha) hq (by simpa using hCap) h
  | @cons ys xs a sub ih =>
    have hs := List.pairwise_cons.mp sorted
    cases ys with
    | nil => simpa using reject_leaf (by simpa using ha) hq (by simpa using hCap) h
    | cons y ys =>
      have low := lower_product_of_sorted (List.Sublist.cons a sub) sorted
      have hPrune : ¬bound < acc*((a::xs).take (ys.length+1)).prod :=
        not_lt_of_ge ((Nat.mul_le_mul_left acc low).trans hlower)
      rw [List.length_cons] at h
      simp only [reject, search, if_neg hPrune, Bool.and_eq_true] at h
      exact ih hs.2 acc ha hCap h.2 hlower
  | cons_cons a sub ih =>
    have hs := List.pairwise_cons.mp sorted
    have low := lower_product_of_sorted (List.Sublist.cons_cons a sub) sorted
    have hPrune := not_lt_of_ge ((Nat.mul_le_mul_left acc low).trans hlower)
    rw [List.length_cons] at hPrune
    rw [List.length_cons] at h
    simp only [reject, search, if_neg hPrune, Bool.and_eq_true] at h
    simp only [List.prod_cons, ← mul_assoc] at ha hCap hlower ⊢
    exact ih hs.2 (acc*a) ha hCap h.1 hlower

private def initial (p : ℕ) : Finset ℕ := (range p).filter Nat.Prime

private theorem initial_min {p : ℕ} {S : Finset ℕ} (hc : (initial p).card = S.card)
    (hS : ∀ r ∈ S, r.Prime) : (∏ r ∈ initial p, r) ≤ ∏ r ∈ S, r := by
  apply smallest_product (initial p) S p hc
  · intro r hr
    exact (mem_range.mp (mem_filter.mp hr).1).le
  · intro r hr
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hr
    exact Nat.le_of_not_gt fun h => hn (mem_filter.mpr ⟨mem_range.mpr h, hS r hm⟩)

private theorem covers_support {p cutoff k bound : ℕ} {S : Finset ℕ}
    (hc : S.card = k+1) (initial_card : (initial p).card = k)
    (hS : ∀ r ∈ S, r.Prime) (hProd : (∏ r ∈ S, r) ≤ bound)
    (limit : bound < (∏ r ∈ initial p, r) * cutoff) :
    S ⊆ (range cutoff).filter Nat.Prime := by
  intro r hr
  have hc' : (initial p).card = (S.erase r).card := by
    rw [initial_card, Finset.card_erase_of_mem hr, hc]
    simp
  have hmin := initial_min hc' (fun s hs => hS s (Finset.mem_of_mem_erase hs))
  have hr' : r < cutoff := by
    by_contra! h
    have hle := Nat.mul_le_mul hmin h
    have heq : r * (∏ x ∈ S.erase r, x) = ∏ x ∈ S, x := by
      simpa using Finset.mul_prod_erase S id hr
    rw [mul_comm (∏ x ∈ S.erase r, x) r, heq] at hle
    omega
  exact mem_filter.mpr ⟨mem_range.mpr hr', hS r hr⟩

private theorem no_overshoot {p cutoff k w m : ℕ} {xs : List ℕ}
    (basis : (initial p).card = k)
    (cover : xs.toFinset = (range cutoff).filter Nat.Prime)
    (sorted : xs.Pairwise (·≤·))
    (limit : w*(w+1) < (∏ r ∈ initial p, r) * cutoff)
    (checked : reject (w*(w+1)) xs (k+1) 1 = true)
    (hm : 1 ≤ m) (hu : m ≤ w) :
    (m*(m+1)).primeFactors.card < k+1 := by
  by_contra! hn
  obtain ⟨S, hs, hcard⟩ := exists_subset_card_eq hn
  let D := ∏ r ∈ S, r
  have hS : ∀ r ∈ S, r.Prime := fun r hr => (Nat.mem_primeFactors.mp (hs hr)).1
  have hdiv : D ∣ m*(m+1) := (Finset.prod_dvd_prod_of_subset S _ id hs).trans
    (m*(m+1)).prod_primeFactors_dvd
  have hpos : 0 < m*(m+1) := by positivity
  have hu' : m*(m+1) ≤ w*(w+1) := Nat.mul_le_mul hu (Nat.succ_le_succ hu)
  have hc : D ≤ w*(w+1) := (Nat.le_of_dvd hpos hdiv).trans hu'
  obtain ⟨q, hq⟩ := hdiv
  have hq0 : 0 < q := by
    by_contra! h
    have hzero : q = 0 := by omega
    simp [hzero] at hq
    omega
  let ys := S.sort (·≤·)
  have hlen : ys.length = k+1 := (S.length_sort _).trans hcard
  have hsprod : ys.prod = D := by
    simpa [ys, D] using (List.prod_toFinset id (S.sort_nodup (·≤·))).symm
  have subset : ys ⊆ xs := by
    intro r hr
    apply List.mem_toFinset.mp
    rw [cover]
    exact covers_support hcard basis hS hc limit ((Finset.mem_sort _).mp hr)
  have sub : ys.Sublist xs := List.sublist_of_subperm_of_pairwise
    ((S.sort_nodup _).subperm subset) (S.pairwise_sort _) sorted
  have hsquare := reject_sound (w*(w+1)) sub sorted 1 q
    (by rw [one_mul,hsprod]; exact Finset.prod_pos fun r hp => (hS r hp).pos) hq0
    (by rwa [one_mul,hsprod,← hq]) (by rwa [hlen])
  rw [one_mul,hsprod,← hq,nonsquare,decide_eq_true_eq,
    show 4*(m*(m+1))+1=(2*m+1)^2 by ring,Nat.sqrt_eq'] at hsquare
  exact hsquare rfl

private theorem no_overshoot_covered {p cutoff k w m : ℕ} {xs : List ℕ}
    (basis : (initial p).card = k)
    (cover : ∀ r : ℕ, r < cutoff → r.Prime → r ∈ xs)
    (sorted : xs.Pairwise (·≤·))
    (limit : w*(w+1) < (∏ r ∈ initial p, r) * cutoff)
    (checked : reject (w*(w+1)) xs (k+1) 1 = true)
    (hm : 1 ≤ m) (hu : m ≤ w) :
    (m*(m+1)).primeFactors.card < k+1 := by
  by_contra! hn
  obtain ⟨S, hs, hcard⟩ := exists_subset_card_eq hn
  let D := ∏ r ∈ S, r
  have hS : ∀ r ∈ S, r.Prime := fun r hr => (Nat.mem_primeFactors.mp (hs hr)).1
  have hdiv : D ∣ m*(m+1) := (Finset.prod_dvd_prod_of_subset S _ id hs).trans
    (m*(m+1)).prod_primeFactors_dvd
  have hpos : 0 < m*(m+1) := by positivity
  have hu' : m*(m+1) ≤ w*(w+1) := Nat.mul_le_mul hu (Nat.succ_le_succ hu)
  have hc : D ≤ w*(w+1) := (Nat.le_of_dvd hpos hdiv).trans hu'
  obtain ⟨q, hq⟩ := hdiv
  have hq0 : 0 < q := by
    by_contra! h
    have hzero : q = 0 := by omega
    simp [hzero] at hq
    omega
  let ys := S.sort (·≤·)
  have hlen : ys.length = k+1 := (S.length_sort _).trans hcard
  have hsprod : ys.prod = D := by
    simpa [ys, D] using (List.prod_toFinset id (S.sort_nodup (·≤·))).symm
  have subset : ys ⊆ xs := by
    intro r hr
    have good := covers_support hcard basis hS hc limit ((Finset.mem_sort _).mp hr)
    exact cover r (mem_range.mp (mem_filter.mp good).1) (mem_filter.mp good).2
  have sub : ys.Sublist xs := List.sublist_of_subperm_of_pairwise
    ((S.sort_nodup _).subperm subset) (S.pairwise_sort _) sorted
  have hsquare := reject_sound (w*(w+1)) sub sorted 1 q
    (by rw [one_mul,hsprod]; exact Finset.prod_pos fun r hp => (hS r hp).pos) hq0
    (by rwa [one_mul,hsprod,← hq]) (by rwa [hlen])
  rw [one_mul,hsprod,← hq,nonsquare,decide_eq_true_eq,
    show 4*(m*(m+1))+1=(2*m+1)^2 by ring,Nat.sqrt_eq'] at hsquare
  exact hsquare rfl

private def coverAt (xs : List ℕ) (n d : ℕ) : Bool :=
  decide (n < 2) ||
    (decide (1 < d) && decide (d < n) && (n % d == 0)) ||
    xs.contains n

private theorem coverAt_sound {xs : List ℕ} {n d : ℕ}
    (checked : coverAt xs n d = true) (hp : n.Prime) : n ∈ xs := by
  simp only [coverAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, List.contains_iff_mem] at checked
  rcases checked with (small | ⟨⟨hd, hlt⟩, hmod⟩) | hm
  · exact False.elim (Nat.not_lt_of_ge hp.two_le small)
  · rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero hmod) with one | full
    · omega
    · omega
  · exact hm

private def sieveCover (xs : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d::ds => coverAt xs n d && sieveCover xs (n+1) ds

private theorem sieveCover_sound {xs ds : List ℕ} {lo p : ℕ}
    (checked : sieveCover xs lo ds = true) (hlo : lo ≤ p)
    (hhi : p < lo+ds.length) (hp : p.Prime) : p ∈ xs := by
  induction ds generalizing lo with
  | nil => simp at hhi; omega
  | cons d ds ih =>
    simp only [sieveCover, Bool.and_eq_true] at checked
    by_cases h : p = lo
    · subst p
      exact coverAt_sound checked.1 hp
    · exact ih checked.2 (by omega) (by simp only [List.length_cons] at hhi; omega)

private theorem no_overshoot_primorial {p k w m : ℕ} (basis : (initial p).card = k)
    (large : w*(w+1) < ∏ r ∈ initial p, r)
    (hm : 1 ≤ m) (hu : m ≤ w) : (m*(m+1)).primeFactors.card < k := by
  by_contra! hn
  obtain ⟨S, hs, hcard⟩ := exists_subset_card_eq hn
  have hdiv := (Finset.prod_dvd_prod_of_subset S _ id hs).trans
    (m*(m+1)).prod_primeFactors_dvd
  have hc := (Nat.le_of_dvd (show 0 < m*(m+1) by positivity) hdiv).trans
    (Nat.mul_le_mul hu (Nat.succ_le_succ hu))
  have hmin := initial_min (basis.trans hcard.symm)
    (fun r hr => (Nat.mem_primeFactors.mp (hs hr)).1)
  exact (not_le_of_gt large) (hmin.trans hc)

private def primeList6 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
private def primeList8 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]
private def primeList9 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]
private def primeList10 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]
private def primeList11 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607]
private def primeList12 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421]
private def primeList13 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829]
private def primeList14 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def case0 {m : ℕ} (hm : 1 ≤ m) (hu : m ≤ 7314) : (m*(m+1)).primeFactors.card < 9 := by
  exact no_overshoot_primorial (k := 9) (w := 7314) (p := 24) (by decide +kernel) (by decide +kernel) hm hu


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def case1 {m : ℕ} (hm : 1 ≤ m) (hu : m ≤ 38570) : (m*(m+1)).primeFactors.card < 10 := by
  exact no_overshoot_primorial (k := 10) (w := 38570) (p := 30) (by decide +kernel) (by decide +kernel) hm hu


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def case2 {m : ℕ} (hm : 1 ≤ m) (hu : m ≤ 254540) : (m*(m+1)).primeFactors.card < 11 := by
  exact no_overshoot_primorial (k := 11) (w := 254540) (p := 32) (by decide +kernel) (by decide +kernel) hm hu


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def case3 {m : ℕ} (hm : 1 ≤ m) (hu : m ≤ 728364) : (m*(m+1)).primeFactors.card < 12 := by
  exact no_overshoot_primorial (k := 12) (w := 728364) (p := 38) (by decide +kernel) (by decide +kernel) hm hu


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def case4 {m : ℕ} (hm : 1 ≤ m) (hu : m ≤ 11243154) : (m*(m+1)).primeFactors.card < 13 := by
  exact no_overshoot_primorial (k := 13) (w := 11243154) (p := 42) (by decide +kernel) (by decide +kernel) hm hu


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def case5 {m : ℕ} (hm : 1 ≤ m) (hu : m ≤ 58524465) : (m*(m+1)).primeFactors.card < 14 := by
  exact no_overshoot_primorial (k := 14) (w := 58524465) (p := 44) (by decide +kernel) (by decide +kernel) hm hu


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def case6 {m : ℕ} (hm : 1 ≤ m) (hu : m ≤ 812646120) : (m*(m+1)).primeFactors.card < 15 := by
  exact no_overshoot (k := 14) (w := 812646120) (p := 44) (cutoff := 51) (xs := primeList6)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm hu


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def case7 {m : ℕ} (hm : 1 ≤ m) (hu : m ≤ 5163068910) : (m*(m+1)).primeFactors.card < 16 := by
  exact no_overshoot_primorial (k := 16) (w := 5163068910) (p := 54) (by decide +kernel) (by decide +kernel) hm hu


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def case8 {m : ℕ} (hm : 1 ≤ m) (hu : m ≤ 58720148850) : (m*(m+1)).primeFactors.card < 17 := by
  exact no_overshoot (k := 16) (w := 58720148850) (p := 54) (cutoff := 106) (xs := primeList8)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm hu


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def case9 {m : ℕ} (hm : 1 ≤ m) (hu : m ≤ 555409903685) : (m*(m+1)).primeFactors.card < 18 := by
  exact no_overshoot (k := 17) (w := 555409903685) (p := 60) (cutoff := 161) (xs := primeList9)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm hu


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def case10 {m : ℕ} (hm : 1 ≤ m) (hu : m ≤ 4339149420605) : (m*(m+1)).primeFactors.card < 19 := by
  exact no_overshoot (k := 18) (w := 4339149420605) (p := 62) (cutoff := 161) (xs := primeList10)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm hu


private def divisors11_0 : List ℕ := [0, 0, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage11_0 : sieveCover primeList11 0 divisors11_0 = true := by decide +kernel

private def divisors11_128 : List ℕ := [2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 13, 2, 3, 2, 0, 2, 11, 2, 3]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage11_128 : sieveCover primeList11 128 divisors11_128 = true := by decide +kernel

private def divisors11_256 : List ℕ := [2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 17, 2, 3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 19, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage11_256 : sieveCover primeList11 256 divisors11_256 = true := by decide +kernel

private def divisors11_384 : List ℕ := [2, 5, 2, 3, 2, 0, 2, 17, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 13, 2, 3, 2, 11, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 19, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 13, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 17, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage11_384 : sieveCover primeList11 384 divisors11_384 = true := by decide +kernel

private def divisors11_512 : List ℕ := [2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 0, 2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 19, 2, 7, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 11, 2, 3, 2, 0, 2, 19, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 13]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage11_512 : sieveCover primeList11 512 divisors11_512 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coverage11 (p : ℕ) (upper : p < 612) (prime : p.Prime) : p ∈ primeList11 := by
  by_cases h0 : p < 128
  · exact sieveCover_sound coverage11_0 (by omega) (by exact h0) prime
  by_cases h1 : p < 256
  · exact sieveCover_sound coverage11_128 (by omega) (by exact h1) prime
  by_cases h2 : p < 384
  · exact sieveCover_sound coverage11_256 (by omega) (by exact h2) prime
  by_cases h3 : p < 512
  · exact sieveCover_sound coverage11_384 (by omega) (by exact h3) prime
  exact sieveCover_sound coverage11_512 (by omega) (by exact upper) prime

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def case11 (h11 : reject (69322940121435*(69322940121435+1)) primeList11 20 1 = true) {m : ℕ} (hm : 1 ≤ m) (hu : m ≤ 69322940121435) : (m*(m+1)).primeFactors.card < 20 := by
  exact no_overshoot_covered (k := 19) (w := 69322940121435) (p := 68) (cutoff := 612) (xs := primeList11)
      (by decide +kernel) coverage11 (by decide +kernel) (by decide +kernel) h11 hm hu


private def divisors12_0 : List ℕ := [0, 0, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage12_0 : sieveCover primeList12 0 divisors12_0 = true := by decide +kernel

private def divisors12_128 : List ℕ := [2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 13, 2, 3, 2, 0, 2, 11, 2, 3]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage12_128 : sieveCover primeList12 128 divisors12_128 = true := by decide +kernel

private def divisors12_256 : List ℕ := [2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 17, 2, 3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 19, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage12_256 : sieveCover primeList12 256 divisors12_256 = true := by decide +kernel

private def divisors12_384 : List ℕ := [2, 5, 2, 3, 2, 0, 2, 17, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 13, 2, 3, 2, 11, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage12_384 : sieveCover primeList12 384 divisors12_384 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coverage12 (p : ℕ) (upper : p < 431) (prime : p.Prime) : p ∈ primeList12 := by
  by_cases h0 : p < 128
  · exact sieveCover_sound coverage12_0 (by omega) (by exact h0) prime
  by_cases h1 : p < 256
  · exact sieveCover_sound coverage12_128 (by omega) (by exact h1) prime
  by_cases h2 : p < 384
  · exact sieveCover_sound coverage12_256 (by omega) (by exact h2) prime
  exact sieveCover_sound coverage12_384 (by omega) (by exact upper) prime

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def case12 (h12 : reject (490005293940084*(490005293940084+1)) primeList12 21 1 = true) {m : ℕ} (hm : 1 ≤ m) (hu : m ≤ 490005293940084) : (m*(m+1)).primeFactors.card < 21 := by
  exact no_overshoot_covered (k := 20) (w := 490005293940084) (p := 72) (cutoff := 431) (xs := primeList12)
      (by decide +kernel) coverage12 (by decide +kernel) (by decide +kernel) h12 hm hu


private def divisors13_0 : List ℕ := [0, 0, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage13_0 : sieveCover primeList13 0 divisors13_0 = true := by decide +kernel

private def divisors13_128 : List ℕ := [2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 13, 2, 3, 2, 0, 2, 11, 2, 3]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage13_128 : sieveCover primeList13 128 divisors13_128 = true := by decide +kernel

private def divisors13_256 : List ℕ := [2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 17, 2, 3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 19, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage13_256 : sieveCover primeList13 256 divisors13_256 = true := by decide +kernel

private def divisors13_384 : List ℕ := [2, 5, 2, 3, 2, 0, 2, 17, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 13, 2, 3, 2, 11, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 19, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 13, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 17, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage13_384 : sieveCover primeList13 384 divisors13_384 = true := by decide +kernel

private def divisors13_512 : List ℕ := [2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 0, 2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 19, 2, 7, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 11, 2, 3, 2, 0, 2, 19, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage13_512 : sieveCover primeList13 512 divisors13_512 = true := by decide +kernel

private def divisors13_640 : List ℕ := [2, 0, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 0, 2, 3, 2, 5, 2, 17, 2, 3, 2, 0, 2, 19, 2, 3, 2, 7, 2, 0, 2, 3, 2, 23, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 17, 2, 0, 2, 3, 2, 11, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 13]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage13_640 : sieveCover primeList13 640 divisors13_640 = true := by decide +kernel

private def divisors13_768 : List ℕ := [2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 13, 2, 3, 2, 0, 2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 19, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage13_768 : sieveCover primeList13 768 divisors13_768 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coverage13 (p : ℕ) (upper : p < 832) (prime : p.Prime) : p ∈ primeList13 := by
  by_cases h0 : p < 128
  · exact sieveCover_sound coverage13_0 (by omega) (by exact h0) prime
  by_cases h1 : p < 256
  · exact sieveCover_sound coverage13_128 (by omega) (by exact h1) prime
  by_cases h2 : p < 384
  · exact sieveCover_sound coverage13_256 (by omega) (by exact h2) prime
  by_cases h3 : p < 512
  · exact sieveCover_sound coverage13_384 (by omega) (by exact h3) prime
  by_cases h4 : p < 640
  · exact sieveCover_sound coverage13_512 (by omega) (by exact h4) prime
  by_cases h5 : p < 768
  · exact sieveCover_sound coverage13_640 (by omega) (by exact h5) prime
  exact sieveCover_sound coverage13_768 (by omega) (by exact upper) prime

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def case13 (h13 : reject (5819629108725509*(5819629108725509+1)) primeList13 22 1 = true) {m : ℕ} (hm : 1 ≤ m) (hu : m ≤ 5819629108725509) : (m*(m+1)).primeFactors.card < 22 := by
  exact no_overshoot_covered (k := 21) (w := 5819629108725509) (p := 74) (cutoff := 832) (xs := primeList13)
      (by decide +kernel) coverage13 (by decide +kernel) (by decide +kernel) h13 hm hu


private def divisors14_0 : List ℕ := [0, 0, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage14_0 : sieveCover primeList14 0 divisors14_0 = true := by decide +kernel

private def divisors14_128 : List ℕ := [2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 13, 2, 3, 2, 0, 2, 11, 2, 3]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage14_128 : sieveCover primeList14 128 divisors14_128 = true := by decide +kernel

private def divisors14_256 : List ℕ := [2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 17, 2, 3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 19, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage14_256 : sieveCover primeList14 256 divisors14_256 = true := by decide +kernel

private def divisors14_384 : List ℕ := [2, 5, 2, 3, 2, 0, 2, 17, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 13, 2, 3, 2, 11, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 19, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 13, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 17, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage14_384 : sieveCover primeList14 384 divisors14_384 = true := by decide +kernel

private def divisors14_512 : List ℕ := [2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 0, 2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 19, 2, 7, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 11, 2, 3, 2, 0, 2, 19, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage14_512 : sieveCover primeList14 512 divisors14_512 = true := by decide +kernel

private def divisors14_640 : List ℕ := [2, 0, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 0, 2, 3, 2, 5, 2, 17, 2, 3, 2, 0, 2, 19, 2, 3, 2, 7, 2, 0, 2, 3, 2, 23, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 17, 2, 0, 2, 3, 2, 11, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 13]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage14_640 : sieveCover primeList14 640 divisors14_640 = true := by decide +kernel

private def divisors14_768 : List ℕ := [2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 13, 2, 3, 2, 0, 2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 19, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 19, 2, 5]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage14_768 : sieveCover primeList14 768 divisors14_768 = true := by decide +kernel

private def divisors14_896 : List ℕ := [2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 7, 2, 0, 2, 3, 2, 13, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 23, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 11, 2, 3, 2, 0, 2, 5, 2, 3, 2, 23, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 17, 2, 3, 2, 19, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage14_896 : sieveCover primeList14 896 divisors14_896 = true := by decide +kernel

private def divisors14_1024 : List ℕ := [2, 5, 2, 13, 2, 3, 2, 0, 2, 0, 2, 3, 2, 17, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 11, 2, 0, 2, 3, 2, 29, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 19, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2, 0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage14_1024 : sieveCover primeList14 1024 divisors14_1024 = true := by decide +kernel

private def divisors14_1152 : List ℕ := [2, 0, 2, 3, 2, 13, 2, 19, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 29, 2, 3, 2, 0, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 23, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 17, 2, 11, 2, 3, 2, 29, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 19, 2, 3, 2, 0, 2, 0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage14_1152 : sieveCover primeList14 1152 divisors14_1152 = true := by decide +kernel

private def divisors14_1280 : List ℕ := [2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 0, 2, 29, 2, 3, 2, 0, 2, 37, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 19, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2, 0, 2, 3, 2, 23, 2, 5, 2, 3]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage14_1280 : sieveCover primeList14 1280 divisors14_1280 = true := by decide +kernel

private def divisors14_1408 : List ℕ := [2, 0, 2, 17, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 31, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 19, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 17, 2, 3, 2, 37, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage14_1408 : sieveCover primeList14 1408 divisors14_1408 = true := by decide +kernel

private def divisors14_1536 : List ℕ := [2, 29, 2, 3, 2, 23, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 19, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 37, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 23, 2, 3, 2, 0, 2, 11, 2, 3, 2, 31, 2, 5, 2, 3, 2, 17, 2, 13, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage14_1536 : sieveCover primeList14 1536 divisors14_1536 = true := by decide +kernel

private def divisors14_1664 : List ℕ := [2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 13, 2, 5, 2, 3, 2, 0, 2, 29, 2, 3, 2, 5, 2, 17, 2, 3, 2, 0, 2, 0, 2, 3, 2, 11, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 37, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 17, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 41, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage14_1664 : sieveCover primeList14 1664 divisors14_1664 = true := by decide +kernel

private def divisors14_1792 : List ℕ := [2, 11, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 13, 2, 3, 2, 0, 2, 7, 2, 3, 2, 23, 2, 17, 2, 3, 2, 0, 2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def coverage14_1792 : sieveCover primeList14 1792 divisors14_1792 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coverage14 (p : ℕ) (upper : p < 1825) (prime : p.Prime) : p ∈ primeList14 := by
  by_cases h0 : p < 128
  · exact sieveCover_sound coverage14_0 (by omega) (by exact h0) prime
  by_cases h1 : p < 256
  · exact sieveCover_sound coverage14_128 (by omega) (by exact h1) prime
  by_cases h2 : p < 384
  · exact sieveCover_sound coverage14_256 (by omega) (by exact h2) prime
  by_cases h3 : p < 512
  · exact sieveCover_sound coverage14_384 (by omega) (by exact h3) prime
  by_cases h4 : p < 640
  · exact sieveCover_sound coverage14_512 (by omega) (by exact h4) prime
  by_cases h5 : p < 768
  · exact sieveCover_sound coverage14_640 (by omega) (by exact h5) prime
  by_cases h6 : p < 896
  · exact sieveCover_sound coverage14_768 (by omega) (by exact h6) prime
  by_cases h7 : p < 1024
  · exact sieveCover_sound coverage14_896 (by omega) (by exact h7) prime
  by_cases h8 : p < 1152
  · exact sieveCover_sound coverage14_1024 (by omega) (by exact h8) prime
  by_cases h9 : p < 1280
  · exact sieveCover_sound coverage14_1152 (by omega) (by exact h9) prime
  by_cases h10 : p < 1408
  · exact sieveCover_sound coverage14_1280 (by omega) (by exact h10) prime
  by_cases h11 : p < 1536
  · exact sieveCover_sound coverage14_1408 (by omega) (by exact h11) prime
  by_cases h12 : p < 1664
  · exact sieveCover_sound coverage14_1536 (by omega) (by exact h12) prime
  by_cases h13 : p < 1792
  · exact sieveCover_sound coverage14_1664 (by omega) (by exact h13) prime
  exact sieveCover_sound coverage14_1792 (by omega) (by exact upper) prime

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def case14 (h14 : reject (76622240600506314*(76622240600506314+1)) primeList14 23 1 = true) {m : ℕ} (hm : 1 ≤ m) (hu : m ≤ 76622240600506314) : (m*(m+1)).primeFactors.card < 23 := by
  exact no_overshoot_covered (k := 22) (w := 76622240600506314) (p := 80) (cutoff := 1825) (xs := primeList14)
      (by decide +kernel) coverage14 (by decide +kernel) (by decide +kernel) h14 hm hu


set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedCases
    (h11 : reject (69322940121435*(69322940121435+1)) primeList11 20 1 = true)
    (h12 : reject (490005293940084*(490005293940084+1)) primeList12 21 1 = true)
    (h13 : reject (5819629108725509*(5819629108725509+1)) primeList13 22 1 = true)
    (h14 : reject (76622240600506314*(76622240600506314+1)) primeList14 23 1 = true)
    : OMA.R_oeis_a059958_R1_H2_R1.H1 := by
  intro i
  fin_cases i <;> intro m hm hu
  · exact case0 hm hu
  · exact case1 hm hu
  · exact case2 hm hu
  · exact case3 hm hu
  · exact case4 hm hu
  · exact case5 hm hu
  · exact case6 hm hu
  · exact case7 hm hu
  · exact case8 hm hu
  · exact case9 hm hu
  · exact case10 hm hu
  · exact case11 h11 hm hu
  · exact case12 h12 hm hu
  · exact case13 h13 hm hu
  · exact case14 h14 hm hu


private def rowOf (rows : List (ℕ × List ℕ)) (i : ℕ) : List ℕ :=
  ((rows.drop i).headD (0, [])).2

private theorem joinCached {rows : List (ℕ × List ℕ)} {bound i k a p b : ℕ}
    (suffix : rows.drop i = (p, rowOf rows i) :: rows.drop (i+1))
    (mul : a * p = b)
    (guard : Nat.blt ((rowOf rows i).getD (k+1) 0) a = false)
    (left : fastCached wheel bound (rows.drop (i+1)) k b = true)
    (right : fastCached wheel bound (rows.drop (i+1)) (k+1) a = true) :
    fastCached wheel bound (rows.drop i) (k+1) a = true := by
  rw [suffix, fastCached, guard, mul]
  exact Bool.and_eq_true_iff.mpr ⟨left, right⟩

private theorem primeList_positive {xs : List ℕ}
    (checked : xs.all (fun p => decide (0 < p)) = true) :
    ∀ p ∈ xs, 0 < p :=
  fun p hp => of_decide_eq_true (List.all_eq_true.mp checked p hp)

private abbrev cap11 : ℕ := 4805670027080131775486580660

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowPart11_0 : List (ℕ × List ℕ) := [
  (2, [4805670027080131775486580660, 2402835013540065887743290330, 800945004513355295914430110, 160189000902671059182886022, 22884142986095865597555146, 2080376635099624145232286, 160028971930740318864022, 9413468937102371697883, 495445733531703773572, 21541118849204511894, 742797201696707306, 23961200054732493, 647600001479256, 15795121987298, 367328418309, 7815498261, 147462231, 2499359, 40973, 611, 8, 0, 0, 0, 0]),
  (3, [4805670027080131775486580660, 1601890009026710591828860220, 320378001805342118365772044, 45768285972191731195110292, 4160753270199248290464572, 320057943861480637728044, 18826937874204743395767, 990891467063407547145, 43082237698409023788, 1485594403393414613, 47922400109464987, 1295200002958513, 31590243974597, 734656836618, 15630996523, 294924462, 4998719, 81946, 1223, 17, 0, 0, 0, 0, 0]),
  (5, [4805670027080131775486580660, 961134005416026355097316132, 137304857916575193585330876, 12482259810597744871393716, 960173831584441913184132, 56480813622614230187301, 2972674401190222641436, 129246713095227071366, 4456783210180243840, 143767200328394962, 3885600008875539, 94770731923793, 2203970509855, 46892989571, 884773388, 14996159, 245838, 3669, 51, 0, 0, 0, 0, 0, 0]),
  (7, [4805670027080131775486580660, 686524289582875967926654380, 62411299052988724356968580, 4800869157922209565920660, 282404068113071150936509, 14863372005951113207184, 646233565476135356834, 22283916050901219201, 718836001641974812, 19428000044377697, 473853659618968, 11019852549278, 234464947856, 4423866940, 74980795, 1229193, 18346, 258, 3, 0, 0, 0, 0, 0, 0]),
  (11, [4805670027080131775486580660, 436879093370921070498780060, 33606084105455466961444620, 1976828476791498056555565, 104043604041657792450292, 4523634958332947497838, 155987412356308534408, 5031852011493823690, 135996000310643883, 3316975617332777, 77138967844948, 1641254634998, 30967068584, 524865569, 8604353, 128423, 1808, 24, 0, 0, 0, 0, 0, 0, 0]),
  (13, [4805670027080131775486580660, 369666925160010136575890820, 21745113244706478622111224, 1144479644458235716953222, 49759984541662422476227, 1715861535919393878490, 55350372126432060596, 1495956003417082718, 36486731790660554, 848528646294431, 18053800984987, 340637754433, 5773521261, 94647889, 1412655, 19896, 272, 3, 0, 0, 0, 0, 0, 0, 0]),
  (17, [4805670027080131775486580660, 282686472181184222087445921, 14878235377957064320391890, 646879799041611492190951, 22306199966952120420377, 719554837643616787754, 19447428044422075344, 474327513278587203, 11030872401827609, 234699412804842, 4428290807638, 75055776400, 1230422563, 18364515, 258655, 3543, 44, 0, 0, 0, 0, 0, 0, 0, 0]),
  (19, [4805670027080131775486580660, 252930001425270093446662140, 10996956583707395367246180, 379205399438186047146420, 12232432239941485391820, 330606276755175280860, 8063567725735982460, 187524830831069359, 3989890017682326, 75280943729855, 1275948198811, 20917183587, 312196769, 4397137, 60234, 762, 9, 0, 0, 0, 0, 0, 0, 0, 0]),
  (23, [4805670027080131775486580660, 208942175090440511977677420, 7204902589325534895781980, 232416212558888222444580, 6281519258348330336340, 153207786788983666740, 3562971785790317831, 75807910335964209, 1430337930867249, 24243015777411, 397426488154, 5931738629, 83545614, 1144460, 14486, 174, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (29, [4805670027080131775486580660, 165712759554487302602985540, 5345572888854429116225340, 144474942942011597735820, 3523779096146624335020, 81948351073177310116, 1743581937727176810, 32897772409946732, 557589362880453, 9140809227548, 136429988470, 1921549133, 26322590, 333197, 4014, 45, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (31, [4805670027080131775486580660, 155021613776778444370534860, 4189773345318336334338780, 102189593788252105715580, 2376502181122141993385, 50563876194088127518, 954035399888455236, 16170091523533139, 265083467598903, 3956469665655, 55724924868, 763355135, 9662723, 116418, 1308, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (37, [4805670027080131775486580660, 129882973704868426364502180, 3167877407435815277182980, 73671567614786401794953, 1567480162016731953084, 29575097396542112322, 501272837229527327, 8217587495566021, 122650559635313, 1727472670919, 23664009190, 299544420, 3608968, 40550, 418, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (41, [4805670027080131775486580660, 117211464075125165255770260, 2725848001747096866413261, 57996765994619082264111, 1094278603672058155926, 18547094977492511117, 304050737335942805, 4538070706506609, 63916488824036, 875568340055, 11083143545, 133531849, 1500357, 15467, 153, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (43, [4805670027080131775486580660, 111759768071630971522943736, 2377867405779382372828590, 44865422750554384392992, 760430894077192955813, 12466080230773655013, 186060898966770970, 2620576041785506, 35898301942267, 454408885345, 5474805847, 61514672, 634171, 6278, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (47, [4805670027080131775486580660, 102248298448513442031629375, 1929213178273838528898667, 32698528445319297099977, 536041449923267165573, 8000618655571151724, 112684769796776784, 1543626983517490, 19539582069841, 235416651443, 2645130915, 27269390, 269993, 2621, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (53, [4805670027080131775486580660, 90673019378870410858237370, 1536830836930006963698938, 25193948146393556781949, 376029076811844131073, 5296184180448508888, 72550468225322039, 918360357282557, 11064582617862, 124321153009, 1281661371, 12689716, 123201, 1151, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (59, [4805670027080131775486580660, 81452034357290369076043740, 1335279251758858509443340, 19929541071027738946915, 280697761563770971083, 3845174815942068097, 48673098935975545, 586422878746693, 6589021109513, 67928052675, 672554976, 6529659, 61024, 559, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (61, [4805670027080131775486580660, 78781475853772652057157060, 1175842923190636597868015, 16561167932262487293915, 226865314140582017724, 2871712837222557186, 34598949846054905, 388752245461291, 4007755107848, 39680743642, 385249938, 3600466, 33031, 292, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (67, [4805670027080131775486580660, 71726418314628832469948965, 1010231243868011724928858, 13838784162575503081217, 175174483070575988369, 2110535940609349257, 23713886973138755, 244473061578750, 2420525362165, 23500246234, 219628469, 2014940, 17831, 140, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (71, [4805670027080131775486580660, 67685493339156785570233530, 927198538892558706441555, 11736690365728591220779, 141405908020826400250, 1588830427200296632, 16379695125776253, 162175199265111, 1574516497719, 14715107455, 135000985, 1194698, 9407, 71, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (73, [4805670027080131775486580660, 65831096261371668157350420, 833305015966729976675321, 10039819469478674417774, 112806960331221060873, 1162958353930114029, 11514439147822911, 111790671338086, 1044772629327, 9585069993, 84823628, 667902, 5098, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (79, [4805670027080131775486580660, 60831266165571288297298489, 732906821271943232497572, 8234908104179137443792, 84895959836898324162, 840554057791072516, 8160719007680315, 76268401940937, 699710109549, 6192124863, 48756888, 372189, 2716, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (83, [4805670027080131775486580660, 57899638880483515367308200, 650557740230151858059642, 6706780827114967608862, 66403770565494728800, 644696801606744939, 6025203753334064, 55277098654440, 489177864198, 3851794206, 29403009, 214620, 1544, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (89, [4805670027080131775486580660, 53996292439102604218950344, 556662808650542311535570, 5511512956936062490451, 53509834533359830004, 500091911526727383, 4587999188318599, 40601762728483, 319698919121, 2440449764, 17813501, 128154, 860, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (97, [4805670027080131775486580660, 49542989969898265726665780, 490524653167309561650156, 4762375273469024870389, 44508180125878737106, 408331927760355386, 3613556882835003, 28453203801850, 217200029021, 1585401671, 11405767, 76548, 506, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (101, [4805670027080131775486580660, 47580891357229027480065155, 461950401526495412427817, 4317293472210237499325, 39608196992754472470, 350515017634995331, 2759960768779490, 21068402815110, 153783962154, 1106359439, 7425231, 49173, 313, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (103, [4805670027080131775486580660, 46656990554176036655209520, 436046640693233987431864, 4000427896268201719558, 35402016781134528491, 278756037646728570, 2127908684326172, 15532180177563, 111742303435, 749948345, 4966545, 31634, 194, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (107, [4805670027080131775486580660, 44912803991403100705482062, 412044073315624777114514, 3646407728456856434641, 28711871877613042792, 219174594485595746, 1599814558289020, 11509457253877, 77244679556, 511554169, 3258306, 19989, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (109, [4805670027080131775486580660, 44088715844771851151253033, 390165626944883638506664, 3072170290904595578792, 23451681609958744876, 171180157736925145, 1231511926164929, 8265180712516, 54736296109, 348638828, 2138888, 12807, 74, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (113, [4805670027080131775486580660, 42528053336992316597226377, 334866561708600918088396, 2556233295485503191514, 18658637193324840813, 134234799951977272, 900904697664276, 5966256275922, 38001632330, 233138848, 1396041, 8069, 45, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (127, [4805670027080131775486580660, 37839921473071903743988824, 288854362389861860641136, 2108426002845707011979, 15168532394573431740, 101802230836063300, 674186959179227, 4294184453370, 26344689897, 157752634, 911864, 5094, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (131, [4805670027080131775486580660, 36684504023512456301424279, 267770102361404790521345, 1926403614110825831088, 12928883316180039134, 85621743815761848, 545361425578100, 3345775617043, 20034584533, 115806847, 646965, 3574, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowPart11_32 : List (ℕ × List ℕ) := [
  (137, [4805670027080131775486580660, 35077883409344027558296209, 252358873448518183872634, 1693683714419585126661, 11216448439864802163, 71442346750731223, 438296605832706, 2624530573848, 15170696958, 84752496, 468245, 2451, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (139, [4805670027080131775486580660, 34573165662446991190550940, 232034668875483162352690, 1536653436261477896375, 9787601504850177683, 60046634999080844, 359560688617250, 2078385483336, 11611092085, 64149680, 335862, 1740, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (149, [4805670027080131775486580660, 32252818973692159567024031, 213594827640345427596185, 1360476609174174698064, 8346482264872237411, 49978935717797828, 288895582183802, 1613941799909, 8916805524, 46684845, 241890, 1227, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (151, [4805670027080131775486580660, 31825629318411468711831660, 202711014766952030011666, 1243625857465963374304, 7446861421951876492, 43045441745386569, 240477328186517, 1328604023129, 6956042005, 36041668, 182952, 919, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (157, [4805670027080131775486580660, 30609363229809756531761660, 187787504477360469520010, 1124476074714733350419, 6499861703553371967, 36312076556164089, 200619207492619, 1050362342893, 5442291932, 27625847, 138823, 657, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (163, [4805670027080131775486580660, 29482638202945593714641599, 176542743730213136015817, 1020478287457879398935, 5700996019317762005, 31497215576341226, 164906887834247, 854439833338, 4337258037, 21795266, 103295, 463, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (167, [4805670027080131775486580660, 28776467228024741170578327, 166337960855634342026464, 929262351148795206851, 5134046138943619927, 26879822716982303, 139273692834105, 706973060071, 3552628442, 16837101, 75502, 332, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (173, [4805670027080131775486580660, 27778439462890935118419541, 155186812641848799544243, 857385705203584527868, 4488930393736044648, 23258706703295568, 118064501031957, 593288949909, 2811795971, 12608950, 55546, 242, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (179, [4805670027080131775486580660, 26847318587039842321154081, 148327727000220123321293, 776584958116335724195, 4023756259670133285, 20425158678528595, 102638988334314, 486440703006, 2181348443, 9609464, 41962, 180, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (181, [4805670027080131775486580660, 26550663133039402074511495, 139008707502824094630950, 720252370480953858191, 3656103403456618569, 18372378911842304, 87072885838115, 390461371471, 1720094147, 7511328, 32237, 134, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (191, [4805670027080131775486580660, 25160576058011161128201992, 130365679057052648332652, 661754716025647961079, 3325400583043457090, 15760192336698848, 70673508236317, 311337040688, 1359550396, 5834980, 24414, 101, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (193, [4805670027080131775486580660, 24899844699897055831536687, 126395150760898760566176, 635151511361300304352, 3010196736309480115, 13498640073136682, 59465374771527, 259674125639, 1114481225, 4663101, 19348, 77, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (197, [4805670027080131775486580660, 24394264096853460789271983, 122584241692730958740060, 580967970107729662275, 2605237534115379651, 11476817330904756, 50117106248492, 215094876602, 899978563, 3734350, 14877, 57, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (199, [4805670027080131775486580660, 24149095613467998871791862, 114450690111222743468207, 513231794220729791337, 2260933014188236966, 9873069930952999, 42373690690785, 177295776948, 735667124, 2930944, 11404, 43, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (211, [4805670027080131775486580660, 22775687332133325950173368, 102133127049925228476113, 449925669823459156282, 1964740916259646970, 8432364447466296, 35281859612829, 146397757729, 583257998, 2269486, 8629, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (223, [4805670027080131775486580660, 21550089807534223208460002, 94934316332749881975594, 414560333330785510810, 1779228898415388458, 7444472378307064, 30889926880942, 123067437772, 478861625, 1820766, 6768, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (227, [4805670027080131775486580660, 21170352542203223680557624, 92446954332765168910731, 396768044346631626226, 1660117340362475423, 6888453694450105, 27444038623307, 106786142503, 406030960, 1509408, 5569, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (229, [4805670027080131775486580660, 20985458633537693342736160, 90066346066685379153374, 376846636262281921143, 1563678988640173946, 6229796767490732, 24240454348212, 92169027939, 342635791, 1264338, 4564, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (233, [4805670027080131775486580660, 20625193249270951826122663, 86297879704062559941935, 358082488398599833783, 1426623459755377823, 5551064045740769, 21106707398253, 78463596276, 289533565, 1045247, 3719, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (239, [4805670027080131775486580660, 20107405971046576466471048, 83433219796873761271664, 332403266123003032954, 1293397922657599350, 4917862823793153, 18282017932316, 67461320783, 243542674, 866699, 3062, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (241, [4805670027080131775486580660, 19940539531452828943927720, 79444380603397724876206, 309122103515166244654, 1175369214886563667, 4369402285823656, 16123255667245, 58206699159, 207141278, 731947, 2498, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (251, [4805670027080131775486580660, 19146095725418851695165660, 74498426947155064961734, 283263980787661843960, 1053025950883501278, 3885704615806277, 14027814497495, 49921048033, 176399463, 602045, 1961, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (257, [4805670027080131775486580660, 18699105163735921305395255, 71099259177703122834202, 264309513671758820944, 975311858567375723, 3520981438871392, 12530183056481, 44276265217, 151113533, 492226, 1582, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (263, [4805670027080131775486580660, 18272509608669702568390040, 67927545013642016982862, 250655147651815560822, 904892229789947873, 3220257045515828, 11379000160833, 38836178023, 126502208, 406759, 1299, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (269, [4805670027080131775486580660, 17864944338587850466492864, 65922303832427492496283, 237986656434756290600, 846927602970662955, 2992677042299162, 10213914820133, 33270080847, 106977751, 341781, 1078, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (271, [4805670027080131775486580660, 17733099730922995481500297, 64018410580949442171481, 227823525199108335129, 805030124378474682, 2747543086615954, 8949651747934, 28777015266, 91939345, 290029, 876, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (277, [4805670027080131775486580660, 17348989267437298828471410, 61740175328958358820182, 218163163706566638940, 744584176472923682, 2425355623690305, 7798571137267, 24915562738, 78597989, 237456, 704, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (281, [4805670027080131775486580660, 17102028566121465393190678, 60431196346718958986539, 206249816882999860022, 671823507762214527, 2160204205023197, 6901610878668, 21771643150, 65775356, 195179, 562, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (283, [4805670027080131775486580660, 16981166173428027475217599, 57956198544122960666271, 188782405681182282300, 607017381611518592, 1939352656905810, 6117831725254, 18482875302, 54845327, 158055, 452, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (293, [4805670027080131775486580660, 16401604187986797868554882, 53425420807774585891058, 171785918996059761707, 548836801904344286, 1731346378247142, 5230653710716, 15521227628, 44729762, 128165, 363, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (307, [4805670027080131775486580660, 15653648296677953666080067, 50333274265845510180321, 160809182957972875975, 507284488826412857, 1532581537239917, 4547719695073, 13105820446, 37552494, 106381, 296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (311, [4805670027080131775486580660, 15452315199614571625358780, 49368419168097672924468, 155736338069708747395, 470502531932654825, 1396149946387699, 4023486877197, 11528615693, 32658967, 90972, 247, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowPart11_64 : List (ℕ × List ℕ) := [
  (313, [4805670027080131775486580660, 15353578361278376279509842, 48434001139679420440094, 146326287431055650876, 434202633326574631, 1251304418808572, 3585399480826, 10156939039, 28292309, 77090, 206, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (317, [4805670027080131775486580660, 15159842356719658597749465, 45800127965920418724318, 135905424231217859716, 391658283087083169, 1122230037498805, 3179121919260, 8855492811, 24129408, 64690, 170, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (331, [4805670027080131775486580660, 14518640565196772735609005, 43082019481296061529997, 124155675738605364639, 355746921887121388, 1007781648405443, 2807191221185, 7649022401, 20506762, 54107, 141, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (337, [4805670027080131775486580660, 14260148448308996366429022, 41095528669478375695760, 117752231144637179644, 333575725622201642, 929180294212260, 2531826414747, 6787738377, 17909599, 46761, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (347, [4805670027080131775486580660, 13849193161614212609471414, 39682501895742729540032, 112415019534681953371, 313133759149531903, 853225501769841, 2287467833163, 6035535179, 15758577, 40510, 102, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (349, [4805670027080131775486580660, 13769828157822727150391348, 39008011778534637819805, 108657414424887570528, 296069249114135069, 793751338107600, 2094330707407, 5468226390, 14057137, 35408, 88, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (353, [4805670027080131775486580660, 13613796110708588599112126, 37921437634285762114518, 103328167940833139276, 277019216999552652, 730921416885363, 1908411010144, 4905940900, 12357533, 30816, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (359, [4805670027080131775486580660, 13386267484902874026425015, 36474843283114098164645, 97787783600842086232, 258015260160533209, 673669086581026, 1731797137740, 4362209414, 10878327, 26597, 63, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (367, [4805670027080131775486580660, 13094468738637961241107849, 35105814312702308957393, 92627478397631422051, 241847202082588569, 621715172448813, 1566033179971, 3905319650, 9548458, 22788, 54, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (373, [4805670027080131775486580660, 12883833852761747387363487, 33994284571930731892779, 88757923164310004941, 228169468288714665, 574734177049659, 1433252311844, 3504284381, 8363447, 19865, 46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (379, [4805670027080131775486580660, 12679868145330162996006809, 33106705340287631843359, 85107211671690570291, 214375848039522847, 534603112318012, 1307098074127, 3119565809, 7409895, 17192, 39, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (383, [4805670027080131775486580660, 12547441323969012468633369, 32255633223570726140445, 81248446406979159043, 202614579568526581, 495390170094197, 1182315441752, 2808350217, 6515893, 15048, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (389, [4805670027080131775486580660, 12353907524627588111790695, 31118154973873017913830, 77601383974745680583, 189734435146077458, 452826814191115, 1075598133470, 2495587316, 5763481, 13128, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (397, [4805670027080131775486580660, 12104962284836603968480052, 30186938366176069746833, 73806695271824131410, 176149630720343989, 418407673920056, 970783466171, 2241994148, 5107048, 11528, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (401, [4805670027080131775486580660, 11984214531371899689492719, 29301258022914180169908, 69931403395976563651, 166107846546262621, 385401036070214, 890071676836, 2027498124, 4576745, 10193, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (409, [4805670027080131775486580660, 11749804467188586248133449, 28042492761786602024184, 66609246465051311221, 154545815464156174, 356918742411446, 813026748089, 1835274826, 4087471, 8944, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (419, [4805670027080131775486580660, 11469379539570720227891600, 27243181804205986289528, 63209238524839875381, 145979765646281467, 332527939968750, 750627403992, 1671775955, 3658153, 7935, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (421, [4805670027080131775486580660, 11414893175962308255312543, 26484670941907907784947, 61165521805791934838, 139329206846906457, 314512882272926, 700474125329, 1532766138, 3324872, 7181, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (431, [4805670027080131775486580660, 11150046466543229177463064, 25750684680238404566889, 58657596082547618603, 132409923436902073, 294899606763701, 645294544340, 1399771245, 3023264, 6473, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (433, [4805670027080131775486580660, 11098545097182752368329285, 25281423911578023618062, 57068677001304793720, 127101730515155442, 278121948610843, 603301406964, 1303026796, 2790207, 5825, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (439, [4805670027080131775486580660, 10946856553713284226620912, 24710737141564975680859, 55035049313062306638, 120426803748495200, 261229509215824, 564210603057, 1208159749, 2522254, 5179, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (443, [4805670027080131775486580660, 10848013605147024323897473, 24160386648434352614470, 52867366845589393029, 114679754545747056, 247688454742434, 530382130069, 1107269582, 2273654, 4630, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (449, [4805670027080131775486580660, 10703051285256418208210647, 23420243512596101112058, 50803131263765946013, 109725985450898371, 234959283620767, 490520425095, 1007228798, 2051382, 4110, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (457, [4805670027080131775486580660, 10515689337155649399314180, 22810605937430909759900, 49266967467453368811, 105496718345724558, 220243670867900, 452245730734, 921070734, 1845833, 3669, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (461, [4805670027080131775486580660, 10424446913405925760274578, 22515004132626189547029, 48212000283996123227, 100651357586630737, 206676298945853, 420929325755, 843545742, 1677029, 3294, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (463, [4805670027080131775486580660, 10379416905140673381180519, 22225732130922212807667, 46400275847436769953, 95277773814038541, 194048419173194, 388874587521, 773110511, 1518881, 2915, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (467, [4805670027080131775486580660, 10290513976616984529949851, 21483327717363224488413, 44113609275899844945, 89844418077189093, 180048934022423, 357950167042, 703241978, 1349792, 2580, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (479, [4805670027080131775486580660, 10032714044008625836088894, 20601055531845227589504, 41957343242047306699, 84082852188471556, 167162728008889, 328414003946, 630353174, 1205264, 2227, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (487, [4805670027080131775486580660, 9867905599753864015372855, 20097567412940659909109, 40275686198277875569, 80070946716258201, 157310307890487, 301939170615, 577321549, 1067137, 1950, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (491, [4805670027080131775486580660, 9787515330102101375736416, 19614259178561325402277, 38994551050817744338, 76610119942667474, 147044376089572, 281155594817, 519696108, 950084, 1705, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (499, [4805670027080131775486580660, 9630601256673610772518197, 19146324565951512470215, 37615568891849729803, 72198788659980287, 138047397055411, 255170789381, 466491388, 837506, 1487, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (503, [4805670027080131775486580660, 9554015958409804722637337, 18770168877033015172175, 36027195541330163478, 68885651130650408, 127330223901387, 232779202744, 417915983, 742301, 1304, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowPart11_96 : List (ℕ × List ℕ) := [
  (509, [4805670027080131775486580660, 9441394945147606631604284, 18121679357289072229566, 34649482518717155314, 64047102622397699, 117087938980617, 210211739642, 373377867, 656200, 1149, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (521, [4805670027080131775486580660, 9223934792860137764849483, 17636586602027032055161, 32599975234800428937, 59597760941134239, 106997775477799, 190049334774, 334005860, 584948, 1013, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (523, [4805670027080131775486580660, 9188661619656083700739159, 16984587097331023476412, 31050433450330938713, 55745841023933462, 99015703417288, 174017053457, 304758412, 528177, 899, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (541, [4805670027080131775486580660, 8882939051904125278163735, 16239376694523080947282, 29155074855517200982, 51785212887241920, 91010918958245, 159388649664, 276236827, 470590, 793, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (547, [4805670027080131775486580660, 8785502791736986792480037, 15772895496834805731562, 28015800171997878741, 49236907156411034, 86229259468320, 149444123861, 254589648, 429324, 716, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (557, [4805670027080131775486580660, 8627773836768638735164417, 15324642694082839671695, 26932588214556835978, 47167404929171341, 81745935752463, 139260537908, 234840704, 392054, 652, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (563, [4805670027080131775486580660, 8535825980604141697134246, 15001451635508157639954, 26272244545548437197, 45532486214122074, 77568119615199, 130806272538, 218374411, 363351, 598, 598, 598, 598, 598, 598, 598, 598, 598, 598, 598, 598, 598, 598, 598, 598]),
  (569, [4805670027080131775486580660, 8445817270791092751294517, 14791273679143770142372, 25634789738550728149, 43670851343357288, 73643931439051, 122944793721, 204567044, 337013, 337013, 337013, 337013, 337013, 337013, 337013, 337013, 337013, 337013, 337013, 337013, 337013, 337013, 337013, 337013, 337013]),
  (571, [4805670027080131775486580660, 8416234723432805211009773, 14586195361235364317174, 24848714414370296962, 41903396988820062, 69955587627412, 116398648298, 191760540, 191760540, 191760540, 191760540, 191760540, 191760540, 191760540, 191760540, 191760540, 191760540, 191760540, 191760540, 191760540, 191760540, 191760540, 191760540, 191760540, 191760540]),
  (577, [4805670027080131775486580660, 8328717551265393025106725, 14188615930605439565769, 23926839680616255591, 39944640535252513, 66463628178456, 109495268827, 109495268827, 109495268827, 109495268827, 109495268827, 109495268827, 109495268827, 109495268827, 109495268827, 109495268827, 109495268827, 109495268827, 109495268827, 109495268827, 109495268827, 109495268827, 109495268827, 109495268827, 109495268827]),
  (587, [4805670027080131775486580660, 8186831391959338629449030, 13805786495715579476305, 23048057588840700294, 38349513458969551, 63178770113623, 63178770113623, 63178770113623, 63178770113623, 63178770113623, 63178770113623, 63178770113623, 63178770113623, 63178770113623, 63178770113623, 63178770113623, 63178770113623, 63178770113623, 63178770113623, 63178770113623, 63178770113623, 63178770113623, 63178770113623, 63178770113623, 63178770113623]),
  (593, [4805670027080131775486580660, 8103996672985045152591198, 13529209804649491072773, 22511164400415126576, 37085938056697078, 37085938056697078, 37085938056697078, 37085938056697078, 37085938056697078, 37085938056697078, 37085938056697078, 37085938056697078, 37085938056697078, 37085938056697078, 37085938056697078, 37085938056697078, 37085938056697078, 37085938056697078, 37085938056697078, 37085938056697078, 37085938056697078, 37085938056697078, 37085938056697078, 37085938056697078, 37085938056697078]),
  (599, [4805670027080131775486580660, 8022821414157148206154558, 13349120489446170060157, 21991961267621367479, 21991961267621367479, 21991961267621367479, 21991961267621367479, 21991961267621367479, 21991961267621367479, 21991961267621367479, 21991961267621367479, 21991961267621367479, 21991961267621367479, 21991961267621367479, 21991961267621367479, 21991961267621367479, 21991961267621367479, 21991961267621367479, 21991961267621367479, 21991961267621367479, 21991961267621367479, 21991961267621367479, 21991961267621367479, 21991961267621367479, 21991961267621367479]),
  (601, [4805670027080131775486580660, 7996123173178255866034244, 13173184799305199120320, 13173184799305199120320, 13173184799305199120320, 13173184799305199120320, 13173184799305199120320, 13173184799305199120320, 13173184799305199120320, 13173184799305199120320, 13173184799305199120320, 13173184799305199120320, 13173184799305199120320, 13173184799305199120320, 13173184799305199120320, 13173184799305199120320, 13173184799305199120320, 13173184799305199120320, 13173184799305199120320, 13173184799305199120320, 13173184799305199120320, 13173184799305199120320, 13173184799305199120320, 13173184799305199120320, 13173184799305199120320]),
  (607, [4805670027080131775486580660, 7917084064382424671312323, 7917084064382424671312323, 7917084064382424671312323, 7917084064382424671312323, 7917084064382424671312323, 7917084064382424671312323, 7917084064382424671312323, 7917084064382424671312323, 7917084064382424671312323, 7917084064382424671312323, 7917084064382424671312323, 7917084064382424671312323, 7917084064382424671312323, 7917084064382424671312323, 7917084064382424671312323, 7917084064382424671312323, 7917084064382424671312323, 7917084064382424671312323, 7917084064382424671312323, 7917084064382424671312323, 7917084064382424671312323, 7917084064382424671312323, 7917084064382424671312323, 7917084064382424671312323])]

private def rows11 : List (ℕ × List ℕ) := rowPart11_0 ++ rowPart11_32 ++ rowPart11_64 ++ rowPart11_96

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowsOk11 : rows11 = prepare cap11 primeList11 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check11_0 : fastCached wheel cap11 (rows11.drop 16) 4 32589158477190044730 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check11_1 : fastCached wheel cap11 (rows11.drop 16) 5 614889782588491410 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check11_2 : fastCached wheel cap11 (rows11.drop 15) 6 13082761331670030 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check11_3 : fastCached wheel cap11 (rows11.drop 14) 7 304250263527210 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check11_4 : fastCached wheel cap11 (rows11.drop 13) 8 7420738134810 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check11_5 : fastCached wheel cap11 (rows11.drop 12) 9 200560490130 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check11_6 : fastCached wheel cap11 (rows11.drop 11) 10 6469693230 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check11_7 : fastCached wheel cap11 (rows11.drop 10) 11 223092870 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check11_8 : fastCached wheel cap11 (rows11.drop 9) 12 9699690 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check11_9 : fastCached wheel cap11 (rows11.drop 8) 13 510510 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check11_10 : fastCached wheel cap11 (rows11.drop 7) 14 30030 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check11_11 : fastCached wheel cap11 (rows11.drop 6) 15 2310 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check11_12 : fastCached wheel cap11 (rows11.drop 5) 16 210 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check11_13 : fastCached wheel cap11 (rows11.drop 4) 17 30 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check11_14 : fastCached wheel cap11 (rows11.drop 3) 18 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check11_15 : fastCached wheel cap11 (rows11.drop 2) 19 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check11_16 : fastCached wheel cap11 (rows11.drop 1) 20 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert11 : reject (69322940121435*(69322940121435+1)) primeList11 20 1 = true := by
  apply wheelSearch_sound
  change search wheel cap11 primeList11 20 1 = true
  rw [← cached_eq wheel cap11 primeList11 (primeList_positive (by decide +kernel)) 20 1 (by decide),
    ← rowsOk11, ← fastCached_eq]
  change fastCached wheel cap11 (rows11.drop 0) 20 1 = true
  exact
    (joinCached (rows := rows11) (bound := cap11) (i := 0) (k := 19) (a := 1) (p := 2) (b := 2) rfl rfl (by decide +kernel)
      (joinCached (rows := rows11) (bound := cap11) (i := 1) (k := 18) (a := 2) (p := 3) (b := 6) rfl rfl (by decide +kernel)
        (joinCached (rows := rows11) (bound := cap11) (i := 2) (k := 17) (a := 6) (p := 5) (b := 30) rfl rfl (by decide +kernel)
          (joinCached (rows := rows11) (bound := cap11) (i := 3) (k := 16) (a := 30) (p := 7) (b := 210) rfl rfl (by decide +kernel)
            (joinCached (rows := rows11) (bound := cap11) (i := 4) (k := 15) (a := 210) (p := 11) (b := 2310) rfl rfl (by decide +kernel)
              (joinCached (rows := rows11) (bound := cap11) (i := 5) (k := 14) (a := 2310) (p := 13) (b := 30030) rfl rfl (by decide +kernel)
                (joinCached (rows := rows11) (bound := cap11) (i := 6) (k := 13) (a := 30030) (p := 17) (b := 510510) rfl rfl (by decide +kernel)
                  (joinCached (rows := rows11) (bound := cap11) (i := 7) (k := 12) (a := 510510) (p := 19) (b := 9699690) rfl rfl (by decide +kernel)
                    (joinCached (rows := rows11) (bound := cap11) (i := 8) (k := 11) (a := 9699690) (p := 23) (b := 223092870) rfl rfl (by decide +kernel)
                      (joinCached (rows := rows11) (bound := cap11) (i := 9) (k := 10) (a := 223092870) (p := 29) (b := 6469693230) rfl rfl (by decide +kernel)
                        (joinCached (rows := rows11) (bound := cap11) (i := 10) (k := 9) (a := 6469693230) (p := 31) (b := 200560490130) rfl rfl (by decide +kernel)
                          (joinCached (rows := rows11) (bound := cap11) (i := 11) (k := 8) (a := 200560490130) (p := 37) (b := 7420738134810) rfl rfl (by decide +kernel)
                            (joinCached (rows := rows11) (bound := cap11) (i := 12) (k := 7) (a := 7420738134810) (p := 41) (b := 304250263527210) rfl rfl (by decide +kernel)
                              (joinCached (rows := rows11) (bound := cap11) (i := 13) (k := 6) (a := 304250263527210) (p := 43) (b := 13082761331670030) rfl rfl (by decide +kernel)
                                (joinCached (rows := rows11) (bound := cap11) (i := 14) (k := 5) (a := 13082761331670030) (p := 47) (b := 614889782588491410) rfl rfl (by decide +kernel)
                                  (joinCached (rows := rows11) (bound := cap11) (i := 15) (k := 4) (a := 614889782588491410) (p := 53) (b := 32589158477190044730) rfl rfl (by decide +kernel)
                                    check11_0
                                    check11_1)
                                  check11_2)
                                check11_3)
                              check11_4)
                            check11_5)
                          check11_6)
                        check11_7)
                      check11_8)
                    check11_9)
                  check11_10)
                check11_11)
              check11_12)
            check11_13)
          check11_14)
        check11_15)
      check11_16)

private abbrev cap12 : ℕ := 240105188089308611618275867140

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowPart12_0 : List (ℕ × List ℕ) := [
  (2, [240105188089308611618275867140, 120052594044654305809137933570, 40017531348218101936379311190, 8003506269643620387275862238, 1143358038520517198182266034, 103941639865501563471115094, 7995510758884735651624238, 470324162287337391272014, 24753903278280915330106, 1076256664273083275222, 37112298768037354318, 1197170928001204978, 32355971027059594, 789170025050234, 18352791280238, 390484920856, 7367640016, 124875254, 2047135, 30554, 430, 5, 0, 0, 0]),
  (3, [240105188089308611618275867140, 80035062696436203872758622380, 16007012539287240774551724476, 2286716077041034396364532068, 207883279731003126942230188, 15991021517769471303248476, 940648324574674782544028, 49507806556561830660212, 2152513328546166550444, 74224597536074708636, 2394341856002409956, 64711942054119188, 1578340050100468, 36705582560476, 780969841712, 14735280032, 249750509, 4094270, 61108, 860, 11, 0, 0, 0, 0]),
  (5, [240105188089308611618275867140, 48021037617861722323655173428, 6860148231123103189093596204, 623649839193009380826690564, 47973064553308413909745428, 2821944973724024347632084, 148523419669685491980636, 6457539985638499651332, 222673792608224125908, 7183025568007229868, 194135826162357564, 4735020150301404, 110116747681428, 2342909525136, 44205840096, 749251527, 12282811, 183325, 2582, 35, 0, 0, 0, 0, 0]),
  (7, [240105188089308611618275867140, 34300741155615515945467981020, 3118249195965046904133452820, 239865322766542069548727140, 14109724868620121738160420, 742617098348427459903180, 32287699928192498256660, 1113368963041120629540, 35915127840036149340, 970679130811787820, 23675100751507020, 550583738407140, 11714547625683, 221029200484, 3746257635, 61414059, 916627, 12910, 176, 2, 0, 0, 0, 0, 0]),
  (11, [240105188089308611618275867140, 21827744371755328328934169740, 1679057259365794486841089980, 98768074080340852167122940, 5198319688438992219322260, 226013899497347487796620, 7793582741287844406780, 251405894880253045380, 6794753915682514740, 165725705260549140, 3854086168849980, 82001833379786, 1547204403392, 26223803447, 429898417, 6416394, 90371, 1237, 15, 0, 0, 0, 0, 0, 0]),
  (13, [240105188089308611618275867140, 18469629853023739355251989780, 1086448814883749373838352340, 57181516572828914412544860, 2486152894470822365762820, 85729410154166288474580, 2765464843682783499180, 74742293072507662140, 1822982757866040540, 42394947857349780, 902020167177654, 17019248437314, 288461837920, 4728882588, 70580337, 994089, 13617, 172, 2, 0, 0, 0, 0, 0, 0]),
  (17, [240105188089308611618275867140, 14123834593488741859898580420, 743359715446775887363083180, 32319987628120690754916660, 1114482332004161750169540, 35951042967876185489340, 971649809942599607820, 23698775852258527020, 551134322145547140, 11726262173309513, 221250229685085, 3750003892967, 61475473655, 917544382, 12923160, 177029, 2240, 26, 0, 0, 0, 0, 0, 0, 0]),
  (19, [240105188089308611618275867140, 12637115162595190085172414060, 549439789678051742833583220, 18946199644070749752882180, 611167730453895153318780, 16518046769024193332940, 402879189488394959340, 9369283476474301380, 199346456946261731, 3761253904646447, 63750066180448, 1045083052138, 15598254509, 219693725, 3009503, 38094, 458, 5, 0, 0, 0, 0, 0, 0, 0]),
  (23, [240105188089308611618275867140, 10439356003882983113838081180, 359977793237344245304761420, 11612186878624007913056820, 313842888611459673325860, 7654704600279504227460, 178016386053011726220, 3787582681978972898, 71463824188282507, 1211251257428517, 19856577990631, 296366835681, 4174180784, 57180558, 723804, 8720, 97, 1, 0, 0, 0, 0, 0, 0, 0]),
  (29, [240105188089308611618275867140, 8279489244458917642009512660, 267080298208352182000306860, 7218386438063572486494780, 176058205806428597231580, 4094376879219269703060, 87114401685516376660, 1643667956330497672, 27858778920855892, 456701293784522, 6816437220664, 96006158037, 1315152849, 16647504, 200572, 2253, 23, 0, 0, 0, 0, 0, 0, 0, 0]),
  (31, [240105188089308611618275867140, 7745328648042213278008898940, 209333206703843602108348620, 5105687968386429319715820, 118736929497358821388740, 2526317648879974923164, 47666370733584432512, 807904588704820890, 13244337519751162, 197676679399271, 2784178583088, 38139432645, 482777628, 5816597, 65355, 673, 6, 0, 0, 0, 0, 0, 0, 0, 0]),
  (37, [240105188089308611618275867140, 6489329407819151665358807220, 158276327019979308911190420, 3680844814418123463050940, 78315847115279222618105, 1477657492741117407888, 25045042249849447591, 410574463112286026, 6127977061377403, 86309536075738, 1182322411996, 14966106480, 180314535, 2026006, 20886, 206, 2, 0, 0, 0, 0, 0, 0, 0, 0]),
  (41, [240105188089308611618275867140, 5856224099739234429714045540, 136191258133470568132884780, 2897686343265331236869888, 54673327231421344091884, 926666563244429560879, 15191255135154582965, 226735151270963924, 3193452834802308, 43745929243867, 553745939795, 6671637828, 74962222, 772806, 7651, 74, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (43, [240105188089308611618275867140, 5583841583472293293448275980, 118805140073878580711665446, 2241606416488275107767272, 37993329093021611996055, 622841460541337901574, 9296141202109520919, 130931566226894660, 1793583098998556, 22703583531627, 273537150983, 3073451134, 31685063, 313713, 3045, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (47, [240105188089308611618275867140, 5108621023176778970601614194, 96389075908995829633992720, 1633713150999929315830385, 26782182803277529767711, 399734071690709399518, 5630057347756470415, 77124073256937950, 976254091859974, 11762097492288, 132158398789, 1362457719, 13489680, 130967, 1223, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (53, [240105188089308611618275867140, 4530286567722803992797657870, 76784518096996677844028099, 1258762591754043899082427, 18787501369463341777349, 264612695344554109540, 3624831443076083692, 45883942317418780, 552818582137575, 6211444743118, 64035512815, 634014978, 6155485, 57527, 527, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (59, [240105188089308611618275867140, 4069579459140823925733489273, 66714417362964326651368676, 995737572581557114199532, 14024472853261367805627, 192116066483032435693, 2431848942823195388, 29299384853291510, 329206571385297, 3393882179229, 33602793853, 326240717, 3048978, 27972, 247, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (61, [240105188089308611618275867140, 3936150624414895272430751920, 58748516782311869737772416, 827443898342420700532005, 11334847922498913705917, 143479087626568527923, 1728663706344199131, 19423187711732574, 200239048574562, 1982564837371, 19248202304, 179889741, 1650364, 14604, 114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (67, [240105188089308611618275867140, 3583659523721024054004117420, 50474077798887662732452358, 691425723272433736060991, 8752224345220680203303, 105448486086996147027, 1184814450415687045, 12214581963048320, 120936455079686, 1174140340579, 10973274211, 100672240, 890904, 7014, 53, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (71, [240105188089308611618275867140, 3381763212525473403074307987, 46325523459253060316086410, 586399031129785573621346, 7065048567828741850859, 79382568177851032032, 818376991524237443, 8102742490338984, 78667402818825, 735209372138, 6745040111, 59690620, 470004, 3587, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (73, [240105188089308611618275867140, 3289112165606967282442135166, 41634331210214775727115635, 501618448315840671411031, 5636162340627423274281, 58104766398220858497, 575294716814067905, 5585385600136581, 52199865421837, 478897847906, 4238034052, 33370346, 254735, 1859, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (79, [240105188089308611618275867140, 3039306178345678628079441356, 36618146727056369013005317, 411439850865801899022531, 4241647947070122670335, 41996514327426957132, 407733148809970457, 3810590175794116, 34959542897193, 309376485815, 2436035321, 18595689, 135734, 976, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (83, [240105188089308611618275867140, 2892833591437453152027420086, 32503748218398350022780000, 335090187818539690956494, 3317724631866729613430, 32210918755987666149, 301036623887735197, 2761803888878304, 24440742379454, 192446790389, 1469059468, 10723061, 77144, 517, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (89, [240105188089308611618275867140, 2697811102127063051890740080, 27812485588938794349389072, 275371144444938557914743, 2673506256746976290434, 24986039782682021405, 229229722776899278, 2028581617494683, 15973083602320, 121931935895, 890014130, 6402979, 42973, 284, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (97, [240105188089308611618275867140, 2475311217415552697095627496, 24508031855599531654412153, 237942056850480889848661, 2223757540658699905127, 20401445327144035826, 180543763957026865, 1421604440606510, 10851942294706, 79211257625, 569865162, 3824598, 25328, 161, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (101, [240105188089308611618275867140, 2377279089993154570477978882, 23080379514496646315320183, 215704481443893890797384, 1978940196732971475205, 17512745103831605975, 137895630738831543, 1052638402586500, 7683491989682, 55276920789, 370986045, 2456861, 15648, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (103, [240105188089308611618275867140, 2331118330964161277847338515, 21786152625833282970535873, 199872959870030118995741, 1768787255486992203502, 13927458704621985854, 106316478661236533, 776032690957930, 5582968999697, 37469590601, 248142984, 1580528, 9696, 58, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (107, [240105188089308611618275867140, 2243973720460828145965195020, 20586914866613102256561422, 182185087315160196960720, 1434528246576064542997, 10950597302107362923, 79931367168666882, 575045806968826, 3859367832005, 25558727364, 162794441, 998738, 5980, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (109, [240105188089308611618275867140, 2202799890727601941452072175, 19493804342722141074797098, 153494522383638906100764, 1171713911325487832830, 8552656287047356444, 61529901345664434, 412952358024593, 2734783827977, 17419005273, 106865063, 639910, 3698, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (113, [240105188089308611618275867140, 2124824673356713377152883780, 16730902939816640764983336, 127716816334478173778498, 932239535288161852397, 6706759246677423398, 45011807024680693, 298091437249541, 1898671574837, 11648291870, 69750250, 403180, 2252, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (127, [240105188089308611618275867140, 1890592032199280406443117064, 14432000245796033636970359, 105343067487562289320951, 757863794874548844035, 5086334193788918416, 33684332409198135, 214549887956676, 1316256981329, 7881778331, 45559412, 254521, 1406, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (131, [240105188089308611618275867140, 1832864031216096271895235627, 13378569570920410743760843, 96248701949067703192524, 645964442611192638876, 4277910215968163171, 27247835770497854, 167164636628821, 1000985848076, 5786045364, 32324275, 178587, 935, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowPart12_32 : List (ℕ × List ℕ) := [
  (137, [240105188089308611618275867140, 1752592613790573807432670563, 12608579955327869118220651, 84621341982066235692756, 560406238291829375448, 3569466485935218951, 21898567398375576, 131129146098057, 757971942763, 4234480127, 23394917, 122486, 634, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (139, [240105188089308611618275867140, 1727375453879918069196229260, 11593123851543074289907578, 76775654645980624436474, 489016908573124996410, 3000103733577453965, 17964693015433856, 103842156158577, 580123777422, 3205103742, 16780647, 86946, 441, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (149, [240105188089308611618275867140, 1611444215364487326297153470, 10671815995791306796669890, 67973350291664374501082, 417014418967266101233, 2497092329145305995, 14434059706042231, 80637205061688, 445509420230, 2332510053, 12085544, 61347, 308, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (151, [240105188089308611618275867140, 1590100583372904712703813689, 10128029193457991800661233, 62135148426122649083811, 372066757042650593316, 2150674896200292446, 12014943554191577, 66380903614318, 347543997980, 1800746103, 9140843, 45933, 217, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (157, [240105188089308611618275867140, 1529332408212156761899846287, 9382407412344520011655498, 56182080313440239590751, 324751909326244159484, 1814256476682928265, 10023516445762034, 52479143695089, 271912661632, 1380267317, 6936016, 32872, 147, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (163, [240105188089308611618275867140, 1473037963738089641829913295, 8820586609210117615747983, 50986049764220333039005, 284838266839219737648, 1573692081984639434, 8239225560129002, 42690287876316, 216701968915, 1088954617, 5160922, 23143, 101, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (167, [240105188089308611618275867140, 1437755617301249171366921360, 8310726111567914285357926, 46428637494792817236636, 256511809363496227826, 1342993766301027370, 6958516923839520, 35322420933195, 177499602679, 841230344, 3772333, 16618, 72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (173, [240105188089308611618275867140, 1387891260631841685654773798, 7753582461630400478518289, 42837472163703870047062, 224279958972271570927, 1162072326281199849, 5898844295843654, 29642433647455, 140485467523, 629979674, 2775240, 12118, 52, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (179, [240105188089308611618275867140, 1341369765862059282783664062, 7410882684320769518141790, 38800432902202981770375, 201038512446647573939, 1020500063180952151, 5128141021009809, 24303985881563, 108986483773, 480116668, 2096579, 8998, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (181, [240105188089308611618275867140, 1326548000493417743747380481, 6945277489494333736897280, 35985893727949915735219, 182669511309390435204, 917937242760755955, 4350413472799791, 19508580595514, 85940883680, 375287701, 1610676, 6739, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (191, [240105188089308611618275867140, 1257095225598474406378407681, 6513446764758934748074651, 33063181546999668771952, 166146640939696827999, 787424838576762218, 3531053087788171, 15555299946203, 67927074000, 291532506, 1219801, 5061, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (193, [240105188089308611618275867140, 1244068332068956536882258378, 6315067675476936735442935, 31734008419482094147954, 150398144168161583639, 674431139767540733, 2971062289724849, 12974071134169, 55682708730, 232982044, 966730, 3851, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (197, [240105188089308611618275867140, 1218808061367048789940486635, 6124663624960044170555209, 29026841824455185642441, 130165209975135361625, 573415021916895866, 2503995728894741, 10746762784955, 44965534665, 186578982, 743342, 2892, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (199, [240105188089308611618275867140, 1206558734117128701599376216, 5718287839417671571561024, 25642546365101666240183, 112962759317628485639, 493287158592264129, 2117112268636326, 8858210329022, 36756059456, 146438483, 569799, 2166, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (211, [240105188089308611618275867140, 1137939280044116642740643920, 5102866726655231581796609, 22479589104208068642275, 98164144559860561756, 421305341458629020, 1762783855475435, 7314455831848, 29141258294, 113390110, 431141, 1602, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (223, [240105188089308611618275867140, 1076704879324253863759084606, 4743193300987902483520196, 20712634502130578530655, 88895427047770723307, 371947393505316833, 1543350180519986, 6148805500079, 23925313229, 90970772, 338181, 1247, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (227, [240105188089308611618275867140, 1057732106120302253825003820, 4618917493975119012336261, 19823680231652871297580, 82944268751685653964, 344167090255957070, 1371183626517757, 5335344850263, 20286482320, 75414432, 278282, 1004, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (229, [240105188089308611618275867140, 1048494271132352015800331297, 4499975412585201784550778, 18828349006632643450003, 78125929488102254979, 311258683219530896, 1211123281009847, 4605031486729, 17119076158, 63170022, 228050, 811, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (233, [240105188089308611618275867140, 1030494369482011208662128185, 4311691922518875350050745, 17890837852775416390252, 71278238457272575259, 277347231351255156, 1054552210461046, 3920268440375, 14465935204, 52223592, 185849, 656, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (239, [240105188089308611618275867140, 1004624217946897956561823711, 4168565219696672018928729, 16607829560544510035572, 64621904904842451500, 245710665037423769, 913422546607523, 3370562902610, 12168097121, 43302836, 153013, 522, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (241, [240105188089308611618275867140, 996287087507504612523966253, 3969271264970137898501857, 15444635272257345908567, 58724848943944281021, 218307988639198070, 805564533723978, 2908175211999, 10349377978, 36570240, 124813, 406, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (251, [240105188089308611618275867140, 956594374857803233538947677, 3722157100614020363964776, 14152688595490571726101, 52612225262046735041, 194141052627478727, 700870226091980, 2494200092854, 8813427889, 30079958, 97980, 315, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (257, [240105188089308611618275867140, 934261432254119111355159016, 3552324837468133503251555, 13205668540773730495358, 48729404209497160499, 175918426749087222, 626044223306360, 2212170400375, 7550069625, 24593060, 79077, 252, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (263, [240105188089308611618275867140, 912947483229310310335649684, 3393856814978848737307247, 12523456881840770248366, 45211035674515416059, 160893365389734576, 568527792896588, 1940367893845, 6320416592, 20322882, 64929, 204, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (269, [240105188089308611618275867140, 892584342339437217911806197, 3293669159924122575320318, 11890502382397554423539, 42314955097500193678, 149522809531802804, 510316756081238, 1662269563782, 5344918211, 17076416, 53868, 162, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (271, [240105188089308611618275867140, 885997004019588972761165561, 3198545140864942139932005, 11382722921227552099402, 40221635764054954414, 137275207385853086, 447150512657501, 1437782998898, 4593555907, 14490712, 43778, 129, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (277, [240105188089308611618275867140, 866805733174399319921573527, 3084717911652666618937984, 10900063292058892646423, 37201581201566186506, 121177788930183017, 389639192701553, 1244853650803, 3926983125, 11863997, 35204, 101, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (281, [240105188089308611618275867140, 854466861527788653445821591, 3019317531900313263059440, 10304837992833833662318, 33566247533660695968, 107930056378330212, 344824461272620, 1087774325781, 3286327268, 9751712, 28102, 80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (283, [240105188089308611618275867140, 848428226463988026919702710, 2895659475986307259111613, 9432115556958655567138, 30328345842310789604, 96895673617606356, 305664585544499, 923457962370, 2740231342, 7896920, 22627, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (293, [240105188089308611618275867140, 819471631704124954328586577, 2669288702619299525500282, 8582921873373953458200, 27421475633782598907, 86503077709093371, 261338603350735, 775485469883, 2234828443, 6403519, 18140, 50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (307, [240105188089308611618275867140, 782101589867454760971582629, 2514796108898568363252677, 8034492360698301480040, 25345401768764357981, 76572210781765431, 227217242675861, 654804733936, 1876231329, 5315102, 14805, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (311, [240105188089308611618275867140, 772042405431860487518571920, 2466589154734378554372434, 7781038343010657900228, 23507668710001987613, 69755693501489577, 201025053318413, 576003018104, 1631736595, 4545227, 12384, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowPart12_64 : List (ℕ × List ℕ) := [
  (313, [240105188089308611618275867140, 767109227122391730409827051, 2419902924676314606971063, 7310884968810618147948, 21694020678963258599, 62518791582026681, 179136938630448, 507470081106, 1413565685, 3851677, 10326, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (317, [240105188089308611618275867140, 757429615423686471981942798, 2288306995237723480307984, 6790228472515499941566, 19568381765174351416, 56069861791330519, 158838135386205, 442446059571, 1205575094, 3232104, 8527, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (331, [240105188089308611618275867140, 725393317490358343257631018, 2152502425787413481476649, 6203177019560269399068, 17774146187851774782, 50351688917427124, 140255400884198, 382167304861, 1024577224, 2703369, 7058, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (337, [240105188089308611618275867140, 712478302935633862368771119, 2053251593474449171091559, 5883242388178937452984, 16666409031668378053, 46424537692669576, 126497377909181, 339135061418, 894815465, 2336332, 6005, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (347, [240105188089308611618275867140, 691945787000889370657855524, 1982652684816301921655746, 5616579843672243404123, 15645069202429647365, 42629616355394134, 114288515698107, 301552811868, 787344156, 2024020, 5098, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (349, [240105188089308611618275867140, 687980481631256766814544031, 1948953205754268461231002, 5428839013243087635740, 14792476875321764675, 39658114947243336, 104638825718320, 273208422241, 702335275, 1769106, 4411, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (353, [240105188089308611618275867140, 680184668808239692969620020, 1894664815621837584873593, 5162574429487295871590, 13840682116587924588, 36518950175693732, 95349739362124, 245115011213, 617418164, 1539696, 3764, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (359, [240105188089308611618275867140, 668816679914508667460378460, 1822388773609015442671330, 4885760787155537379815, 12891189412019887545, 33658457994829993, 86525598958431, 217948611985, 543512748, 1328882, 3171, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]),
  (367, [240105188089308611618275867140, 654237569725636543919007812, 1753988122588837919353908, 4627936998915139628902, 12083386420143967699, 31062690026077037, 78243551702964, 195121076565, 477068646, 1138588, 2704, 2704, 2704, 2704, 2704, 2704, 2704, 2704, 2704, 2704, 2704, 2704, 2704, 2704, 2704]),
  (373, [240105188089308611618275867140, 643713640990103516402884362, 1698452878601856243807082, 4434602816192836145710, 11400007239570272868, 28715383474988092, 71609435099720, 175084193397, 417862036, 992546, 992546, 992546, 992546, 992546, 992546, 992546, 992546, 992546, 992546, 992546, 992546, 992546, 992546, 992546, 992546]),
  (379, [240105188089308611618275867140, 633522923718492378940041865, 1654106850439927882349978, 4252202700359711779819, 10710838036170558639, 26710319292195906, 65306404137398, 155862539707, 370219809, 370219809, 370219809, 370219809, 370219809, 370219809, 370219809, 370219809, 370219809, 370219809, 370219809, 370219809, 370219809, 370219809, 370219809, 370219809, 370219809]),
  (383, [240105188089308611618275867140, 626906496316732667410641950, 1611584823436330764551778, 4059407615708641724311, 10123211011742248689, 24751127168073957, 59071902549102, 140313307717, 140313307717, 140313307717, 140313307717, 140313307717, 140313307717, 140313307717, 140313307717, 140313307717, 140313307717, 140313307717, 140313307717, 140313307717, 140313307717, 140313307717, 140313307717, 140313307717, 140313307717]),
  (389, [240105188089308611618275867140, 617236987376114682823331277, 1554753116816409780411413, 3877189817497281247908, 9479681705372325789, 22624538676306266, 53739996855834, 53739996855834, 53739996855834, 53739996855834, 53739996855834, 53739996855834, 53739996855834, 53739996855834, 53739996855834, 53739996855834, 53739996855834, 53739996855834, 53739996855834, 53739996855834, 53739996855834, 53739996855834, 53739996855834, 53739996855834, 53739996855834]),
  (397, [240105188089308611618275867140, 604798962441583404580039967, 1508226839006442405436508, 3687596183389834732118, 8800945545083137785, 20904858776919567, 20904858776919567, 20904858776919567, 20904858776919567, 20904858776919567, 20904858776919567, 20904858776919567, 20904858776919567, 20904858776919567, 20904858776919567, 20904858776919567, 20904858776919567, 20904858776919567, 20904858776919567, 20904858776919567, 20904858776919567, 20904858776919567, 20904858776919567, 20904858776919567, 20904858776919567]),
  (401, [240105188089308611618275867140, 598766055085557634958293933, 1463975684805764388651085, 3493975381398005700837, 8299228934437068173, 8299228934437068173, 8299228934437068173, 8299228934437068173, 8299228934437068173, 8299228934437068173, 8299228934437068173, 8299228934437068173, 8299228934437068173, 8299228934437068173, 8299228934437068173, 8299228934437068173, 8299228934437068173, 8299228934437068173, 8299228934437068173, 8299228934437068173, 8299228934437068173, 8299228934437068173, 8299228934437068173, 8299228934437068173, 8299228934437068173]),
  (409, [240105188089308611618275867140, 587054249607111519849085249, 1401084127940600286036002, 3327990802709264337377, 3327990802709264337377, 3327990802709264337377, 3327990802709264337377, 3327990802709264337377, 3327990802709264337377, 3327990802709264337377, 3327990802709264337377, 3327990802709264337377, 3327990802709264337377, 3327990802709264337377, 3327990802709264337377, 3327990802709264337377, 3327990802709264337377, 3327990802709264337377, 3327990802709264337377, 3327990802709264337377, 3327990802709264337377, 3327990802709264337377, 3327990802709264337377, 3327990802709264337377, 3327990802709264337377]),
  (419, [240105188089308611618275867140, 573043408327705516988725219, 1361148238308089113987470, 1361148238308089113987470, 1361148238308089113987470, 1361148238308089113987470, 1361148238308089113987470, 1361148238308089113987470, 1361148238308089113987470, 1361148238308089113987470, 1361148238308089113987470, 1361148238308089113987470, 1361148238308089113987470, 1361148238308089113987470, 1361148238308089113987470, 1361148238308089113987470, 1361148238308089113987470, 1361148238308089113987470, 1361148238308089113987470, 1361148238308089113987470, 1361148238308089113987470, 1361148238308089113987470, 1361148238308089113987470, 1361148238308089113987470, 1361148238308089113987470]),
  (421, [240105188089308611618275867140, 570321111851089338760750278, 570321111851089338760750278, 570321111851089338760750278, 570321111851089338760750278, 570321111851089338760750278, 570321111851089338760750278, 570321111851089338760750278, 570321111851089338760750278, 570321111851089338760750278, 570321111851089338760750278, 570321111851089338760750278, 570321111851089338760750278, 570321111851089338760750278, 570321111851089338760750278, 570321111851089338760750278, 570321111851089338760750278, 570321111851089338760750278, 570321111851089338760750278, 570321111851089338760750278, 570321111851089338760750278, 570321111851089338760750278, 570321111851089338760750278, 570321111851089338760750278, 570321111851089338760750278])]

private def rows12 : List (ℕ × List ℕ) := rowPart12_0 ++ rowPart12_32 ++ rowPart12_64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowsOk12 : rows12 = prepare cap12 primeList12 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check12_0 : fastCached wheel cap12 (rows12.drop 15) 6 614889782588491410 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check12_1 : fastCached wheel cap12 (rows12.drop 15) 7 13082761331670030 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check12_2 : fastCached wheel cap12 (rows12.drop 14) 8 304250263527210 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check12_3 : fastCached wheel cap12 (rows12.drop 13) 9 7420738134810 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check12_4 : fastCached wheel cap12 (rows12.drop 12) 10 200560490130 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check12_5 : fastCached wheel cap12 (rows12.drop 11) 11 6469693230 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check12_6 : fastCached wheel cap12 (rows12.drop 10) 12 223092870 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check12_7 : fastCached wheel cap12 (rows12.drop 9) 13 9699690 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check12_8 : fastCached wheel cap12 (rows12.drop 8) 14 510510 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check12_9 : fastCached wheel cap12 (rows12.drop 7) 15 30030 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check12_10 : fastCached wheel cap12 (rows12.drop 6) 16 2310 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check12_11 : fastCached wheel cap12 (rows12.drop 5) 17 210 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check12_12 : fastCached wheel cap12 (rows12.drop 4) 18 30 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check12_13 : fastCached wheel cap12 (rows12.drop 3) 19 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check12_14 : fastCached wheel cap12 (rows12.drop 2) 20 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check12_15 : fastCached wheel cap12 (rows12.drop 1) 21 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert12 : reject (490005293940084*(490005293940084+1)) primeList12 21 1 = true := by
  apply wheelSearch_sound
  change search wheel cap12 primeList12 21 1 = true
  rw [← cached_eq wheel cap12 primeList12 (primeList_positive (by decide +kernel)) 21 1 (by decide),
    ← rowsOk12, ← fastCached_eq]
  change fastCached wheel cap12 (rows12.drop 0) 21 1 = true
  exact
    (joinCached (rows := rows12) (bound := cap12) (i := 0) (k := 20) (a := 1) (p := 2) (b := 2) rfl rfl (by decide +kernel)
      (joinCached (rows := rows12) (bound := cap12) (i := 1) (k := 19) (a := 2) (p := 3) (b := 6) rfl rfl (by decide +kernel)
        (joinCached (rows := rows12) (bound := cap12) (i := 2) (k := 18) (a := 6) (p := 5) (b := 30) rfl rfl (by decide +kernel)
          (joinCached (rows := rows12) (bound := cap12) (i := 3) (k := 17) (a := 30) (p := 7) (b := 210) rfl rfl (by decide +kernel)
            (joinCached (rows := rows12) (bound := cap12) (i := 4) (k := 16) (a := 210) (p := 11) (b := 2310) rfl rfl (by decide +kernel)
              (joinCached (rows := rows12) (bound := cap12) (i := 5) (k := 15) (a := 2310) (p := 13) (b := 30030) rfl rfl (by decide +kernel)
                (joinCached (rows := rows12) (bound := cap12) (i := 6) (k := 14) (a := 30030) (p := 17) (b := 510510) rfl rfl (by decide +kernel)
                  (joinCached (rows := rows12) (bound := cap12) (i := 7) (k := 13) (a := 510510) (p := 19) (b := 9699690) rfl rfl (by decide +kernel)
                    (joinCached (rows := rows12) (bound := cap12) (i := 8) (k := 12) (a := 9699690) (p := 23) (b := 223092870) rfl rfl (by decide +kernel)
                      (joinCached (rows := rows12) (bound := cap12) (i := 9) (k := 11) (a := 223092870) (p := 29) (b := 6469693230) rfl rfl (by decide +kernel)
                        (joinCached (rows := rows12) (bound := cap12) (i := 10) (k := 10) (a := 6469693230) (p := 31) (b := 200560490130) rfl rfl (by decide +kernel)
                          (joinCached (rows := rows12) (bound := cap12) (i := 11) (k := 9) (a := 200560490130) (p := 37) (b := 7420738134810) rfl rfl (by decide +kernel)
                            (joinCached (rows := rows12) (bound := cap12) (i := 12) (k := 8) (a := 7420738134810) (p := 41) (b := 304250263527210) rfl rfl (by decide +kernel)
                              (joinCached (rows := rows12) (bound := cap12) (i := 13) (k := 7) (a := 304250263527210) (p := 43) (b := 13082761331670030) rfl rfl (by decide +kernel)
                                (joinCached (rows := rows12) (bound := cap12) (i := 14) (k := 6) (a := 13082761331670030) (p := 47) (b := 614889782588491410) rfl rfl (by decide +kernel)
                                  check12_0
                                  check12_1)
                                check12_2)
                              check12_3)
                            check12_4)
                          check12_5)
                        check12_6)
                      check12_7)
                    check12_8)
                  check12_9)
                check12_10)
              check12_11)
            check12_12)
          check12_13)
        check12_14)
      check12_15)

private abbrev cap13 : ℕ := 33868082963125268073187416034590

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowPart13_0 : List (ℕ × List ℕ) := [
  (2, [33868082963125268073187416034590, 16934041481562634036593708017295, 5644680493854211345531236005765, 1128936098770842269106247201153, 161276585538691752729463885879, 14661507776244704793587625989, 1127808290480361907199048153, 66341664145903641599944009, 3491666533994928505260211, 151811588434562108924357, 5234882359812486514633, 168867172897176984343, 4563977645869648225, 111316527948040200, 2588756463907911, 55079924763998, 1039243863471, 17614302770, 288759061, 4309836, 60701, 831, 10, 0, 0]),
  (3, [33868082963125268073187416034590, 11289360987708422691062472011530, 2257872197541684538212494402306, 322553171077383505458927771758, 29323015552489409587175251978, 2255616580960723814398096306, 132683328291807283199888018, 6983333067989857010520422, 303623176869124217848714, 10469764719624973029266, 337734345794353968686, 9127955291739296450, 222633055896080401, 5177512927815823, 110159849527996, 2078487726943, 35228605541, 577518123, 8619673, 121403, 1663, 21, 0, 0, 0]),
  (5, [33868082963125268073187416034590, 6773616592625053614637483206918, 967659513232150516376783315274, 87969046657468228761525755934, 6766849742882171443194288918, 398049984875421849599664054, 20949999203969571031561266, 910869530607372653546142, 31409294158874919087798, 1013203037383061906058, 27383865875217889352, 667899167688241203, 15532538783447469, 330479548583988, 6235463180829, 105685816624, 1732554370, 25859020, 364211, 4989, 63, 0, 0, 0, 0]),
  (7, [33868082963125268073187416034590, 4838297566160752581883916576370, 439845233287341143807628779670, 33834248714410857215971444590, 1990249924377109247998320270, 104749996019847855157806330, 4554347653036863267730710, 157046470794374595438990, 5066015186915309530290, 136919329376089446764, 3339495838441206018, 77662693917237349, 1652397742919943, 31177315904149, 528429083121, 8662771854, 129295102, 1821057, 24945, 315, 3, 0, 0, 0, 0]),
  (11, [33868082963125268073187416034590, 3078916633011388006653401457690, 236839741000876000511800112130, 13931749470639764735988241890, 733249972138934986104644310, 31880433571258042874114970, 1099325295560622168072930, 35462106308407166712030, 958435305632626127352, 23376470869088442130, 543638857420661444, 11566784200439605, 218241211329049, 3699003581848, 60639402981, 905065716, 12747404, 174621, 2210, 26, 0, 0, 0, 0, 0]),
  (13, [33868082963125268073187416034590, 2605237151009636005629801233430, 153249244177037412095870660790, 8065749693528284847151087410, 350684769283838471615264670, 12092578251166843848802230, 390083169392478833832330, 10542788361958887400873, 257141179559972863435, 5980027431627275893, 127234626204835657, 2400653324619540, 40689039400331, 667033432792, 9955722877, 140221448, 1920841, 24314, 292, 3, 0, 0, 0, 0, 0]),
  (17, [33868082963125268073187416034590, 1992240174301486357246318590270, 104854746015867703012964136330, 4558902000689900130998440710, 157203517265168970034428990, 5071081202102224839820290, 137056248705465536211359, 3342835334279647224667, 77740356611154586620, 1654050140662863545, 31208493220054029, 528957512204305, 8671434626300, 129424397407, 1822878836, 24970942, 316087, 3808, 42, 0, 0, 0, 0, 0, 0]),
  (19, [33868082963125268073187416034590, 1782530682269750951220390317610, 77501334011728302226973492070, 2672459793507872490585292830, 86208380435737822276944930, 2329956227992914115593106, 56828200682754002819344, 1321586062389627972542, 28118852391268680266, 530544384740918495, 8992277707473194, 147414388647101, 2200214755926, 30988940224, 424506030, 5373494, 64740, 727, 7, 0, 0, 0, 0, 0, 0]),
  (23, [33868082963125268073187416034590, 1472525346222837742312496349330, 50776736076649577321120563770, 1637959228279018623261953670, 44269168331865368196269018, 1079735812972326053567537, 25110135185402931478314, 534258195434104925070, 10080343310077451416, 170853276441990701, 2800873384294929, 41804080362610, 588789864262, 8065614578, 102096387, 1230076, 13821, 142, 1, 0, 0, 0, 0, 0, 0]),
  (29, [33868082963125268073187416034590, 1167864929762940278385772966710, 37673062250417428335024934410, 1018190871632903468514187416, 24833923698363499232053351, 577533109264267424001240, 12287938494984413276622, 231847896131781382577, 3929625358165786145, 64420087838783379, 961493848340050, 13542166878028, 185509135315, 2348216902, 28291769, 317885, 3277, 32, 0, 0, 0, 0, 0, 0, 0]),
  (31, [33868082963125268073187416034590, 1092518805262105421715723097890, 29527535277354200586911435078, 720183787252541477729547197, 16748460168663755296035981, 356350216354547985022042, 6723588987821660094755, 113959135386807798216, 1868182547324718003, 27883321601861462, 392722839462837, 5379764924148, 68098290179, 820461327, 9218666, 95037, 940, 9, 0, 0, 0, 0, 0, 0, 0]),
  (37, [33868082963125268073187416034590, 915353593597980218194254487421, 22325697404828785809615963107, 519202265228576414177115421, 11046856706990987535683306, 208431258622471462937420, 3532733196991041744702, 57913658967066258109, 864382969657705344, 12174408023347962, 166772712648602, 2111046995551, 25434301151, 285778664, 2946171, 29170, 283, 2, 0, 0, 0, 0, 0, 0, 0]),
  (41, [33868082963125268073187416034590, 826050803978665074955790634990, 19210483813457327324553270581, 408733698158666538820282352, 7711956569031444128684572, 130711128288668544553975, 2142805381781451550065, 31982169877335097762, 450453096863874616, 6170590367998282, 78108738835421, 941069142595, 10573810590, 109008356, 1079290, 10478, 97, 0, 0, 0, 0, 0, 0, 0, 0]),
  (43, [33868082963125268073187416034590, 787629836351750420306684093827, 16758081624505328091631576464, 316190219330289209276067480, 5359156259835410326713008, 87855020653039513552672, 1311268964970739008248, 18468576971418859271, 252994205087929579, 3202458292252273, 38583834846412, 433526234229, 4469342620, 44250917, 429620, 4015, 36, 0, 0, 0, 0, 0, 0, 0, 0]),
  (47, [33868082963125268073187416034590, 720597509853729107940157787970, 13596179431202435998870901659, 230443719172922644048659350, 3777765888080699082764907, 56384565493741777354700, 794148809771010948657, 10878750818780971899, 137705706566847745, 1659104898395755, 18641628071862, 192181732699, 1902789432, 18473683, 172651, 1583, 14, 0, 0, 0, 0, 0, 0, 0, 0]),
  (53, [33868082963125268073187416034590, 639020433266514491946932378011, 10830854801127364270286989457, 177554996739792856889950646, 2650074578205863535670905, 37324994059237514586914, 511301288482705679272, 6472168208641844041, 77977930224600530, 876156519377534, 9032541436881, 89431103335, 868263139, 8114608, 74445, 658, 5, 0, 0, 0, 0, 0, 0, 0, 0]),
  (59, [33868082963125268073187416034590, 574035304459750306325210441264, 9410414827209021415167384283, 140453952644910767390557974, 1978224685139588273106450, 27098968289583401001458, 343024915058017734195, 4132830301903828122, 46436295527009304, 478724696154735, 4739848476779, 46017946376, 430074265, 3945635, 34917, 274, 2, 0, 0, 0, 0, 0, 0, 0, 0]),
  (61, [33868082963125268073187416034590, 555214474805332263494875672698, 8286783206049735276042920488, 116715256423235708113280570, 1598839129085420659086035, 20238469988423046317544, 243836987812325859247, 2739741436093548980, 28244757073129370, 279651060129993, 2715058836213, 25374381646, 232792492, 2060110, 16221, 123, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (67, [33868082963125268073187416034590, 505493775569033851838618149770, 7119630641817378194910114785, 97529186874210660204248147, 1234546669293805825370229, 14874056256551877414099, 167124227601706487798, 1722930181460891626, 17058714667929620, 165618589009025, 1547837280458, 14200342022, 125666743, 989501, 7553, 55, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (71, [33868082963125268073187416034590, 477015253001764339058977690628, 6534455520572114233684625899, 82714626842684990299805391, 996561769188975786744643, 11197323249314334682524, 115436322157879738995, 1142933882751284544, 11096445463604704, 103705097790698, 951422915510, 8419671818, 66296628, 506081, 3694, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (73, [33868082963125268073187416034590, 463946341960620110591608438830, 5872738505830634311286182770, 70755885612417280858869671, 795009950701317762459209, 8195978873209461468651, 81148305675341202659, 787847627915934006, 7363061943139570, 67551027001280, 597796699126, 4707060623, 35931760, 262275, 1886, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (79, [33868082963125268073187416034590, 428709910925636304723891342210, 5165179649706461502697486050, 58035726401196196659522315, 598306457744290687211570, 5923826314299907794173, 57512876837863182467, 537503521849188621, 4931224971093473, 43639159036225, 343615425482, 2623018515, 19146120, 137741, 924, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (83, [33868082963125268073187416034590, 408049192326810458713101398007, 4584822385694499536102262898, 47266210161798964289714050, 467982278829692715739743, 4543517270191191414948, 42462778226085901074, 389566772716384413, 3447493563861808, 27145618613085, 207218462695, 1512543523, 10881608, 73030, 483, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (89, [33868082963125268073187416034590, 380540258012643461496487820613, 3923095443429314036046266191, 38842529142864495406398675, 377111933425868887440763, 3524410592765129789166, 32334042135459906322, 286141965800530144, 2253086344886064, 17199132403710, 125541112435, 903173470, 6061566, 40142, 255, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (97, [33868082963125268073187416034590, 349155494465208949208117691078, 3456985093714940091169482089, 33562962074902330982227981, 313672542756096551235775, 2877729750055931662713, 25466634956247182855, 200524684694859707, 1530722783930226, 11173159006789, 80382438897, 539479455, 3572711, 22756, 139, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (101, [33868082963125268073187416034590, 335327554090349188843439762718, 3255607321265526105276114201, 30426236647341365469870226, 279139785755425371283213, 2470263590755976737019, 19450894415401391630, 148480110041231997, 1083796423658627, 7797096573083, 52329507201, 346553027, 2207344, 13541, 81, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (103, [33868082963125268073187416034590, 328816339447818136632887534316, 3073049901381477912456892844, 28193118361297962499604521, 249496622666353650438978, 1964540335955540554637, 14996491114164431714, 109463438789521399, 787506753881448, 5285280227392, 35001855810, 222941756, 1367740, 8190, 47, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (107, [33868082963125268073187416034590, 316524139842292224983059962940, 2903891191213690137459265715, 25698152134634425995214740, 202347654603420677127675, 1544638584758936466623, 11274734195320704135, 81113195649789238, 544383863421404, 3605191148486, 22963000945, 140877306, 843576, 4876, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (109, [33868082963125268073187416034590, 310716357459864844708141431510, 2749702278405883581487977270, 21651199042566012452661238, 165276328569206201928711, 1206396558899315342545, 8679111934527448507, 58249073386090258, 385755452888014, 2457041101197, 15073871786, 90262705, 521749, 2914, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (113, [33868082963125268073187416034590, 299717548346241310382189522430, 2359980695639695357340074979, 18015119814043476010229579, 131497224920025372337442, 946023200863491887319, 6349148999083838169, 42047344364793630, 267817480030532, 1643052024727, 9838634878, 56870721, 317713, 1755, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (127, [33868082963125268073187416034590, 266677818607285575379428472713, 2035708538986912789155942539, 14859186415962867074130967, 106900621697574583267129, 717453836896473713202, 4751349913221680219, 30263375243450192, 185664878794172, 1111765741282, 6426391568, 35901628, 198351, 1038, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (131, [33868082963125268073187416034590, 258534984451337924222804702554, 1887116674827284118414632865, 13576378955591972074925416, 91116637285852161576680, 603421438979153387925, 3843448655918174445, 23579439606859965, 141194249142874, 816151729149, 4559506866, 25190645, 131888, 683, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowPart13_32 : List (ℕ × List ℕ) := [
  (137, [33868082963125268073187416034590, 247212284402374219512316905361, 1778505643182548341815229534, 11936279484446633166545164, 79048208506269093818179, 503491773925280852345, 3088906588498655535, 18496446637716500, 106915876518592, 597295399545, 3299974583, 17277353, 89519, 454, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (139, [33868082963125268073187416034590, 243655273116009122828686446292, 1635270289369188743816687559, 10829604565358865853090646, 68978373027763476771278, 423180202624315808412, 2534013189367160529, 14647475083047170, 81829469737693, 452096517887, 2366997475, 12264235, 62255, 312, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (149, [33868082963125268073187416034590, 227302570222317235390519570701, 1505315034584882353579599805, 9587993850859123271207642, 58822048164779897369372, 352227833322035313589, 2035999036543556725, 11374296293539423, 62841415986405, 329012649143, 1704728752, 8653445, 43484, 206, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (151, [33868082963125268073187416034590, 224291940153147470683360371090, 1428611083778009367409938669, 8764485176552204708036433, 52481947164983261724769, 303363856444989952166, 1694770147737374034, 9363370981974442, 49022884722379, 254004584053, 1289363370, 6479212, 30707, 137, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (157, [33868082963125268073187416034590, 215720273650479414478900739073, 1323437261659382910913501466, 7924774021912472520440128, 45807942323193482777110, 255910292308343479201, 1413869018278140769, 7402455593079271, 38354692192120, 194693868995, 978361150, 4636782, 20792, 91, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (163, [33868082963125268073187416034590, 207779650080523117013419730273, 1244189521440258185709100181, 7191846944741376796006359, 40177915892409926234672, 221977435869668100744, 1162185528113445553, 6021686674162930, 30566937432299, 153602700664, 727974884, 3264461, 14380, 62, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (167, [33868082963125268073187416034590, 202802891994762084270583329548, 1172271051992844417749036586, 6549000290462817976251601, 36182322046755900421279, 189436241082491625242, 981534927888557643, 4982410801464759, 25037240208365, 118659906200, 532107202, 2344084, 10236, 43, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (173, [33868082963125268073187416034590, 195769265682805017764089110026, 1093683048507290602034017374, 6042447781808235370353687, 31635852260776101415464, 163916332957389126504, 832062603844614855, 4181219114797059, 19816204335531, 88861902849, 391462127, 1709441, 7336, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (179, [33868082963125268073187416034590, 189207167391761274151885005779, 1045343466252824719071187877, 5473002441114265544875329, 28357525601628318885364, 143946830465118369976, 723350906859891306, 3428203350046878, 15373109193035, 67722947986, 295733397, 1269242, 5310, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (181, [33868082963125268073187416034590, 187116480459255624713742630025, 979667436959453532532683926, 5075997082691469080480227, 25766482653256188225787, 129479812327920543848, 613648399658391203, 2751786545553323, 12122407689662, 52936278120, 227194326, 950603, 3944, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (191, [33868082963125268073187416034590, 177319806089661089388415790757, 918755471967155903566921195, 4663733360239370068867620, 23435846031353618436520, 111070360338168807756, 498073364745151604, 2194155791828861, 9581466339864, 41122173132, 172059301, 713939, 2844, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (193, [33868082963125268073187416034590, 175482295145726777581281948365, 890773071805719683153715473, 4476246591988541121375454, 21214438824590242281400, 95132012666323956418, 419083756239312583, 1830060070914028, 7854335068300, 32863326645, 136362351, 543276, 2113, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (197, [33868082963125268073187416034590, 171919202858503898848667086470, 863915592253788436425462746, 4094386693145916760310249, 18360478444600523588835, 80883164954187328585, 353201593686407548, 1515886668182006, 6342622042602, 26317933786, 104852325, 407985, 1551, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (199, [33868082963125268073187416034590, 170191371673996321975816160977, 806594178549745601781119246, 3617014253586303147000534, 15933983495974903731279, 69580713956222287036, 298629673631855309, 1249496542392700, 5184632955986, 20655908191, 80373183, 305601, 1136, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (211, [33868082963125268073187416034590, 160512241531399374754442730021, 719785836463674326253106412, 3170862715699005842524697, 13846562077288235120195, 59427305052739206524, 248649811936147307, 1031741958241275, 4110525730044, 15994263541, 60814690, 226076, 834, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (223, [33868082963125268073187416034590, 151874811493835282839405453069, 669052033012490232772711247, 2921624598307817610361184, 12539161366127972576657, 52465110318527081910, 217697553188909053, 867320929039478, 3374789607157, 12831899646, 47702229, 176022, 635, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (227, [33868082963125268073187416034590, 149198603361785321908314608081, 651522285422643327110544140, 2796232984646537884594610, 11699719601031539266086, 48546554361126718946, 193412567175803661, 752578082396123, 2861513621278, 10637597105, 39253125, 141708, 504, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (229, [33868082963125268073187416034590, 147895558790940035254093519801, 634744887514764099802976479, 2655836349434159413401575, 11020067839975765200836, 43904652748907431079, 170835224703919965, 649563592030113, 2414734542862, 8910459567, 32167724, 114475, 404, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (233, [33868082963125268073187416034590, 145356579240880978854881613882, 608186524020422505668960727, 2523595535354450230991538, 10054165479499801717097, 39121266457197672050, 148750062574896091, 552974210315598, 2040495241016, 7366408812, 26214977, 92632, 316, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (239, [33868082963125268073187416034590, 141707460096758443820867849517, 587997759737586903821028421, 2342620556723453800083778, 9115255084527057587874, 34658764579950789307, 128842991003534532, 475435391156953, 1716373253274, 6108089869, 21583356, 73663, 239, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (241, [33868082963125268073187416034590, 140531464577283270013225792674, 559886313056905458220023078, 2178545965201966763502035, 8283444734608238644494, 30793474849844753325, 113629058486512004, 410213207532534, 1459833478763, 5158422186, 17605536, 57347, 184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (251, [33868082963125268073187416034590, 134932601446714215431025561890, 525029577613673990003990513, 1996310181040585513323157, 7421227438812585551387, 27384603095249393178, 98861383015340769, 351819868381995, 1243179746932, 4242934289, 13820632, 44439, 141, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (257, [33868082963125268073187416034590, 131782423981032171491001618811, 501073855441186963844112619, 1862728087141958973398188, 6873535376907597687816, 24814207136850533169, 88306786963880900, 312038116480144, 1064976506758, 3468978849, 11154272, 35636, 112, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (263, [33868082963125268073187416034590, 128775980848385049707936943097, 478721118395483456163334360, 1766498591865252605768761, 6377251234170587024435, 22694844249717391546, 80193795935397143, 273698962236850, 891527564289, 2866648116, 9158620, 28891, 87, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (269, [33868082963125268073187416034590, 125903654138012148970956936931, 464589129660561435317184269, 1677217074586864387426658, 5968744037675673976607, 21090968331009448680, 71982827068291633, 234471749408116, 753928454688, 2408717107, 7598476, 22956, 68, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (271, [33868082963125268073187416034590, 124974475878691026100322568393, 451171393063866520217771005, 1605592146134756299707370, 5673470481041541695079, 19363380481370449471, 63072900590783223, 202806754311200, 647944901952, 2043990226, 6175197, 18324, 52, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (277, [33868082963125268073187416034590, 122267447520307826979015942363, 435115471602518957220697303, 1537510500362257799366421, 5247476110451391806711, 17092756060102253442, 54960630418335220, 175593068429186, 553921351511, 1673478403, 4965811, 14310, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (281, [33868082963125268073187416034590, 120526985633897751150133153148, 425890408600345410424498774, 1453550882595035530459040, 4734693428648324203449, 15224094625878855959, 48639279954884523, 153436214368720, 463553517730, 1375529726, 3964062, 11358, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (283, [33868082963125268073187416034590, 119675204816697060329284155599, 408447798009204984058990292, 1330448853450179101169349, 4277970589871958524660, 13667637667322551196, 43115576237610571, 130258538482207, 386523853062, 1113901593, 3191695, 9041, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (293, [33868082963125268073187416034590, 115590726836605010488694252677, 376517025526400685630925904, 1210665676933764262478861, 3867941459852281988750, 12201708075243791762, 36863166390464627, 109386250416808, 315234151057, 903249716, 2558781, 7127, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (307, [33868082963125268073187416034590, 110319488479235400889861290014, 354725043341592928906306398, 1133306847736718622703854, 3575100466046430986447, 10800907752406135910, 32050171372125032, 92363606259726, 264652166933, 749722852, 2088364, 5690, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (311, [33868082963125268073187416034590, 108900588305869029174236064419, 347925202255172617170083272, 1097555843076254312839379, 3315878679988683724590, 9839402611242384939, 28355627121735979, 81248215248527, 230164915718, 641127898, 1746942, 4683, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowPart13_64 : List (ℕ × List ℕ) := [
  (313, [33868082963125268073187416034590, 108204737901358683939895897874, 341339867196715091293046996, 1031238269476480638347574, 3060054212096381716164, 8818600034859889671, 25268194942291947, 71581288788362, 199390776569, 543299118, 1456566, 3843, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (317, [33868082963125268073187416034590, 106839378432571823574723709888, 322777578346138439802790664, 957796968386167477159616, 2760221810911145467318, 7908945016937379562, 22404943390757449, 62409313066176, 170052624158, 455905158, 1202915, 3140, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (331, [33868082963125268073187416034590, 102320492335725885417484640587, 303621638978415090259598340, 874990314058833113140052, 2507135570369149321318, 7102367054870111391, 19783752241978026, 53906681858250, 144521935276, 381324367, 995624, 2559, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (337, [33868082963125268073187416034590, 100498762501855394875927050547, 289621793953473760449357494, 829861873792188425356325, 2350883495162006870697, 6548421992094726659, 17843111695080999, 47836760576624, 126218365637, 329551868, 847177, 2133, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (347, [33868082963125268073187416034590, 97602544562320657271433475604, 279663451467967499345081591, 792247737869596315425160, 2206818211335922884192, 6013128641242296687, 16120988314322511, 42535589219848, 111058979686, 285498662, 719140, 1793, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (349, [33868082963125268073187416034590, 97043217659384722272743312420, 274909965040749921452530630, 765765919333565240814848, 2086555638511076950449, 5593982945069911395, 14759849459287365, 38537465951141, 99068035864, 249541652, 622298, 1521, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (353, [33868082963125268073187416034590, 95943577799221722586933189899, 267252305847414269044382144, 728207917840365855706763, 1952300047829399076961, 5151187461291290440, 13449575616948539, 34574744516577, 87090036565, 217182136, 531007, 1267, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (359, [33868082963125268073187416034590, 94340063964137236972666897032, 257057394997649147064487457, 689161916883777874167526, 1818369173835825525507, 4747700192782834270, 12204884814351759, 30742782907687, 76665294034, 187445706, 447364, 1062, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (367, [33868082963125268073187416034590, 92283604804156043796150997369, 247409128161276256826142084, 652794533407061363657366, 1704424369209037503021, 4381553648352281498, 11036659063859651, 27522840558253, 67293008699, 160603839, 381481, 885, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (373, [33868082963125268073187416034590, 90799150035188386255194144864, 239575593760391520462253680, 625523743499716763609017, 1608030188945287310048, 4050453876436491964, 10100882484879032, 24696534192858, 58941609052, 140003821, 324834, 750, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (379, [33868082963125268073187416034590, 89361696472626037132420622782, 233320356325394352826163505, 599795260476592166648235, 1510819295910811502892, 3767629166859879059, 9211807253936134, 21985220176458, 52221425597, 121163400, 279823, 637, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (383, [33868082963125268073187416034590, 88428415047324459721115968758, 227322403720628431159681153, 572600513150197559596174, 1427931454239894163581, 3491274949241795020, 8332398446877792, 19791920301372, 45920928773, 106052953, 241578, 545, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (389, [33868082963125268073187416034590, 87064480625000689134157881836, 219305996536525665325334714, 546897746973879464651707, 1337158305559607493035, 3191308605154194494, 7580305475425640, 17587715720245, 40618281109, 92524558, 208859, 465, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (397, [33868082963125268073187416034590, 85310032652708483811555204117, 212743223572839111749514224, 520154580862687314790988, 1241419047404981658212, 2948738829940574010, 6841621415175345, 15800511351444, 35992053192, 81246169, 180949, 395, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (401, [33868082963125268073187416034590, 84459059758417127364557147218, 206501368602486863972022364, 492843361819777718310315, 1170649315486407881972, 2716123701824612255, 6272803006523353, 14288845117365, 32254729384, 71836813, 157192, 340, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (409, [33868082963125268073187416034590, 82807048809597232452780968299, 197630188089730865042436678, 469430375510049560670870, 1089165604431669514317, 2515394005615864929, 5729826892063473, 12934146483213, 28806562323, 63034053, 136733, 295, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (419, [33868082963125268073187416034590, 80830746928699923802356601514, 191997023583610270314386226, 445468732212552831355884, 1028796148296888756018, 2343499198853960719, 5290065911634222, 11781883990276, 25780927768, 55923921, 120786, 258, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (421, [33868082963125268073187416034590, 80446752881532703261727829060, 186651398797059636338115612, 431065586136396388771629, 981926164319809541621, 2216537616974739371, 4936609391925922, 10802208735067, 23432123069, 50609337, 108371, 226, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (431, [33868082963125268073187416034590, 78580238893562106898346672934, 181478611763422879672856057, 413390915178639817022451, 933162336746365275445, 2078312554000813531, 4547729877463486, 9864923812285, 21306530912, 45624263, 95248, 195, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (433, [33868082963125268073187416034590, 78217281670035261139000960818, 178171484441993761136676448, 402192967137683433717102, 895752710774350631886, 1960071577186762870, 4251782163094930, 9183114823099, 19664057437, 41052311, 84296, 171, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (439, [33868082963125268073187416034590, 77148252763383298572180902128, 174149554770616926799505422, 387860923765293823606916, 848710992921868322991, 1841021676620104822, 3976288718401954, 8514536870239, 17775651086, 36500310, 74338, 148, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (443, [33868082963125268073187416034590, 76451654544300830864982880439, 170270945532963988563436259, 372584125892700193793077, 808208516036226016904, 1745590747378457919, 3737881686035241, 7803510826795, 16023636194, 32634696, 65400, 130, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (449, [33868082963125268073187416034590, 75430028871103046933602262883, 165054767770466185850333179, 358036372604048125488792, 773296701088656858507, 1655881586913612116, 3456955296270588, 7098470834231, 14457170741, 28972286, 57598, 113, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (457, [33868082963125268073187416034590, 74109590728939317446799597449, 160758331299217608344467673, 347210218788806929469692, 743490832524211840406, 1552172928025494447, 3187213404569803, 6491269663074, 13008556439, 25861941, 50809, 97, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (461, [33868082963125268073187416034590, 73466557403742447013421726756, 158675069986484766767649517, 339775310463564811065630, 709343028107650962558, 1456556525888400333, 2966510236025255, 5944910292635, 11818907142, 23219856, 44567, 85, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (463, [33868082963125268073187416034590, 73149207263769477479886427720, 156636418123703377901255733, 327007135957627093739573, 671472558434552553880, 1367561218807642675, 2740603644905095, 5448516192654, 10704354013, 20545785, 39284, 72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (467, [33868082963125268073187416034590, 72522661591274663968281404784, 151404303948381344401422556, 310891794555197832446452, 633180844307938558954, 1268899487591059236, 2522662997198924, 4956115908052, 9512698479, 18188716, 33620, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (479, [33868082963125268073187416034590, 70705809943894087835464334101, 145186468057277387752493499, 295695454291807307031554, 592576060705024663389, 1178083619691897939, 2314506129060703, 4442430190135, 8494130382, 15700795, 28703, 51, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (487, [33868082963125268073187416034590, 69544318199435868733444386107, 141638122605775700068114839, 283843933077706813763757, 564302053832419112850, 1108648435820076842, 2127924061075003, 4068688453298, 7520681059, 13748959, 24683, 43, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (491, [33868082963125268073187416034590, 68977765709012765933171926750, 138231995408843218302949753, 274815100216388107958150, 539911788244377422314, 1036299017743526722, 1981451276756265, 3662571676074, 6695743466, 12021083, 21351, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (499, [33868082963125268073187416034590, 67871909745742020186748328726, 134934214206246561007451945, 265096688027989314356487, 508822817712071620645, 972892576887326234, 1798322692952543, 3287610041960, 5902351960, 10483751, 18424, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (503, [33868082963125268073187416034590, 67332172888917033942718520943, 132283247325966667863887074, 253902586038323738702278, 485473395866775791017, 897363023783319391, 1640517410938426, 2945273628255, 5231391879, 9194010, 16101, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowPart13_96 : List (ℕ × List ℕ) := [
  (509, [33868082963125268073187416034590, 66538473404961233935535198496, 127713000777276840567246062, 244193118120988222881923, 451373600963009654125, 825180257702028618, 1481472635012618, 2631390115475, 4624587197, 8099101, 14036, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (521, [33868082963125268073187416034590, 65005917395633911848728245747, 124294297123583005446899131, 229749162890171913949905, 420016751170332566636, 754069571221422920, 1339377568776950, 2353914883615, 4122442878, 7144615, 12171, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (523, [33868082963125268073187416034590, 64757328801386745837834447484, 119699313865779567167901011, 218828727359743267217369, 392870246606361341503, 697815713332791015, 1226389654363428, 2147792739690, 3722344436, 6341302, 10693, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (541, [33868082963125268073187416034590, 62602741151802713628812229269, 114447424409145728754684148, 205471138975126981606255, 364957618073049700899, 641401789232073288, 1123295602858271, 1946786140135, 3316501090, 5592750, 9336, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (547, [33868082963125268073187416034590, 61916056605347839256284124377, 111159886185543697048984065, 197442071377519888186472, 346998367974551648833, 607702921146325129, 1053211301813388, 1794227089971, 3025678060, 5051215, 8404, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (557, [33868082963125268073187416034590, 60804457743492402285794283724, 108000813043503378838000503, 189808107282079751912127, 332413497867039845730, 576106582091923476, 981442218214520, 1655045899181, 2763014856, 4597362, 7573, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (563, [33868082963125268073187416034590, 60156452865231382012766280700, 105723115756118421815054974, 185154318311941194071900, 320891366225201376207, 546663315545487864, 921860565843993, 1538999275198, 2560730907, 4218667, 6882, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (569, [33868082963125268073187416034590, 59522114170694671481875950851, 104241881209622892262479773, 180661839184788374804990, 307771446652109667470, 519007498570168073, 866456591936841, 1441691500726, 2375109556, 3874566, 6279, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (571, [33868082963125268073187416034590, 59313630408275425697350991304, 102796586496144585264039846, 175121953145050400790527, 295315266686425633710, 493013800812062827, 820322463913582, 1351437337584, 2204628609, 3573141, 5772, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (577, [33868082963125268073187416034590, 58696850889298558185766752226, 99994635245823778851391400, 168625017277949036848889, 281510880263687874539, 468404126894655365, 771670719760552, 1258842935987, 2040264077, 3296064, 5223, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (587, [33868082963125268073187416034590, 57696904536840320397252838219, 97296634969376594261809170, 162431777912147903609030, 270269181218216145772, 445254005301838790, 726352374064989, 1177232372876, 1901829358, 3013992, 4702, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (593, [33868082963125268073187416034590, 57113124727024060831681983194, 95347453634430819418500806, 158648009375092877568220, 261364101112179369964, 426368843576149053, 691035402878685, 1116373833406, 1769213682, 2760083, 4292, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (599, [33868082963125268073187416034590, 56541040005217475915170978354, 94078269559430076397955038, 154988911959522366388723, 252836724240656388888, 409783993907060597, 662009683210114, 1049143713486, 1636729662, 2545458, 3934, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (601, [33868082963125268073187416034590, 56352883466098615762375068277, 92838358263753897466845252, 151449197820153176944282, 245460612350329298126, 396543800242858316, 628437084378539, 980401067673, 1524729498, 2356614, 3608, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (607, [33868082963125268073187416034590, 55795853316516092377573996762, 91020967889912059343513860, 147521828022547908174252, 238322823945957848423, 377690687711502136, 589221041671610, 916362428727, 1416325237, 2168951, 3291, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (613, [33868082963125268073187416034590, 55249727509176620021512913596, 89545749609686580261771334, 144661954135196413993168, 229258247440881797136, 357657172294667390, 556231994237429, 859709419223, 1316553475, 1997804, 3022, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (617, [33868082963125268073187416034590, 54891544510737873700465828257, 88677777884875401777812323, 140535305681260541644710, 219243846616631110210, 340970212467544494, 527001873983840, 807047280220, 1224654446, 1852729, 2752, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (619, [33868082963125268073187416034590, 54714188954968122896910203610, 86710283605337754194786376, 135273453362461394999666, 210378621092474953343, 325160156248029294, 497948171895910, 755611793468, 1143134332, 1698565, 2508, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (631, [33868082963125268073187416034590, 53673665551704069846572767091, 83734267631363603504793708, 130224366456241996119430, 201274136717530133105, 308229918403568350, 467723700157159, 707600151523, 1051411815, 1553045, 2273, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (641, [33868082963125268073187416034590, 52836322875390433811524830007, 82171575233888699551360544, 127003980268761513989738, 194493078512651629387, 295133654799167874, 446495695611449, 663440855291, 979971721, 1434804, 2076, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (643, [33868082963125268073187416034590, 52671979724922656412422108918, 81409551352276130467422115, 124670063326609694437093, 189180672726266607643, 286203740886938892, 425265588242108, 628161873326, 919709917, 1330983, 1898, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (647, [33868082963125268073187416034590, 52346341519513551890552420455, 80162850719010033523051179, 121643172562989428714796, 184029005390301707586, 273445773239675642, 403908084549003, 591373476645, 855822686, 1220859, 1721, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (653, [33868082963125268073187416034590, 51865364415199491689414113376, 78703132648254160378473616, 119066766487525204808583, 176919415286070140874, 261328530703205525, 382618639389759, 553717278422, 789896260, 1114099, 1549, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (659, [33868082963125268073187416034590, 51393145619309966727143271676, 77750598516353958740004949, 115528378181803801991092, 170647530549193208258, 249849971521512750, 361577382809714, 515802257931, 727506710, 1011831, 1391, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (661, [33868082963125268073187416034590, 51237644422277258809663261776, 76133201221808705512129660, 112456722631918324242436, 164651131232676902258, 238279495271601884, 339913687976607, 479426922392, 666796832, 917189, 1251, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (673, [33868082963125268073187416034590, 50324046007615554343517705846, 74333893659698012324250673, 108834397744799432392753, 157502746374528845720, 224682947752537583, 316901195701745, 440752706122, 606262319, 827097, 1119, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (677, [33868082963125268073187416034590, 50026710432976762294220703153, 73245549682250018000323137, 105999348310057913169787, 151211623837457793394, 213274504707274743, 296626571220131, 408014540880, 556636481, 753229, 1013, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (683, [33868082963125268073187416034590, 49587237134883262186218764325, 71761558805909207215946113, 102370269337958926128311, 144386839686825001591, 200816188716029209, 276225844176106, 376842897921, 509936262, 686320, 913, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (691, [33868082963125268073187416034590, 49013144664435988528491195419, 69918893957825946545636512, 98616211506101476086934, 137157456893047950051, 188662251572280536, 257383699280055, 348286467226, 468757021, 624177, 824, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (701, [33868082963125268073187416034590, 48313955724857729063034830291, 68143802150716119976071692, 94775802713096133485496, 130365615836445850736, 177852136202518213, 240665948853204, 323911102090, 431306394, 569757, 748, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (709, [33868082963125268073187416034590, 47768805307652000103226256748, 66437837701880389573332763, 91386296701348541366344, 124674347477965267894, 168706830146096438, 227061682565405, 302345782377, 399399976, 524835, 682, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (719, [33868082963125268073187416034590, 47104426930633196207492929116, 64792884361256115828738554, 88394112361877374936887, 119613142573582374745, 160986732938872644, 214363159705556, 283174583494, 372108519, 483886, 625, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowPart13_128 : List (ℕ × List ℕ) := [
  (727, [33868082963125268073187416034590, 46586083855743147280863020680, 63555366788189832579622129, 86001849510405727441978, 115749460983049431281, 154127111828294848, 203602525532754, 267546025667, 347914207, 450083, 571, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (733, [33868082963125268073187416034590, 46204751655014008285385287905, 62523344594064963850318386, 84149858134676936541478, 112050410299170354915, 148019036062312225, 194505960660068, 252933628946, 327210386, 415769, 521, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (739, [33868082963125268073187416034590, 45829611587449618502283377584, 61681846012718194484903603, 82132950749291870153000, 108497953433674861496, 142572869163830304, 185400350017984, 239845213477, 304758848, 382382, 472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (743, [33868082963125268073187416034590, 45582884203398745724343763169, 60696250603726692043067594, 80179987587485722646060, 105361350312070594804, 137010858663290760, 177245612759755, 225216788767, 282580663, 349296, 430, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (751, [33868082963125268073187416034590, 45097314198568932187999222416, 59573730777501891926022750, 78283483281868451939583, 101799067986825035031, 131693490280498104, 167336074054000, 209957432941, 259527111, 320008, 389, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (757, [33868082963125268073187416034590, 44739871813903920836443085910, 58790895944683207406626919, 76451100058105601309007, 98901811200654076725, 125669391614554100, 157678032138712, 194904860492, 240326585, 292724, 355, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (761, [33868082963125268073187416034590, 44504708230125188006816578232, 57873482743985940190918827, 74868671078895136081395, 95131729452217453724, 119362270329005588, 147542979393084, 181927224898, 221592234, 269249, 325, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (769, [33868082963125268073187416034590, 44041720368173300485289227613, 56975058691039198557942079, 72395246113137482284551, 90834687720373252552, 112280207318137518, 138446618148135, 168631690801, 204898773, 247761, 298, 298, 298, 298, 298, 298, 298, 298, 298, 298, 298, 298, 298, 298, 298]),
  (773, [33868082963125268073187416034590, 43813820133409143691057459294, 55671944261002723876820151, 69851874856967031213074, 86343479427647751808, 106465449355915846, 129677770226450, 157567157018, 190528605, 229829, 229829, 229829, 229829, 229829, 229829, 229829, 229829, 229829, 229829, 229829, 229829, 229829, 229829, 229829, 229829]),
  (787, [33868082963125268073187416034590, 43034412913755105556781977172, 53995499264435515127706370, 66743509597571712147968, 82297792352122949627, 100240916385046223, 121799412375511, 147278612304, 177658157, 177658157, 177658157, 177658157, 177658157, 177658157, 177658157, 177658157, 177658157, 177658157, 177658157, 177658157, 177658157, 177658157, 177658157, 177658157, 177658157]),
  (797, [33868082963125268073187416034590, 42494457921110750405504913468, 52527142053288937460451067, 64768362581120761356906, 78889601195031378023, 95856137539527798, 115908267883346, 139816969702, 139816969702, 139816969702, 139816969702, 139816969702, 139816969702, 139816969702, 139816969702, 139816969702, 139816969702, 139816969702, 139816969702, 139816969702, 139816969702, 139816969702, 139816969702, 139816969702, 139816969702]),
  (809, [33868082963125268073187416034590, 41864132216471283155979500660, 51620384977153246801454378, 62875012152440008284353, 76397341619003655266, 92378889503027394, 111434124852867, 111434124852867, 111434124852867, 111434124852867, 111434124852867, 111434124852867, 111434124852867, 111434124852867, 111434124852867, 111434124852867, 111434124852867, 111434124852867, 111434124852867, 111434124852867, 111434124852867, 111434124852867, 111434124852867, 111434124852867, 111434124852867]),
  (811, [33868082963125268073187416034590, 41760891446516976662376591904, 50865884831323966702042133, 61805449369773957110622, 74734521607949162165, 90150207005970038, 90150207005970038, 90150207005970038, 90150207005970038, 90150207005970038, 90150207005970038, 90150207005970038, 90150207005970038, 90150207005970038, 90150207005970038, 90150207005970038, 90150207005970038, 90150207005970038, 90150207005970038, 90150207005970038, 90150207005970038, 90150207005970038, 90150207005970038, 90150207005970038, 90150207005970038]),
  (821, [33868082963125268073187416034590, 41252232598203736995356170565, 50124219438886679216714666, 60609697024046770515979, 73111817881841701466, 73111817881841701466, 73111817881841701466, 73111817881841701466, 73111817881841701466, 73111817881841701466, 73111817881841701466, 73111817881841701466, 73111817881841701466, 73111817881841701466, 73111817881841701466, 73111817881841701466, 73111817881841701466, 73111817881841701466, 73111817881841701466, 73111817881841701466, 73111817881841701466, 73111817881841701466, 73111817881841701466, 73111817881841701466, 73111817881841701466]),
  (823, [33868082963125268073187416034590, 41151984159325963636922741232, 49760561256742398593618792, 60024802480992036904244, 60024802480992036904244, 60024802480992036904244, 60024802480992036904244, 60024802480992036904244, 60024802480992036904244, 60024802480992036904244, 60024802480992036904244, 60024802480992036904244, 60024802480992036904244, 60024802480992036904244, 60024802480992036904244, 60024802480992036904244, 60024802480992036904244, 60024802480992036904244, 60024802480992036904244, 60024802480992036904244, 60024802480992036904244, 60024802480992036904244, 60024802480992036904244, 60024802480992036904244, 60024802480992036904244]),
  (827, [33868082963125268073187416034590, 40952941914298994042548266063, 49400412441856446372193324, 49400412441856446372193324, 49400412441856446372193324, 49400412441856446372193324, 49400412441856446372193324, 49400412441856446372193324, 49400412441856446372193324, 49400412441856446372193324, 49400412441856446372193324, 49400412441856446372193324, 49400412441856446372193324, 49400412441856446372193324, 49400412441856446372193324, 49400412441856446372193324, 49400412441856446372193324, 49400412441856446372193324, 49400412441856446372193324, 49400412441856446372193324, 49400412441856446372193324, 49400412441856446372193324, 49400412441856446372193324, 49400412441856446372193324, 49400412441856446372193324]),
  (829, [33868082963125268073187416034590, 40854141089415281149803879414, 40854141089415281149803879414, 40854141089415281149803879414, 40854141089415281149803879414, 40854141089415281149803879414, 40854141089415281149803879414, 40854141089415281149803879414, 40854141089415281149803879414, 40854141089415281149803879414, 40854141089415281149803879414, 40854141089415281149803879414, 40854141089415281149803879414, 40854141089415281149803879414, 40854141089415281149803879414, 40854141089415281149803879414, 40854141089415281149803879414, 40854141089415281149803879414, 40854141089415281149803879414, 40854141089415281149803879414, 40854141089415281149803879414, 40854141089415281149803879414, 40854141089415281149803879414, 40854141089415281149803879414, 40854141089415281149803879414])]

private def rows13 : List (ℕ × List ℕ) := rowPart13_0 ++ rowPart13_32 ++ rowPart13_64 ++ rowPart13_96 ++ rowPart13_128

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowsOk13 : rows13 = prepare cap13 primeList13 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_0 : fastCached wheel cap13 (rows13.drop 19) 3 7858321551080267055879090 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_1 : fastCached wheel cap13 (rows13.drop 20) 3 8327475076517894939812170 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_2 : fastCached wheel cap13 (rows13.drop 20) 4 117288381359406970983270 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_3 : fastCached wheel cap13 (rows13.drop 19) 4 128824943460332246817690 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_4 : fastCached wheel cap13 (rows13.drop 19) 5 1922760350154212639070 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_5 : fastCached wheel cap13 (rows13.drop 19) 4 133191890696275712811510 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_6 : fastCached wheel cap13 (rows13.drop 19) 5 1987938667108592728530 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_7 : fastCached wheel cap13 (rows13.drop 18) 6 32589158477190044730 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_8 : fastCached wheel cap13 (rows13.drop 19) 4 148270217944910699167530 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_9 : fastCached wheel cap13 (rows13.drop 19) 5 2212988327535980584590 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_10 : fastCached wheel cap13 (rows13.drop 18) 6 36278497172720993190 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_11 : fastCached wheel cap13 (rows13.drop 17) 7 614889782588491410 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_12 : fastCached wheel cap13 (rows13.drop 18) 5 2495497475732063212410 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_13 : fastCached wheel cap13 (rows13.drop 18) 6 40909794684132183810 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_14 : fastCached wheel cap13 (rows13.drop 17) 7 693386350578511590 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_15 : fastCached wheel cap13 (rows13.drop 16) 8 13082761331670030 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_16 : fastCached wheel cap13 (rows13.drop 17) 6 44715356980330526490 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_17 : fastCached wheel cap13 (rows13.drop 17) 7 757887406446280110 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_18 : fastCached wheel cap13 (rows13.drop 16) 8 14299762385778870 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_19 : fastCached wheel cap13 (rows13.drop 15) 9 304250263527210 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_20 : fastCached wheel cap13 (rows13.drop 17) 6 46896593906200308270 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_21 : fastCached wheel cap13 (rows13.drop 17) 7 794857523833903530 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_22 : fastCached wheel cap13 (rows13.drop 16) 8 14997311770451010 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_23 : fastCached wheel cap13 (rows13.drop 15) 9 319091739796830 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_24 : fastCached wheel cap13 (rows13.drop 14) 10 7420738134810 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_25 : fastCached wheel cap13 (rows13.drop 12) 11 200560490130 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_26 : fastCached wheel cap13 (rows13.drop 11) 12 6469693230 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_27 : fastCached wheel cap13 (rows13.drop 10) 13 223092870 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_28 : fastCached wheel cap13 (rows13.drop 9) 14 9699690 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_29 : fastCached wheel cap13 (rows13.drop 8) 15 510510 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_30 : fastCached wheel cap13 (rows13.drop 7) 16 30030 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_31 : fastCached wheel cap13 (rows13.drop 6) 17 2310 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_32 : fastCached wheel cap13 (rows13.drop 5) 18 210 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_33 : fastCached wheel cap13 (rows13.drop 4) 19 30 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_34 : fastCached wheel cap13 (rows13.drop 3) 20 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_35 : fastCached wheel cap13 (rows13.drop 2) 21 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check13_36 : fastCached wheel cap13 (rows13.drop 1) 22 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert13 : reject (5819629108725509*(5819629108725509+1)) primeList13 22 1 = true := by
  apply wheelSearch_sound
  change search wheel cap13 primeList13 22 1 = true
  rw [← cached_eq wheel cap13 primeList13 (primeList_positive (by decide +kernel)) 22 1 (by decide),
    ← rowsOk13, ← fastCached_eq]
  change fastCached wheel cap13 (rows13.drop 0) 22 1 = true
  exact
    (joinCached (rows := rows13) (bound := cap13) (i := 0) (k := 21) (a := 1) (p := 2) (b := 2) rfl rfl (by decide +kernel)
      (joinCached (rows := rows13) (bound := cap13) (i := 1) (k := 20) (a := 2) (p := 3) (b := 6) rfl rfl (by decide +kernel)
        (joinCached (rows := rows13) (bound := cap13) (i := 2) (k := 19) (a := 6) (p := 5) (b := 30) rfl rfl (by decide +kernel)
          (joinCached (rows := rows13) (bound := cap13) (i := 3) (k := 18) (a := 30) (p := 7) (b := 210) rfl rfl (by decide +kernel)
            (joinCached (rows := rows13) (bound := cap13) (i := 4) (k := 17) (a := 210) (p := 11) (b := 2310) rfl rfl (by decide +kernel)
              (joinCached (rows := rows13) (bound := cap13) (i := 5) (k := 16) (a := 2310) (p := 13) (b := 30030) rfl rfl (by decide +kernel)
                (joinCached (rows := rows13) (bound := cap13) (i := 6) (k := 15) (a := 30030) (p := 17) (b := 510510) rfl rfl (by decide +kernel)
                  (joinCached (rows := rows13) (bound := cap13) (i := 7) (k := 14) (a := 510510) (p := 19) (b := 9699690) rfl rfl (by decide +kernel)
                    (joinCached (rows := rows13) (bound := cap13) (i := 8) (k := 13) (a := 9699690) (p := 23) (b := 223092870) rfl rfl (by decide +kernel)
                      (joinCached (rows := rows13) (bound := cap13) (i := 9) (k := 12) (a := 223092870) (p := 29) (b := 6469693230) rfl rfl (by decide +kernel)
                        (joinCached (rows := rows13) (bound := cap13) (i := 10) (k := 11) (a := 6469693230) (p := 31) (b := 200560490130) rfl rfl (by decide +kernel)
                          (joinCached (rows := rows13) (bound := cap13) (i := 11) (k := 10) (a := 200560490130) (p := 37) (b := 7420738134810) rfl rfl (by decide +kernel)
                            (joinCached (rows := rows13) (bound := cap13) (i := 12) (k := 9) (a := 7420738134810) (p := 41) (b := 304250263527210) rfl rfl (by decide +kernel)
                              (joinCached (rows := rows13) (bound := cap13) (i := 13) (k := 8) (a := 304250263527210) (p := 43) (b := 13082761331670030) rfl rfl (by decide +kernel)
                                (joinCached (rows := rows13) (bound := cap13) (i := 14) (k := 7) (a := 13082761331670030) (p := 47) (b := 614889782588491410) rfl rfl (by decide +kernel)
                                  (joinCached (rows := rows13) (bound := cap13) (i := 15) (k := 6) (a := 614889782588491410) (p := 53) (b := 32589158477190044730) rfl rfl (by decide +kernel)
                                    (joinCached (rows := rows13) (bound := cap13) (i := 16) (k := 5) (a := 32589158477190044730) (p := 59) (b := 1922760350154212639070) rfl rfl (by decide +kernel)
                                      (joinCached (rows := rows13) (bound := cap13) (i := 17) (k := 4) (a := 1922760350154212639070) (p := 61) (b := 117288381359406970983270) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows13) (bound := cap13) (i := 18) (k := 3) (a := 117288381359406970983270) (p := 67) (b := 7858321551080267055879090) rfl rfl (by decide +kernel)
                                          check13_0
                                          (joinCached (rows := rows13) (bound := cap13) (i := 19) (k := 3) (a := 117288381359406970983270) (p := 71) (b := 8327475076517894939812170) rfl rfl (by decide +kernel)
                                            check13_1
                                            check13_2))
                                        (joinCached (rows := rows13) (bound := cap13) (i := 18) (k := 4) (a := 1922760350154212639070) (p := 67) (b := 128824943460332246817690) rfl rfl (by decide +kernel)
                                          check13_3
                                          check13_4))
                                      (joinCached (rows := rows13) (bound := cap13) (i := 17) (k := 5) (a := 32589158477190044730) (p := 61) (b := 1987938667108592728530) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows13) (bound := cap13) (i := 18) (k := 4) (a := 1987938667108592728530) (p := 67) (b := 133191890696275712811510) rfl rfl (by decide +kernel)
                                          check13_5
                                          check13_6)
                                        check13_7))
                                    (joinCached (rows := rows13) (bound := cap13) (i := 16) (k := 6) (a := 614889782588491410) (p := 59) (b := 36278497172720993190) rfl rfl (by decide +kernel)
                                      (joinCached (rows := rows13) (bound := cap13) (i := 17) (k := 5) (a := 36278497172720993190) (p := 61) (b := 2212988327535980584590) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows13) (bound := cap13) (i := 18) (k := 4) (a := 2212988327535980584590) (p := 67) (b := 148270217944910699167530) rfl rfl (by decide +kernel)
                                          check13_8
                                          check13_9)
                                        check13_10)
                                      check13_11))
                                  (joinCached (rows := rows13) (bound := cap13) (i := 15) (k := 7) (a := 13082761331670030) (p := 53) (b := 693386350578511590) rfl rfl (by decide +kernel)
                                    (joinCached (rows := rows13) (bound := cap13) (i := 16) (k := 6) (a := 693386350578511590) (p := 59) (b := 40909794684132183810) rfl rfl (by decide +kernel)
                                      (joinCached (rows := rows13) (bound := cap13) (i := 17) (k := 5) (a := 40909794684132183810) (p := 61) (b := 2495497475732063212410) rfl rfl (by decide +kernel)
                                        check13_12
                                        check13_13)
                                      check13_14)
                                    check13_15))
                                (joinCached (rows := rows13) (bound := cap13) (i := 14) (k := 8) (a := 304250263527210) (p := 47) (b := 14299762385778870) rfl rfl (by decide +kernel)
                                  (joinCached (rows := rows13) (bound := cap13) (i := 15) (k := 7) (a := 14299762385778870) (p := 53) (b := 757887406446280110) rfl rfl (by decide +kernel)
                                    (joinCached (rows := rows13) (bound := cap13) (i := 16) (k := 6) (a := 757887406446280110) (p := 59) (b := 44715356980330526490) rfl rfl (by decide +kernel)
                                      check13_16
                                      check13_17)
                                    check13_18)
                                  check13_19))
                              (joinCached (rows := rows13) (bound := cap13) (i := 13) (k := 9) (a := 7420738134810) (p := 43) (b := 319091739796830) rfl rfl (by decide +kernel)
                                (joinCached (rows := rows13) (bound := cap13) (i := 14) (k := 8) (a := 319091739796830) (p := 47) (b := 14997311770451010) rfl rfl (by decide +kernel)
                                  (joinCached (rows := rows13) (bound := cap13) (i := 15) (k := 7) (a := 14997311770451010) (p := 53) (b := 794857523833903530) rfl rfl (by decide +kernel)
                                    (joinCached (rows := rows13) (bound := cap13) (i := 16) (k := 6) (a := 794857523833903530) (p := 59) (b := 46896593906200308270) rfl rfl (by decide +kernel)
                                      check13_20
                                      check13_21)
                                    check13_22)
                                  check13_23)
                                check13_24))
                            check13_25)
                          check13_26)
                        check13_27)
                      check13_28)
                    check13_29)
                  check13_30)
                check13_31)
              check13_32)
            check13_33)
          check13_34)
        check13_35)
      check13_36)

private abbrev cap14 : ℕ := 5870967754641878262876793754372910

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowPart14_0 : List (ℕ × List ℕ) := [
  (2, [5870967754641878262876793754372910, 2935483877320939131438396877186455, 978494625773646377146132292395485, 195698925154729275429226458479097, 27956989307818467918460922639871, 2541544482528951628950992967261, 195503421732996279150076382097, 11500201278411545832357434241, 605273751495344517492496539, 26316250065014979021412893, 907456898793619966255617, 29272803186890966653407, 791156842888945044686, 19296508363145001089, 448756008445232583, 9548000179685799, 180150946786524, 3053405877737, 50055834061, 747102000, 10522563, 144144, 1824, 21, 0]),
  (3, [5870967754641878262876793754372910, 1956989251547292754292264584790970, 391397850309458550858452916958194, 55913978615636935836921845279742, 5083088965057903257901985934522, 391006843465992558300152764194, 23000402556823091664714868482, 1210547502990689034984993078, 52632500130029958042825786, 1814913797587239932511234, 58545606373781933306814, 1582313685777890089373, 38593016726290002179, 897512016890465166, 19096000359371599, 360301893573049, 6106811755475, 100111668122, 1494204001, 21045126, 288289, 3649, 43, 0, 0]),
  (5, [5870967754641878262876793754372910, 1174193550928375652575358750874582, 167741935846910807510765535839226, 15249266895173709773705957803566, 1173020530397977674900458292582, 69001207670469274994144605446, 3631642508972067104954979234, 157897500390089874128477358, 5444741392761719797533702, 175636819121345799920442, 4746941057333670268120, 115779050178870006539, 2692536050671395500, 57288001078114797, 1080905680719147, 18320435266426, 300335004367, 4482612005, 63135380, 864868, 10947, 131, 1, 0, 0]),
  (7, [5870967754641878262876793754372910, 838709679234554037553827679196130, 76246334475868548868529789017830, 5865102651989888374502291462910, 345006038352346374970723027230, 18158212544860335524774896170, 789487501950449370642386790, 27223706963808598987668510, 878184095606728999602210, 23734705286668351340600, 578895250894350032697, 13462680253356977504, 286440005390573989, 5404528403595735, 91602176332131, 1501675021838, 22413060027, 315676901, 4324341, 54738, 659, 7, 0, 0, 0]),
  (11, [5870967754641878262876793754372910, 533724341331079842079708523124810, 41055718563929218621516040240370, 2415042268466424624795061190610, 127107487814022348673424273190, 5526412513653145594496707530, 190565948746660192913679570, 6147288669247102997215470, 166142937006678459384201, 4052266756260450228882, 94238761773498842532, 2005080037734017926, 37831698825170149, 641215234324917, 10511725152867, 156891420192, 2209738312, 30270387, 383169, 4616, 51, 0, 0, 0, 0]),
  (13, [5870967754641878262876793754372910, 451612904203221404836676442644070, 26565464953130670872745673096710, 1398182365954245835407667005090, 60790537650184601539463782830, 2096225436213262122050475270, 67620175361718132969370170, 1827572307073463053226220, 44574934318864952517712, 1036626379508487267853, 22055880415074197188, 416148687076871645, 7053367577574095, 115628976681542, 1725805622112, 24307121438, 332974266, 4214864, 50781, 570, 5, 0, 0, 0, 0]),
  (17, [5870967754641878262876793754372910, 345351044390698721345693750257230, 18176370757405195860299671066170, 790276989452399820013029176790, 27250930670772407586656178510, 879062279702335728601812210, 23758439991955019691940870, 579474146145244382730265, 13476142933610334482099, 286726445395964563448, 5409932931999331385, 91693778508463243, 1503176696860053, 22435473087463, 315992578696, 4328665461, 54793233, 660159, 7417, 76, 0, 0, 0, 0, 0]),
  (19, [5870967754641878262876793754372910, 308998302875888329625094408124890, 13434708820690796940221496005430, 463265821403130928973155034670, 14944058754939707386230807570, 403893479863235334762994799, 9851060484469154506414507, 229094429871375686195686, 4874349571731397578631, 91968859843988633559, 1558794234643875145, 25554003846620904, 381403042486879, 5371873837843, 73587312847, 931484972, 11222710, 126097, 1299, 12, 0, 0, 0, 0, 0]),
  (23, [5870967754641878262876793754372910, 255259467593125141864208424103170, 8802050606659487650489945658730, 283937116343854440338385343830, 7673976117401471360496901184, 187170149204913935621875638, 4352794167556138037718038, 92612641862896553994000, 1747408337035784037622, 29617090458233627756, 485526073085797176, 7246657807250704, 102065602919024, 1398158944096, 17698214482, 213231499, 2395859, 24699, 244, 2, 0, 0, 0, 0, 0]),
  (29, [5870967754641878262876793754372910, 202447163953168215961268750150790, 6530553675908652127782862908090, 176501450700233841291428727245, 4304913431713020519303139688, 100114265853791174867514876, 2130090762846620741862018, 40190391751823032865321, 681193080539373438395, 11167099680973335055, 166673129566766194, 2347508867137552, 32157655714213, 407058933091, 4904324495, 55104769, 568090, 5624, 54, 0, 0, 0, 0, 0, 0]),
  (31, [5870967754641878262876793754372910, 189386056601350911705703024334610, 5118542070306781397451433090124, 124842489519677595059791050978, 2903313709759944071157931418, 61772632122552001513998540, 1165521360802867953094312, 19754599335641829713462, 323845890748226716614, 4833520757436219650, 68077757146989009, 932572015712178, 11804709059647, 142225410357, 1598038318, 16474621, 163115, 1583, 14, 0, 0, 0, 0, 0, 0]),
  (37, [5870967754641878262876793754372910, 158674804179510223320994425793862, 3870117175110005446853522580338, 90002725002558266205895873961, 1914951595799112046933954765, 36131162184888906545923674, 612392579404896721117350, 10039222613195028215038, 149839143480522809179, 2110410471556659284, 28909732487077524, 365945980849082, 4408987721073, 49539187877, 510713277, 5056567, 49092, 458, 4, 0, 0, 0, 0, 0, 0]),
  (41, [5870967754641878262876793754372910, 143194335479070201533580335472510, 3330100825094655849618147336570, 70853209044567145736556326310, 1336853000840889542199175968, 22658525437981178681341965, 371451236688216043956425, 5544048308779343939648, 78085187447596393516, 1069660102021868404, 13540001291416055, 163132545679711, 1832949951457, 18896391252, 187092982, 1816436, 16976, 155, 1, 0, 0, 0, 0, 0, 0]),
  (43, [5870967754641878262876793754372910, 136534133828880889834344040799370, 2904981570827252975198809378710, 54810973034476471230166214692, 928999542957228325935020588, 15229500704216857802213452, 227305980659953101525573, 3201492685351452134163, 43856064182896604577, 555140052948058285, 6688434372868172, 75150948009754, 774752041337, 7670812290, 74473905, 696017, 6385, 56, 0, 0, 0, 0, 0, 0, 0]),
  (47, [5870967754641878262876793754372910, 124914207545571877933548803284530, 2356871840482488262897147231783, 39946980347160818015205885284, 654868530281324885495178447, 9774157168377983365599678, 137664185470112441769009, 1885810759864553996835, 23871022276766506289, 287602678033331401, 3231490764419453, 33314337777520, 329844928490, 3202377946, 29928765, 274575, 2429, 19, 0, 0, 0, 0, 0, 0, 0]),
  (53, [5870967754641878262876793754372910, 110772976502676948356165919893828, 1877508076316558446714676608369, 30778820923222269618273387022, 459385386913765218183184880, 6470216717095284763143449, 88633105713634037851280, 1121938047008025795585, 13517325867566575850, 151880065927714335, 1565773875543446, 15502711639044, 150511763485, 1406651995, 12905064, 114204, 899, 6, 0, 0, 0, 0, 0, 0, 0]),
  (59, [5870967754641878262876793754372910, 99507928044777597675877860243608, 1631277508930780289768489512190, 24347425506429556563708798689, 342921486006050092446602798, 4697554602822604006117846, 59462716491425367166048, 716418270981028520072, 8049643494168859776, 82986015403802678, 821643716869333, 7977123464750, 74552555745, 683968401, 6052817, 47659, 363, 2, 0, 0, 0, 0, 0, 0, 0]),
  (61, [5870967754641878262876793754372910, 96245373026916037096340881219228, 1436498104879343837258819122675, 20232367674356955454349565108, 277155721566533636360952946, 3508300272994096662796872, 42268677987880682684299, 474928966155962726789, 4896174908824358008, 48476979295290673, 470650284420297, 4398600788974, 40354135678, 357116244, 2811938, 21465, 156, 1, 0, 0, 0, 0, 0, 0, 0]),
  (67, [5870967754641878262876793754372910, 87626384397639974072787966483177, 1234174428135774282715323471594, 16906499015558551818018129747, 214006316652639896430609237, 2578389357260721643742279, 28970666935513726334182, 298666669438285838496, 2957095737012731074, 28709667349638165, 268314648127459, 2461602276398, 21784090941, 171528275, 1309376, 9557, 68, 0, 0, 0, 0, 0, 0, 0, 0]),
  (71, [5870967754641878262876793754372910, 82689686685096876941926672596801, 1132735434042422971807214693106, 14338423215726873060850818900, 172752086936468350130732757, 1941034684679419664390255, 20010666852365151179280, 198125414379852981973, 1923547712425757106, 17977081424539786, 164927352518713, 1459534093085, 11492394433, 87728201, 640351, 4606, 30, 0, 0, 0, 0, 0, 0, 0, 0]),
  (73, [5870967754641878262876793754372910, 80424215817012030998312243210587, 1018028048316607987320408141906, 12265398172489252859282025806, 137813462612238796171708155, 1420757346517925733728950, 14066904420969561720088, 136571887582228754563, 1276372781142324809, 11709842028828667, 103626920609103, 815960004796, 6228702326, 45464980, 327086, 2195, 14, 0, 0, 0, 0, 0, 0, 0, 0]),
  (79, [5870967754641878262876793754372910, 74316047527112383074389794359150, 895374066591715458727587883845, 10060382770693432120534695324, 103715286295808578562213353, 1026884022730778005566468, 9969747793502699083169, 93175213023389711057, 854818468104492761, 7564765204464537, 59565080350114, 454695269848, 3318943575, 23877291, 160250, 1061, 6, 0, 0, 0, 0, 0, 0, 0, 0]),
  (83, [5870967754641878262876793754372910, 70734551260745521239479442823770, 794770238884781137522240930604, 8193507617368877706414854954, 81123837795731462439751039, 787610075686713227570398, 7360841828847787173555, 67530658980254928197, 597616451152698479, 4705641347659043, 35920926318007, 262196542467, 1886306060, 12659772, 83839, 534, 3, 0, 0, 0, 0, 0, 0, 0, 0]),
  (89, [5870967754641878262876793754372910, 65965929827436834414345997240145, 680061132241616849632432961238, 6733278537045711382499336249, 65371636281997197888343070, 610949871794366335405075, 5605044695361159040413, 49602165445673973808, 390568231855700581, 2981436884394660, 21762313024778, 156563403055, 1050761094, 6958682, 44322, 271, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (97, [5870967754641878262876793754372910, 60525440769503899617286533550236, 599261789797068313042440926239, 5818075629097750612062533264, 54374538589698603851051712, 498848977887143154596804, 4414592724664983668998, 34760572635157351724, 265347882711124822, 1936845859205290, 13934142871980, 93517737395, 619322764, 3944730, 24200, 144, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (101, [5870967754641878262876793754372910, 58128393610315626365116769845276, 564353336022481809370065726653, 5274330243200764573552016136, 48388350855052885995890056, 428215494292503415892832, 3371775545610263117266, 25738744622979107765, 187874048342913195, 1351611858582109, 9071220527396, 60074308128, 382638905, 2347477, 14056, 81, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (103, [5870967754641878262876793754372910, 56999686938270662746376638391970, 532707354563277221928753629831, 4887223436360341485584895686, 43249764923542845005176068, 340549330106636574843906, 2599613206920889884304, 18975278882634232732, 136512797716793041, 916193273267067, 6067505120973, 38646529432, 237095272, 1419732, 8206, 45, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (107, [5870967754641878262876793754372910, 54868857520017553858661623872644, 503384013945115173015244255712, 4454725787124913035533135006, 35076581000983567208922322, 267760160312851658083376, 1954453724911325971411, 14060818164829683247, 94367907146507941, 624953027460317, 3980592531594, 24420813077, 146232413, 845274, 4722, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (109, [5870967754641878262876793754372910, 53862089492127323512631135361219, 476655659222365694802045445674, 3753194167105241691354688548, 28650337153475127414921286, 209126548565511878941031, 1504507543636776107489, 10097366064676349714, 66869973938253971, 425923400880598, 2613026999267, 15646868259, 90444325, 505275, 2791, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (113, [5870967754641878262876793754372910, 51955466855237860733422953578521, 409098164214471344357661051799, 3122886749728788888226420242, 22794793793640794804572410, 163991322256408595716348, 1100612901049722118901, 7288827159269682906, 46425650695985241, 284819942920154, 1705508640240, 9858431446, 55075036, 304281, 1593, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (127, [5870967754641878262876793754372910, 46228092556235261912415698853330, 352886202719353144369585487430, 2575811698681409812916682390, 18531019414974171315947355, 124369257818618599435888, 823637468997474168449, 5246098528646332283, 32184653549977498, 192722476347170, 1114002753451, 6223479069, 34383862, 180020, 932, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (131, [5870967754641878262876793754372910, 44816547745357849334937356903610, 327128085732539046240418663530, 2353439465701719757125314126, 15794895742964562128357812, 104601958562679219393098, 666254513138084199956, 4087451000847142331, 24475754496090672, 141478349688385, 790381841834, 4366750507, 22862568, 118458, 601, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowPart14_32 : List (ℕ × List ℕ) := [
  (137, [5870967754641878262876793754372910, 42853779230962615057494844922430, 308300570006925288183416150521, 2069131342328357638814873493, 13702856571710977740495850, 87279341221089030194241, 535456081110975645363, 3206323838987878115, 18533663809178486, 103540021280326, 572044316465, 2994996421, 15518116, 78772, 395, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (139, [5870967754641878262876793754372910, 42237178090948764481128012621387, 283470993898984996517637668599, 1877291350324403950447931580, 11957269747289197136611029, 73357483112203663414791, 439266365941339301884, 2539111941857452612, 14184982915404763, 78370071355827, 410314509716, 2125981915, 10791786, 54230, 257, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (149, [5870967754641878262876793754372910, 39402468151958914515951635935388, 260943497695092149112262489638, 1662060494873198401988933055, 10196690152596309214656031, 61058024865846162962012, 352936559918185913075, 1971712625241262084, 10893439918460011, 57033716850575, 295511486272, 1500058305, 7537981, 35725, 160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (151, [5870967754641878262876793754372910, 38880581156568730217727110956111, 247647013736106561896351025198, 1519306832736850072983748620, 9097645705011078281339812, 52587547427809701048207, 293785181160948050548, 1623122547850541715, 8498023810735820, 44031211454589, 223508687586, 1123159234, 5323029, 23870, 105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (157, [5870967754641878262876793754372910, 37394699074152090846349004804922, 229415331743264361020546041747, 1373744501456672820482311627, 7940719661599264858279257, 44361562355303155632845, 245091504725431799076, 1283201595421108895, 6648712929643051, 33749811825599, 169597044349, 803777461, 3604383, 15878, 69, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (163, [5870967754641878262876793754372910, 36018207083692504680225728554435, 215677886728697632815722925475, 1246692986871084582749843499, 6964765289782595434356667, 38479366241892792455009, 201462650481114096623, 1043847929953959049, 5298720456619081, 26626735962909, 126193061435, 565888167, 2492899, 10886, 46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (167, [5870967754641878262876793754372910, 35155495536777714148962836852532, 203210956859986786988224490477, 1135256742234563055800136818, 6272136697428525170166501, 32838412028421597749562, 170147212582495325127, 863691434428910279, 4340157961954323, 20569469014001, 92239771363, 406342605, 1774421, 7615, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (173, [5870967754641878262876793754372910, 33936229795617793427033489909670, 189587875953172030318622848657, 1047446828470563703417805793, 5484014808746406824176993, 28414584501276719296253, 144236469549628016732, 724806379646371943, 3435101325338255, 15404041817660, 67859215055, 296328450, 1271795, 5321, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (179, [5870967754641878262876793754372910, 32798702539898761245121752817725, 181208301325407520691280402307, 948734561913128380582619907, 4915723118720872438251916, 24952909232085646894679, 125391503678822346204, 594272529283518228, 2664899234455238, 11739644204648, 51264821854, 220020694, 920588, 3819, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (181, [5870967754641878262876793754372910, 32436285937247946203739192013110, 169823486582449980124288963419, 879914438251036166447093074, 4466570752543330794147680, 22445079158509199970591, 106374782741749762893, 477016962967487725, 2101396312632104, 9176403111930, 39383704343, 164785373, 683756, 2724, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (191, [5870967754641878262876793754372910, 30738051071423446402496302378915, 159264513323437546126923846522, 808449306210342873740730185, 4062559327690165194677036, 19253835676256707083777, 86340070297115278402, 380352732586410918, 1660928963259436, 7128450486092, 29826152661, 123759969, 493067, 1918, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (193, [5870967754641878262876793754372910, 30419522044776571310242454685870, 154413817486175488884479465410, 775948831588821552183313896, 3677482614165031053001487, 16490953426749018174894, 72647371924004485351, 317237431982552337, 1361534042843572, 5696795158341, 23638154183, 94175913, 366443, 1393, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (197, [5870967754641878262876793754372910, 29801866774831869354704536824227, 149758124496642559571379582031, 709754144533850993229287118, 3182754011362560507754650, 14020942781332865672927, 61226824372632601191, 262776070268809447, 1099481465559872, 4562163757509, 18175951225, 70723545, 268910, 999, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (199, [5870967754641878262876793754372910, 29502350525838584235561777660165, 139821566473168645666169562370, 627002540238424420027666198, 2762125727922574537566811, 12061684401408622434789, 51766885842955461093, 216597848715294816, 898746260229439, 3580662391352, 13932538487, 52975431, 196934, 726, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (211, [5870967754641878262876793754372910, 27824491728160560487567742911719, 124773505507446459585505573595, 549663019856592332975795478, 2400275195880315864523124, 10301610282748136757609, 43102971894343668441, 178850505785658375, 712551815879117, 2772575159062, 10542110870, 39190003, 144612, 522, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (223, [5870967754641878262876793754372910, 26327209662071202972541676028578, 115978897189740982257892845940, 506458066330746647414379239, 2173639769659856855855704, 9094727069706514041237, 37737456720773917183, 150348433150493693, 585013358562232, 2224385393772, 8269090683, 30513249, 110156, 392, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (227, [5870967754641878262876793754372910, 25863294073312239043510104644814, 112940148791756502373406570501, 484721668634148078855822190, 2028124136544552631195908, 8415452848732583531933, 33527700592560093752, 130457978959377796, 496037942811322, 1844007222346, 6804454695, 24564818, 87419, 308, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (229, [5870967754641878262876793754372910, 25637413775728726038763291503811, 110031818779951613900271637355, 460384178995613447281471286, 1910307796662296461748843, 7610788034511141281867, 29613961223778759851, 112600613018170189, 418589639472751, 1544611215766, 5576213775, 19844177, 70120, 239, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (233, [5870967754641878262876793754372910, 25197286500608919583162204954390, 105427976989995479427456924495, 437460485435665889740485163, 1742870459903051353547749, 6781597120245336006022, 25785540381160973406, 95857027439260124, 353715968410553, 1276952954550, 4544316564, 16057655, 54804, 178, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (239, [5870967754641878262876793754372910, 24564718638668946706597463407418, 101928293106510152309533043184, 406088817157410965376625670, 1580112129017163289403212, 6008030908810506803814, 22334687393347608936, 82415820639659073, 297530038410321, 1058825759467, 3741433779, 12769398, 41594, 133, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (241, [5870967754641878262876793754372910, 24360862052455926401978397321049, 97055227300621220725013535143, 377646798835102026167367841, 1435919387205711126111664, 5337990287010078535731, 19697381132878518582, 71109679180066854, 253059356512693, 894202673189, 3051886256, 9940997, 31964, 102, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (251, [5870967754641878262876793754372910, 23390309779449714194728261969613, 91012878519259588306335649687, 346056572316576381392911215, 1286455659169428927111194, 4747068853023722978270, 17137432682396111834, 60987304919559116, 215502844238724, 735504587845, 2395780416, 7703474, 24611, 77, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (257, [5870967754641878262876793754372910, 22844232508334156664890248071489, 86860199651460671729620715100, 322900370451526660704909721, 1191514282108954467545792, 4301495603281424070562, 15307813534809338329, 54091213903919923, 184611651549214, 601340884525, 1933571975, 6177546, 19487, 58, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (263, [5870967754641878262876793754372910, 22323071310425392634512523780885, 82985395206042351801161798441, 306219170502001298159268628, 1105484370043325986134543, 3934108078445999950656, 13901441973307420320, 47445194448148192, 154544607322958, 496927997823, 1587629386, 5008294, 15130, 44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (269, [5870967754641878262876793754372910, 21825158939189138523705552990233, 80535641842026341415887649410, 290742389321394734353385015, 1034670424631297987022722, 3656079238979851544249, 12478086139862974553, 40645231725938027, 130692063427453, 417546528522, 1317181477, 3979400, 11808, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (271, [5870967754641878262876793754372910, 21664087655505085840873777691412, 78209702727455183541060569283, 278326344225819158509112346, 983485315285580065403223, 3356605171623140154959, 10933567334277329494, 35156165061984982, 112320016172475, 354321817578, 1070458663, 3176435, 9153, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (277, [5870967754641878262876793754372910, 21194829439140354739627414275714, 75426439285196991955969445821, 266524520442392197724273660, 909640001509870981994108, 2962996747589156293140, 9527320731797930203, 30438724382740991, 96021212563851, 290094297775, 860813939, 2480731, 7108, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (281, [5870967754641878262876793754372910, 20893123681999566771803536492430, 73827292162542638769623803860, 251970280418234262012367931, 820750099082196293199895, 2639067842708026666237, 8431526654019254524, 26597875880186922, 80356120483948, 238445461376, 687162712, 1968947, 5577, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (283, [5870967754641878262876793754372910, 20745469097674481494264288884709, 70803648797523827625475388685, 230630777842097158389170647, 741578063800955493212767, 2369258989779410521446, 7474003122332525304, 22580069855989502, 67003174646853, 193092722325, 553274276, 1567349, 4365, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (293, [5870967754641878262876793754372910, 20037432609699243218009534997859, 65268510129313495824135293152, 209866592055670404579213161, 670500294107573177569371, 2115142883620104661102, 6390159769245029187, 18961898425059433, 54645240418038, 156576620108, 443559830, 1235542, 3366, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (307, [5870967754641878262876793754372910, 19123673467888854276471640893722, 61490911472311428541709456249, 196456586173518941027825738, 619736864900690665702920, 1872316812388793551972, 5555836238542414100, 16011055442485343, 45876949691935, 129963030288, 362014011, 986414, 2644, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (311, [5870967754641878262876793754372910, 18877709821999608562304803068723, 60312171955270314895542501817, 190259217524512034370796535, 574801261403359620455578, 1705641725232521128948, 4915394020843000371, 14084223555424069, 39898650298651, 111138301667, 302829159, 811874, 2142, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowPart14_64 : List (ℕ × List ℕ) := [
  (313, [5870967754641878262876793754372910, 18757085478089067932513718065089, 59170616650123242689317722602, 178763192296444841961684962, 530454576547314071102922, 1528687540482173115570, 4380193525736885717, 12408480242880696, 34564011818609, 94179868715, 252492945, 666208, 1739, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (317, [5870967754641878262876793754372910, 18520403011488574961756447174677, 55952879188787235534007393276, 166032282459309304255214816, 478479200170920185173529, 1371000573555645229723, 3883854316021657874, 10818535699224673, 29478298907969, 79030291978, 208523197, 544446, 1399, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (331, [5870967754641878262876793754372910, 17737062702845553664280343668800, 52632233539601049448903096940, 151677906454181698700008924, 434607181817139537822375, 1231181818178865546239, 3429475816654221577, 9344620753826216, 25052602557174, 66101853712, 172589696, 443675, 1117, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (337, [5870967754641878262876793754372910, 17421269301607947367586925087159, 50205387036334142269702954141, 143854977181473187019206172, 407521181817204495805116, 1135156495312547342075, 3093069469516477771, 8292411446424873, 21879713578957, 57127189501, 146856528, 369915, 922, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (347, [5870967754641878262876793754372910, 16919215431244605944889895545743, 48479127310156464025472480073, 137334638272397915086324306, 382547738920328454279454, 1042364411227053008935, 2794542657445182329, 7373463476108660, 19251862861902, 49490650030, 124661586, 310876, 760, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (349, [5870967754641878262876793754372910, 16822257176624293016838950585595, 47655119480522076534954534236, 132744065405353973634970847, 361700450695787394100738, 969706302133478268366, 2558591826209705193, 6680396413080170, 17173255560617, 43257570681, 107874241, 263751, 629, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (353, [5870967754641878262876793754372910, 16631636698702204710699132448648, 46327678826468536798604825762, 126233457292829800541157563, 338427499444583915659939, 892948547347187112559, 2331458348164979406, 5993466190655474, 15096892167897, 37648110144, 92049169, 219687, 521, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (359, [5870967754641878262876793754372910, 16353670625743393489907503494074, 44560410424368919591028619874, 119464907303938122227958766, 315210837213557050733400, 823004796902237730374, 2115693565301382340, 5329202935267965, 13289782880967, 32493356677, 77549777, 184203, 427, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (367, [5870967754641878262876793754372910, 15997187342348442133179274535076, 42887901722113785879837197144, 113160690559666981213290757, 295458722087903345204414, 759533989943196260165, 1913183853761199647, 4771032054267330, 11665115047108, 27840370040, 66129144, 153431, 354, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (373, [5870967754641878262876793754372910, 15739859932015759417900251352206, 41529973435397782105277708053, 108433351006260527690020125, 278748974309153027480771, 702138474330360270732, 1750968763916110400, 4281097222288778, 10217415804985, 24269396211, 56309503, 130045, 296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (379, [5870967754641878262876793754372910, 15490680091403372725268585103886, 40445639925335176828377506798, 103973367417314079250327780, 261897650925224380983193, 653111348940709179509, 1596849263913714375, 3811096095259461, 9052484786839, 21003444981, 48506801, 110493, 249, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (383, [5870967754641878262876793754372910, 15328897531702032017955075076691, 39405906251162036035874228988, 99259209700660040392630299, 247529201248528779033990, 605205871023297748249, 1444405420103335914, 3430891734212199, 7960305647824, 18384077708, 41877170, 94530, 210, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (389, [5870967754641878262876793754372910, 15092462094195059801739829702758, 38016277315352795470377404792, 94803684078186522370018465, 231793848601923037579507, 553207275899577655321, 1314031534203272340, 3048797063116641, 7041101762394, 16038956178, 36205318, 80635, 176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (397, [5870967754641878262876793754372910, 14788331875672237437976810464415, 36878633106414557201937183203, 90167807106148061618428320, 215197630324935707919876, 511158266805072940427, 1185982057552373411, 2738988585571301, 6239153953465, 14083868969, 31367191, 68637, 148, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (401, [5870967754641878262876793754372910, 14640817343246579209169061731603, 35796619421140780462516043353, 85433459238999476044191034, 202929831921613957349622, 470834876848292244430, 1087378468471806569, 2476944119525755, 5591295980870, 12452775013, 27248960, 59108, 127, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (409, [5870967754641878262876793754372910, 14354444387877452965468933384774, 34258817154838789893720604736, 81374862600567196897198586, 188804785616165190016702, 436038765857194434218, 993254591929827868, 2242109688329182, 4993562780243, 10926833217, 23702458, 51193, 109, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (419, [5870967754641878262876793754372910, 14011856216329065066531727337405, 33282318803631983530954221704, 77221157317011562716831140, 178339855235592523595452, 406241128099299598167, 917022862526635661, 2042367177119455, 4469074785819, 9694305392, 20938024, 44835, 93, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (421, [5870967754641878262876793754372910, 13945291578721801099469818893997, 32355664915827844778352248013, 74724399343713267386494799, 170215032673606531632106, 384232579398660342284, 855751847213051987, 1872542335258319, 4061913959345, 8773032309, 18785936, 39219, 80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (431, [5870967754641878262876793754372910, 13621734929563522651686296413858, 31458972123703285569714310424, 71660528755588349817116880, 161761915926836004101843, 360271527676694886641, 788340323143752487, 1710065776884495, 3693446602342, 7908879234, 16511230, 33903, 69, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (433, [5870967754641878262876793754372910, 13558816985316116080546867793009, 30885687893658578771177375382, 69719385764466317767894752, 155277028428655496142304, 339774679274957321974, 737038349837217618, 1591875485609541, 3408726949913, 7116340187, 14612608, 29760, 59, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (439, [5870967754641878262876793754372910, 13373502857954164607919803540712, 30188494036013915593498427857, 67234953309607829829617879, 147122436126056520414918, 319137605479515228665, 689282085268931379, 1475978769312486, 3081375301278, 6327259345, 12886475, 25824, 51, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (443, [5870967754641878262876793754372910, 13252748881810108945545809829284, 29516144502917837295202249062, 64586749459338812462149341, 140101408805507185384271, 302594835433060875559, 647954679728181746, 1352723757261339, 2777666852692, 5657162632, 11336999, 22538, 44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (449, [5870967754641878262876793754372910, 13075652014792601921774596334906, 28611930010487093920732158282, 62064924100839683125232447, 134049512096845967873072, 287043923119584513646, 599256624466773514, 1230506415742861, 2506123046319, 5022290673, 9984673, 19616, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (457, [5870967754641878262876793754372910, 12846756574708705170408739068649, 27867150921277017723229368912, 60188230931483839575009436, 128882721480693446627429, 269066224385581308199, 552497380668544780, 1125249247797443, 2255008512620, 4483118315, 8807698, 16905, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (461, [5870967754641878262876793754372910, 12735287971023597099515821592999, 27506021535688114685779312295, 58899403716676905108735144, 122963264544210657847046, 252491302965524964778, 514238906243431700, 1030538890267398, 2048785070114, 4025118015, 7725754, 14771, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (463, [5870967754641878262876793754372910, 12680275927952220870144262968408, 27152625113388053255126901431, 56686064954881113267488311, 116398490667107008762809, 237064135778222013773, 475078428413270568, 944489917322605, 1855579405348, 3561572754, 6809890, 12587, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (467, [5870967754641878262876793754372910, 12571665427498668657123755362682, 26245648074109955442847088439, 53892501178870545057180879, 109760694865316792377150, 219961312355344273300, 437298831720366348, 859133264676554, 1649008185559, 3152979322, 5828057, 10654, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (479, [5870967754641878262876793754372910, 12256717650609349191809590301404, 25167798050532544541703470844, 51258244502102942040129268, 102721932869945775631521, 204218554413411084754, 401215234603951050, 770086822656335, 1472441343511, 2721703037, 4975691, 8933, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (487, [5870967754641878262876793754372910, 12055375266205088835475962534646, 24552699116507309237221919622, 49203805844704026527498836, 97820687564023909597413, 192182097375292553236, 368871588052384939, 705299403541845, 1303695755160, 2383356042, 4278915, 7600, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (491, [5870967754641878262876793754372910, 11957164469739059598527074856156, 23962253446370860918891933579, 47638674843679643973940225, 93592681421767473426208, 179640463381511465309, 343480809524878518, 634899832763176, 1160694392620, 2083831943, 3701300, 6504, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (499, [5870967754641878262876793754372910, 11765466442168092711175939387520, 23390589348246705191204650869, 45954006578087829452268469, 88203467520322129466926, 168649077476715352709, 311735817886719690, 569900946776452, 1023161484338, 1817338338, 3193916, 5593, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (503, [5870967754641878262876793754372910, 11671904084775105890411120784041, 22931049282465826896681966176, 44013530292640742603996096, 84155889660880961001904, 155556173125473125696, 284380572441449955, 510557580684829, 906851830701, 1593764201, 2791180, 4837, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowPart14_96 : List (ℕ × List ℕ) := [
  (509, [5870967754641878262876793754372910, 11534317789080310929031028986980, 22138805737198293529810036443, 42330412499423123383958004, 78244755082112982225430, 143043427938049327651, 256810463084469169, 456146470842751, 801663393396, 1403963911, 2433213, 4145, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (521, [5870967754641878262876793754372910, 11268652120233931406673308549660, 21546179962206369802434624377, 39826580336795507952744222, 72809104820467107774669, 130716525709994807494, 232178553658960581, 408046667238946, 714617630891, 1238505426, 2109889, 3557, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (523, [5870967754641878262876793754372910, 11225559760309518667068439300904, 20749648355470459643379739927, 37933543611463363150602815, 68103309894907294704852, 120965026456318463063, 212592313631491147, 372315785694380, 645261327026, 1099252686, 1853714, 3094, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (541, [5870967754641878262876793754372910, 10852066089911050393487603982205, 19839243308795338927765272362, 35618031075036515130637831, 63264708836654556182305, 111185780029269870267, 194721155918160893, 337471674034940, 574909155085, 969492672, 1618518, 2693, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (547, [5870967754641878262876793754372910, 10733030630058278359921012348030, 19269354811594754685675067052, 34226207480630114894627117, 60151506995834999814810, 105344145351725043458, 182572175652903021, 311025852901027, 524495536089, 875618591, 1456936, 2400, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (557, [5870967754641878262876793754372910, 10540337081942330813064261677509, 18721735491904672847361033174, 32902874326721744898701288, 57623247507393598771806, 99866980082137952810, 170131141536861929, 286899058240913, 478963369350, 796944042, 1312922, 2141, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (563, [5870967754641878262876793754372910, 10428006668990902775980095478459, 18326900999984011908576617712, 32096148861618234515896002, 55625907905750839715590, 94763045836032094915, 159802775440189030, 266782596728195, 443897831494, 731297910, 1192981, 1933, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (569, [5870967754641878262876793754372910, 10318045262990998704528635772184, 18070131809091066032449449688, 31317386150937722759877729, 53351594805686069437611, 89968962572826424009, 150198601957973996, 249914479131404, 411720723445, 671648814, 1088571, 1758, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (571, [5870967754641878262876793754372910, 10281904999372816572463736872807, 17819592719883564250370427855, 30357057444435373510000728, 51192339703938235261384, 85463004514087204109, 142201338625769058, 234269091640476, 382168175596, 619397367, 1000641, 1585, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (577, [5870967754641878262876793754372910, 10174987443053515186961514305672, 17333879800772598274210416193, 29230825970948732334250280, 48799375577543793546327, 81196964355314132356, 133767651326711914, 218218028265435, 353675896702, 571366553, 905493, 1412, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (587, [5870967754641878262876793754372910, 10001648645045789204219410143735, 16866186585237418556862411709, 28157239708242768876231071, 46850648433016254369768, 77183934815512774909, 125911802309156239, 204070992397335, 329678501449, 522469891, 815085, 1267, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (593, [5870967754641878262876793754372910, 9900451525534364692878235673478, 16528299708738505330347638853, 27501330630180541315054307, 45306969736705998871588, 73910227955474712677, 119789672537236163, 193521280350946, 306689826229, 478455267, 744098, 1150, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (599, [5870967754641878262876793754372910, 9801281727281933660896149840355, 16308289063697060999827204393, 26867033053866657330852066, 43828765177596504618029, 71035275814581044761, 114758119248111542, 181867066954217, 283723973407, 441250347, 681994, 1044, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (601, [5870967754641878262876793754372910, 9768665149154539538896495431568, 16093352799266127741180387860, 26253430341380306266199653, 42550130212934045812317, 68740113429618813913, 108938373105576567, 169950660071102, 264308958119, 408514618, 625596, 949, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (607, [5870967754641878262876793754372910, 9672105032358942772449413104403, 15778311635169564065985992013, 25572628257973361533202580, 41312808171200907161878, 65471962236451516896, 102140346702732475, 158849683830066, 245517285672, 375983592, 570536, 863, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (613, [5870967754641878262876793754372910, 9577435162547925388053497152321, 15522585352589830450653966211, 25076874559918950647260042, 39741481077526070756355, 61999190448558612724, 96421758084850097, 149028992403168, 228222040433, 346315691, 523926, 778, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (617, [5870967754641878262876793754372910, 9515344821137566066250881287476, 15372124105230316746770405957, 24361527900523481373645651, 38005503744966429600071, 59106537706013109797, 91354772343142364, 139900110785822, 212291518643, 321167199, 477217, 704, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (619, [5870967754641878262876793754372910, 9484600572927105432757340475562, 15031062714622988007539366839, 23449395810644287063243942, 36468733764610088745324, 56365894535718838864, 86318368354852739, 130983867002811, 198160161880, 294443033, 434923, 636, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (631, [5870967754641878262876793754372910, 9304227820351629576666868073491, 14515176006788813692148000114, 22574146200293644933356143, 34890488717609961257119, 53431070011653845723, 81079013674740281, 122661140203843, 182260238044, 269217486, 394169, 570, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (641, [5870967754641878262876793754372910, 9159076060283741439745388072344, 14244286252385289952947726395, 22015898380811885553242235, 33715005177353576651213, 51160857628761117831, 77399179468624989, 115006210205980, 169876233686, 248720693, 359943, 513, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (643, [5870967754641878262876793754372910, 9130587487778970859839492619553, 14112190862100418639628272982, 21611318318683642633427676, 32794109740035876530239, 49612874039388618048, 73718980742033607, 108890665793254, 159429964558, 230723537, 329134, 464, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (647, [5870967754641878262876793754372910, 9074138724330569185280979527624, 13896077678913582213293996213, 21086612562843068608943848, 31901078007326881405361, 47401304617127609814, 70016698105062939, 102513467210926, 148355234748, 211633715, 298496, 415, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (653, [5870967754641878262876793754372910, 8990762258257087692001215550341, 13643038328159465389986670030, 20639997470740492269268789, 30668644087281563550176, 45300803673975721639, 66326213285469577, 95985836882010, 136927014097, 193126959, 268604, 369, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (659, [5870967754641878262876793754372910, 8908904028288130899661295530156, 13477918348393541451832519712, 20026624588994860998265259, 29581424799106146230820, 43311017275411634305, 62678751483953161, 89413340205354, 126111904379, 175399032, 241264, 329, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (661, [5870967754641878262876793754372910, 8881948191591343816757630490730, 13197545604147613397856806078, 19494158942610950366110496, 28541960384496267007482, 41305297227925133151, 58923391195328292, 83107744986358, 115587962428, 158993070, 216907, 293, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (673, [5870967754641878262876793754372910, 8723577644341572455983348817790, 12885639061065838191999038135, 18866235814152032491945883, 27302801467658513012946, 38948361580112001445, 54934219435983076, 76403643165484, 105094419759, 143375743, 194013, 261, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (677, [5870967754641878262876793754372910, 8672035088097309103215352665248, 12696976702924317867079579304, 18374785387734179257712849, 26212247343415376972486, 36970729680416610680, 51419651850370807, 70728544498446, 96491875168, 130570873, 175734, 234, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (683, [5870967754641878262876793754372910, 8595853227879763196012875189418, 12439729707496039357471599405, 17745691451492210210373180, 25029183993642045430709, 34811104302701036760, 47883224625448468, 65324999489015, 88396481040, 118972383, 158418, 209, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (691, [5870967754641878262876793754372910, 8496335390219794881153102394172, 12120307261369179573684882160, 17094932667657517029174728, 23775984238744808107336, 32704242419181304136, 44616974650997686, 60374796550741, 81258138022, 108199917, 142932, 187, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (701, [5870967754641878262876793754372910, 8375132317606103085416253572571, 11812598473351344267159737055, 16429205108972662402169314, 22598631511654281158417, 30830329483839401307, 41718984416562112, 56149373373569, 74766142974, 98766371, 129784, 168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (709, [5870967754641878262876793754372910, 8280631529819292331278975676125, 11516872781389836343920689396, 15841640689669651092050466, 21612060968171420316576, 29245008076010041023, 39360710734872195, 52411066224863, 69235226188, 90979272, 118308, 153, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (719, [5870967754641878262876793754372910, 8165462802005393967839768782159, 11231723248975782624263780993, 15322951226433537004452634, 20734710725891119085862, 27906743911024386387, 37159445953427944, 49087775367804, 64504304031, 83880759, 108513, 137, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowPart14_128 : List (ℕ × List ℕ) := [
  (727, [5870967754641878262876793754372910, 8075609016013587706845658534213, 11017201931805713106201444112, 14908257011915714622735377, 20064948872026533812564, 26717641640514692160, 35294110489451376, 46378594598490, 60310266057, 78021042, 99137, 124, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (733, [5870967754641878262876793754372910, 8009505804422753428208449869540, 10838302847662724530728619579, 14587217829963290081734346, 19423725472654181200711, 25658818325831150859, 33717238273102694, 43845563424060, 56721298090, 72072805, 90430, 111, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (739, [5870967754641878262876793754372910, 7944475987336777081024078152060, 10692430669363091629911276113, 14237590771455514820121539, 18807913832834233580081, 24714735654184275400, 32138797989836508, 41576711500435, 52829366582, 66285278, 81934, 101, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (743, [5870967754641878262876793754372910, 7901706264659324714504433047608, 10521579580105625452069817639, 13899048322464498615680076, 18264189648442179521261, 23750571714489180131, 30725189798821707, 39040901904474, 48984820457, 60549839, 74660, 90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (751, [5870967754641878262876793754372910, 7817533628018479710887874506488, 10326992903591122471450296573, 13570292908792539384297367, 17646674783865460837837, 22828816020524528897, 29007390115024814, 36395721599780, 44988531025, 55472911, 67567, 82, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (757, [5870967754641878262876793754372910, 7755571670596932976059172727044, 10191289974503197077607322900, 13252652762682961089216284, 17144440831413921202090, 21784549976383635580, 27333186921434925, 33786386800290, 41660156350, 50743186, 61656, 74, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (761, [5870967754641878262876793754372910, 7714806510698920187748743435444, 10032258141351001544536727484, 12978341709380338349982829, 16490904332122412134666, 20691222499526238562, 25576294807819825, 31536738357361, 38412592396, 46673866, 56437, 68, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (769, [5870967754641878262876793754372910, 7634548445568112175392449615569, 9876518040838437484336933525, 12549578196745155634481491, 15746020322139467546400, 19463560348750886954, 23999457889951771, 29231982813583, 35518812653, 42948987, 51808, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (773, [5870967754641878262876793754372910, 7595042373404758425455101881465, 9650625633297024682916266685, 12108689627725250543182266, 14967477908189432068210, 18455583117372912537, 22479394783645447, 27313966930310, 33027771378, 39840496, 47485, 55, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (787, [5870967754641878262876793754372910, 7459933614538600079894274147869, 9360017082231618669879892280, 11569860423030430988726690, 14266165749729261391771, 17376572167757931049, 21113696437129928, 25530467275852, 30796703589, 36706440, 43032, 50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (797, [5870967754641878262876793754372910, 7366333443716283893195475225060, 9105480152924949188127905098, 11227472445036928715324173, 13675362296025491736083, 16616479096021253628, 20092477746095832, 24237005725085, 28887968683, 33866317, 39517, 46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (809, [5870967754641878262876793754372910, 7257067681881184502937940363872, 8948295538694432186113366663, 10899263749932316913658181, 13243333839528939141747, 16013704763638378647, 19316893562893098, 23023711040397, 26991454912, 31495279, 36665, 42, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (811, [5870967754641878262876793754372910, 7239171090803795638565713630546, 8817504373695244383149468490, 10713857076178911765673716, 12955087153783448326086, 15627366892380516678, 18626182231681187, 21836087024245, 25479681475, 29662027, 34370, 39, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (821, [5870967754641878262876793754372910, 7150996047066843194734218945643, 8688938088781097441961383895, 10506575681718376592456328, 12673794549720599025882, 15105833789893443415, 17709066576662887, 20664021676386, 24055904163, 27874744, 31784, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (823, [5870967754641878262876793754372910, 7133618170889280999850296177852, 8625898634690787182406645922, 10405185325320611800249271, 12401889541502517044397, 14539143659440231001, 16965161796312988, 19749897318175, 22885164910, 26094828, 29619, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (827, [5870967754641878262876793754372910, 7099114576350517851120669594163, 8563467522738863511605150294, 10206755092656571527538915, 11965715231719310114348, 13962328158365589398, 16254165492858660, 18834490721736, 21476044152, 24376894, 27606, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (829, [5870967754641878262876793754372910, 7081987641305040124097459293574, 8440986461626984653274683305, 9895646496631869464565865, 11546845386968342432398, 13442194862594112261, 15576123826876143, 17760688514111, 20159691843, 22830908, 25739, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (839, [5870967754641878262876793754372910, 6997577776688770277564712460515, 8203490945707819786125102532, 9572334825796755876458696, 11143579541090519064561, 12912606652480323365, 14723610778198772, 16712384538250, 18926822806, 21338018, 23525, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (853, [5870967754641878262876793754372910, 6882728903448860800558961025056, 8031188918843478180348846003, 9349463234974945495167457, 10833676981430991303786, 12353109442908770015, 14021690627592247, 15879604334759, 17902597897, 19738255, 21666, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (857, [5870967754641878262876793754372910, 6850604147773486887837565641041, 7975092139433628507377841258, 9241126465160635582129595, 10537202354801180823408, 11960502105336187086, 13545302497549475, 15270916006256, 16836732090, 18481593, 20110, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (859, [5870967754641878262876793754372910, 6834653963494619630822809958524, 7919645380642664693885063683, 9030382418064611965661418, 10250150304273112333327, 11608324240399900717, 13087175017361782, 14429079401721, 15838726017, 17234739, 18551, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (863, [5870967754641878262876793754372910, 6802975381972048972047269703792, 7757098497117501678503158157, 8804879111370603494328215, 9971550522503514716113, 11241883339913770818, 12394579206079129, 13605465648824, 14804641620, 15936105, 17007, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (877, [5870967754641878262876793754372910, 6694376003012403948548225489592, 7598610673112830815605250271, 8605448100920533200005945, 9701745322345584216466, 10696521854846289103, 11741516854935553, 12776405718101, 13752858684, 14677543, 15597, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (881, [5870967754641878262876793754372910, 6663981560319952625285804488505, 7546977984507307616405214596, 8508430647697077357841279, 9380849666700195543375, 10297310281778480289, 11204907814775277, 12061257066496, 12872206047, 13679283, 14444, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (883, [5870967754641878262876793754372910, 6648887604350938010052994059312, 7495927400621125152258166921, 8264528556362872273713524, 9071930358246841134702, 9871523784817019733, 10625967475583444, 11340413527837, 12051449020, 12725922, 13353, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (887, [5870967754641878262876793754372910, 6618903894748453509443961391626, 7297578715268416217689042328, 8010514506331960721941868, 8716555501993428424311, 9382729280940181296, 10013585145080236, 10641429484676, 11236989952, 11791175, 12193, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (907, [5870967754641878262876793754372910, 6472952320443085185090180545063, 7105326367116449160362437480, 7731584730268171012363914, 8322480872193940809864, 8882050023686169487, 9438947952907725, 9967210087547, 10458772389, 10815690, 11138, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (911, [5870967754641878262876793754372910, 6444531014974619388448730795140, 7012547350353231108214070506, 7548490151079904314546900, 8056019371483355725236, 8561125793287306828, 9040259549405815, 9486106557613, 9809830979, 10102812, 10340, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (919, [5870967754641878262876793754372910, 6388430636171793539583018231091, 6876674527633792830552226298, 7339033647421337065690743, 7799185597684736520393, 8235676449508697487, 8641843073986041, 8936756022736, 9203662227, 9420329, 9583, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (929, [5870967754641878262876793754372910, 6319663890895455611277495968108, 6744571921980208763369792922, 7167451564272272862242075, 7568586657098492990751, 7941853784993172078, 8212878784894697, 8458165586915, 8657283098, 8807002, 8886, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (937, [5870967754641878262876793754372910, 6265707315519613941170537624730, 6658562503208941489022888017, 7031217004444499988408540, 7377982166258656860869, 7629764391167173589, 7857635830244257, 8042615998202, 8181704982, 8256009, 8280, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (941, [5870967754641878262876793754372910, 6239073065506778175214446072659, 6588250333164496489138802611, 6913169289784361478634630, 7149089234523641653189, 7362604772938868849, 7535931190316140, 7666257568988, 7735880493, 7759157, 7689, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowPart14_160 : List (ℕ × List ℕ) := [
  (947, [5870967754641878262876793754372910, 6199543563507791196279613256993, 6505292301687084151395187048, 6727292969686746795651692, 6928211091335475587694, 7091311250087487807, 7213948372418604, 7279463544317, 7301367647, 7236241, 7143, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (953, [5870967754641878262876793754372910, 6160511809697668691371242134703, 6370746442293349215482153189, 6561015903494695381547016, 6715471753832850953476, 6831609108680418060, 6893651976468635, 6914395161954, 6852720675, 6764778, 6638, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (967, [5870967754641878262876793754372910, 6071321359505561802354491990044, 6252648156030444698614306889, 6399844581402706958663568, 6510523480572438411661, 6569650333574609900, 6589418589342637, 6530642804105, 6446833962, 6326628, 6196, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (971, [5870967754641878262876793754372910, 6046310766881440023560034762484, 6188649710216417629027671200, 6295676205713547944076979, 6352851872566647774043, 6371967775894330766, 6315131591570198, 6234088441826, 6117849305, 5992016, 5811, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (977, [5870967754641878262876793754372910, 6009178868620141517785868735284, 6113101595747855053698747441, 6168619168262214988596112, 6187180710393395174118, 6131992775414663205, 6053299877013487, 5940431675184, 5818248457, 5643305, 5463, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (983, [5870967754641878262876793754372910, 5972500259045654387463676250633, 6026740927392184043858401867, 6044875554054347085113743, 5990956941580125951549, 5914073979842177642, 5803801746655718, 5684428743051, 5513509935, 5337376, 5137, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (991, [5870967754641878262876793754372910, 5924286331626516915112809035694, 5942112669635423184666809464, 5889110673573263810373448, 5813534722184860622283, 5705137116962571758, 5587793454419756, 5419780266168, 5246641109, 5049702, 4813, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (997, [5870967754641878262876793754372910, 5888633655608704376004808178909, 5836108677511104436080087392, 5761212909685196876683205, 5653790882909908613035, 5537503313329979052, 5371002243773015, 5199421339567, 5004255379, 4770500, 4539, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1009, [5870967754641878262876793754372910, 5818600351478571122771847130201, 5743929270956141286053156100, 5636829510261178887196424, 5520890803389989115765, 5354889237041696523, 5183823075548592, 4989242613617, 4756189336, 4525394, 4265, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1013, [5870967754641878262876793754372910, 5795624634394746557627634505797, 5687560975853529497181191860, 5570578820620499017807239, 5403083240175071792247, 5230477483228530292, 5034145797140067, 4798995040171, 4566122778, 4303602, 4048, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1019, [5870967754641878262876793754372910, 5761499268539625380644547354634, 5642996345288565505038733941, 5473323322297347725546783, 5298473690510501186395, 5099589692502888533, 4861381975693888, 4625482374589, 4359549834, 4101175, 3836, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1021, [5870967754641878262876793754372910, 5750213275849048249634469886751, 5577316465420997332332172538, 5399144690630200708937243, 5196481896660443415724, 4953748233232071892, 4713366539707014, 4442381281533, 4179098101, 3909352, 3596, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1031, [5870967754641878262876793754372910, 5694440111194838276311148161370, 5512526729133434923824925616, 5305608016490312727454211, 5057776946129945402720, 4812347237040861467, 4535671288445675, 4266859161284, 3991449168, 3671986, 3365, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1033, [5870967754641878262876793754372910, 5683415057736571406463498310138, 5470081865001512422005291925, 5214568031459973710205235, 4961530001389128173363, 4676277098387491209, 4399131795284563, 4115184092876, 3785817932, 3470043, 3174, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1039, [5870967754641878262876793754372910, 5650594566546562331931466558587, 5386648776498152842642008158, 5125260491434969403084689, 4830594242634278419495, 4544303144528954298, 4250985167941023, 3910749924508, 3584555384, 3279556, 2989, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1049, [5870967754641878262876793754372910, 5596728078781580803505046476999, 5325145650600933209804991890, 5018987418097015277855788, 4721530967165583516327, 4416773589490723588, 4063269171564603, 3724353044513, 3407459327, 3106161, 2816, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1051, [5870967754641878262876793754372910, 5586077787480378937085436493218, 5264917801583769026470722425, 4952885984556697108627208, 4633195495375769044553, 4262369360971268670, 3906846343695021, 3574424834121, 3258363568, 2954092, 2663, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1061, [5870967754641878262876793754372910, 5533428609464541246820729268965, 5205483169769088661167195925, 4869488465639933265825253, 4479750198380803372424, 4106095507223467802, 3756720500661910, 3424540109992, 3104750779, 2799594, 2506, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1063, [5870967754641878262876793754372910, 5523017643125003069498394877114, 5166527262043969195040593898, 4753014960482032378142220, 4356567333164099338352, 3985880451202286677, 3633437056702175, 3294140577245, 2970370222, 2659239, 2367, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1069, [5870967754641878262876793754372910, 5492018479552739254328151313725, 5052454902992400417965180601, 4631031075153437596668359, 4236990919628030738031, 3862343591274412705, 3501671433612341, 3157503546990, 2826771304, 2517160, 2229, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1087, [5870967754641878262876793754372910, 5401074291298876046804778062900, 4950572219339024790838476684, 4529343293082364858955605, 4128845299072347182274, 3743286762531593093, 3375371291732725, 3021818524380, 2690844634, 2383387, 2070, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1091, [5870967754641878262876793754372910, 5381272002421519947641424156162, 4923396159580530601684743052, 4488054840091641387132856, 4068952710871841692776, 3669028594113473122, 3284716736001318, 2924948117543, 2590742353, 2250862, 1952, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1093, [5870967754641878262876793754372910, 5371425210102358886438054670057, 4896467830539980753361945916, 4439227407561179286819533, 4002910196177799176573, 3583625958977438833, 3191118396239927, 2826499908095, 2455690623, 2129827, 1831, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1097, [5870967754641878262876793754372910, 5351839338780198963424606886392, 4852075556464368960493750576, 4375180844422334499994364, 3916903173162340644578, 3487892407090241001, 3089364399548486, 2684069851910, 2327900999, 2001634, 1709, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1103, [5870967754641878262876793754372910, 5322726885441412749661644382931, 4799573386331300946493818199, 4296842780959087687102791, 3826217970577994378542, 3389032746304689440, 2944424627545342, 2553707395963, 2195793117, 1875143, 1587, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1109, [5870967754641878262876793754372910, 5293929445123424943982681473735, 4739417587397873718874379117, 4220318421547527799531949, 3738103119174072453084, 3247700364182512991, 2816739257747192, 2421959808896, 2068283355, 1751298, 1475, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1117, [5870967754641878262876793754372910, 5256014104424241954231686440799, 4680333129496208329680931826, 4145556359164046350470267, 3601699703878406907445, 3123763836841636519, 2685953428066755, 2293726240876, 1942189873, 1636217, 1371, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1123, [5870967754641878262876793754372910, 5227932105647264704253600849842, 4630586453186239773475288618, 4023098569232180515617105, 3489244205752107992729, 3000209979150565771, 2562092211059407, 2169426088958, 1827654666, 1531982, 1275, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1129, [5870967754641878262876793754372910, 5200148586928147265612749118133, 4517939693247738719038009659, 3918421243059617275835220, 3369235806586085361853, 2877229553019714228, 2436265497899842, 2052456190311, 1720415918, 1432486, 1180, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1151, [5870967754641878262876793754372910, 5100753913676697013793912905623, 4423897583414307904417964358, 3803867225635690373532213, 3248392165359257364246, 2750543747128922408, 2317223038861771, 1942349571552, 1617276912, 1333286, 1095, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1153, [5870967754641878262876793754372910, 5091906118509868397985076976906, 4378251176706679619935577796, 3738899382328505226247291, 3165875852945389691996, 2667123717729898645, 2235644356856578, 1861485725942, 1534613129, 1260980, 1031, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1163, [5870967754641878262876793754372910, 5048123606742801601785721198944, 4310950987824766525863126557, 3650254858446034314871402, 3075193646542573138055, 2577697943455635488, 2146293042011353, 1769408938179, 1453910384, 1188806, 967, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowPart14_192 : List (ℕ × List ℕ) := [
  (1171, [5870967754641878262876793754372910, 5013635998840203469578816186484, 4245246400372737908195441309, 3576450210929012559558080, 2997862708238904073393, 2496138807859204057, 2057822595102394, 1690897777405, 1382581992, 1124965, 913, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1181, [5870967754641878262876793754372910, 4971183534836476090496861773389, 4188023196997873707242512024, 3510497231347756669943430, 2922978544003127951659, 2409710258864903505, 1980041297341744, 1619003513770, 1317334022, 1070133, 865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1187, [5870967754641878262876793754372910, 4946055395654488848253406701240, 4145897230221700627203190864, 3452037660467694110910233, 2845867815719451039497, 2338428772160600689, 1912043149763369, 1555771480686, 1263827360, 1021687, 818, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1193, [5870967754641878262876793754372910, 4921180012273158644490187556054, 4097568702975152909650447590, 3378045097258988383883303, 2775714952554633018803, 2269595218769119393, 1846700747574547, 1500163076827, 1212742988, 970971, 771, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1201, [5870967754641878262876793754372910, 4888399462649357421212983975331, 4030007801029973141972781513, 3311427938397677191432030, 2707627095991559436984, 2203113991856435668, 1789694550655106, 1446802385331, 1158368603, 920070, 720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1213, [5870967754641878262876793754372910, 4840039369036997743509310597174, 3977024954015610306909869019, 3251860142285862883818372, 2645939904219579238257, 2149423155336782484, 1737609664783170, 1391200692380, 1105004521, 865312, 676, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1217, [5870967754641878262876793754372910, 4824131269220935302281671121095, 3944506352592751678071685299, 3209525103818349616006253, 2607250287423517153538, 2107720523381986381, 1687526439857475, 1340370484398, 1049624498, 820660, 639, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1223, [5870967754641878262876793754372910, 4800464231105378792213241009299, 3905992051346931482679610259, 3173023599794420375856710, 2565095876955877425914, 2053719677306547178, 1631230879512745, 1277393014497, 998743560, 778443, 603, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1229, [5870967754641878262876793754372910, 4777028278797297203317163347740, 3880607862548576119672756578, 3137112257517038091893901, 2511699165345907199274, 1994995365644088323, 1562251656729904, 1221463375082, 952036925, 738585, 572, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1231, [5870967754641878262876793754372910, 4769267063072200051077817834584, 3855510964488439814937605363, 3086878274210119947908411, 2451849304376584549569, 1920007286121052897, 1501178487975803, 1170053381119, 907721785, 703115, 542, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1237, [5870967754641878262876793754372910, 4746133997285269412188192202403, 3799947155552657655875253965, 3018226493687575580520455, 2363528969215016116304, 1847950718698214320, 1440335712157610, 1117405517577, 865534870, 667336, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1249, [5870967754641878262876793754372910, 4700534631418637520317689154822, 3733546172691530993103803935, 2923685334918974935868288, 2285915039029691114830, 1781695275938964236, 1382230625243571, 1070666634580, 825494706, 634507, 486, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1259, [5870967754641878262876793754372910, 4663199169691722210386651115466, 3651682983313799694899491868, 2855107883748084202423371, 2225337399647766330805, 1726406050929221358, 1337262626591186, 1031042888659, 792500298, 608212, 465, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1277, [5870967754641878262876793754372910, 4597468875992073815878460261842, 3594580825638838010851024442, 2801699786156537810484040, 2173545218119889690057, 1683613646878303400, 1298082996822130, 997757876112, 765738968, 585875, 444, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1279, [5870967754641878262876793754372910, 4590279714340796139856758212957, 3577770626921898783988120197, 2775617243539099134203351, 2149974627063593442450, 1657651986941860788, 1274136807795434, 977848662928, 748162710, 567219, 429, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1283, [5870967754641878262876793754372910, 4575968631833108544720805732169, 3550014454486507792646086681, 2749817548014336012893947, 2120136891298639948260, 1629620977170361220, 1250668439885158, 956900107027, 725473924, 549185, 413, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1289, [5870967754641878262876793754372910, 4554668545106189497964929212081, 3528015914102393104542935098, 2720135631536155053618299, 2090803713709573446286, 1604607608372658055, 1227702837316494, 930783045728, 704604879, 530975, 390, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1291, [5870967754641878262876793754372910, 4547612513277984711755843341884, 3506254829050103864113988698, 2695045986971640172262866, 2068339207192356233509, 1582508957300961158, 1199779345944625, 908235689587, 684427799, 502885, 367, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1297, [5870967754641878262876793754372910, 4526574984303684088571159409693, 3479304369180387462391360038, 2670225916485331897460752, 2043019063875540854981, 1548915135614511641, 1172532275257011, 883596288814, 649225781, 474927, 345, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1301, [5870967754641878262876793754372910, 4512657766826962538721593969541, 3463283013681475471006595525, 2649795725846576488910937, 2008942930892021598871, 1520774361008343375, 1146024386592572, 842045838789, 615980862, 448638, 324, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1303, [5870967754641878262876793754372910, 4505731200799599587779580778490, 3447384239326396012073129899, 2613634753090520100131258, 1978527443671854731363, 1490977726956936496, 1095501636265199, 801391101876, 583678879, 422649, 302, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1307, [5870967754641878262876793754372910, 4491941663842294003731288258892, 3405566083276947690471029764, 2578021259104426714966714, 1942743978224888255438, 1427438632053554926, 1044212605745102, 760533580295, 550712223, 393647, 279, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1319, [5870967754641878262876793754372910, 4451074870842970631445635901723, 3369473785649485716461495762, 2539166379539928949857947, 1865662292093996289388, 1364785875708848785, 994017389445629, 719780875775, 514496694, 365150, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1321, [5870967754641878262876793754372910, 4444335923271671660012712910199, 3349160454613166284862632185, 2460808563271981105703623, 1800152570059971547698, 1311108936678784812, 949390975147563, 678621140205, 481633172, 338463, 237, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1327, [5870967754641878262876793754372910, 4424240960543992662303537117085, 3250728112082287040634487227, 2378001545049222414509500, 1731974905352674737443, 1254145478169931019, 896458526211530, 636237421015, 447109923, 313321, 219, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1361, [5870967754641878262876793754372910, 4313716204733194902921964551339, 3155608050280318144054107206, 2298330699402999376587113, 1664251049531498462409, 1189600464282700830, 844287057688219, 593314868368, 415777763, 290957, 203, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1367, [5870967754641878262876793754372910, 4294782556431512994057639908100, 3128028081887482151535061841, 2265045678412369407338929, 1619046231888755830835, 1149074685513666310, 807501535849378, 565873535984, 395992677, 276338, 192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1373, [5870967754641878262876793754372910, 4276014387940188101148429537052, 3096317442389708979832316826, 2213236198991929220752192, 1570785095097181845814, 1103854599506101086, 773549123690330, 541321989986, 377754354, 262511, 181, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1381, [5870967754641878262876793754372910, 4251243848401070429309771002442, 3038773301215918820092759830, 2156687935568430674302881, 1515592365121876791498, 1062082946826823259, 743235092251100, 518656728716, 360428581, 249086, 171, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1399, [5870967754641878262876793754372910, 4196545928979183890548101325498, 2978386039020002761212279152, 2093033056233311849059929, 1466736549567842921555, 1026407662398770413, 716264942357830, 497751870992, 343988853, 237070, 163, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1409, [5870967754641878262876793754372910, 4166762068588983862935978533976, 2928153245670403276834840853, 2051964432845412247256370, 1435944319695879809136, 1002054654358604193, 696354867518140, 481240406024, 331661203, 228259, 156, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1423, [5870967754641878262876793754372910, 4125767923149598217060290762032, 2891217885879185856384226182, 2023245546451494651073636, 1411895007991273308495, 981164008333059978, 678067732089191, 467310635485, 321617780, 220437, 149, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowPart14_224 : List (ℕ × List ℕ) := [
  (1427, [5870967754641878262876793754372910, 4114203051606081473634753857304, 2879078412600476888477784364, 2009126596371581917988684, 1396196383857944348845, 964890382762919384, 664983034295602, 457662102061, 313682043, 213244, 143, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1429, [5870967754641878262876793754372910, 4108444894780880519857798288574, 2867023653022247396969852259, 1992372239765286585802538, 1376898576202685961162, 948930789939824921, 653083819641999, 447624276656, 304299304, 205468, 138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1433, [5870967754641878262876793754372910, 4096976800168791530269918879534, 2847099930624594531111826879, 1967588065393638238501608, 1356022098824009812888, 933256778268416939, 639655091342300, 434843705875, 293614926, 197987, 133, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1439, [5870967754641878262876793754372910, 4079894200585043963083247918257, 2819553697709083595772804366, 1943179667614806061869610, 1337356963258641474101, 916625745893517117, 623131030519046, 420750189411, 283715569, 190797, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1447, [5870967754641878262876793754372910, 4057337771003371294317065483326, 2796235541697705923030369044, 1924456670129185081232187, 1319024448340771131756, 896685552916907635, 605459522563745, 408266704358, 274557299, 184390, 123, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1451, [5870967754641878262876793754372910, 4046152828836580470624944007148, 2784688801676930812542975916, 1908628376749095827651114, 1297503995070765348505, 876099929149740275, 590761921206837, 397284412378, 266812902, 178709, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1453, [5870967754641878262876793754372910, 4040583451233226608999858055315, 2769419774662938045921767001, 1882678296847680520681010, 1271220997196273140230, 857195547671121470, 576459682361211, 387145522069, 259307114, 172986, 114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1459, [5870967754641878262876793754372910, 4023966932585248980724327453305, 2735531565319679796549508805, 1847084108926184872754563, 1245505130766139496125, 837595918470840279, 562522443566716, 376773237486, 251349724, 166346, 109, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1471, [5870967754641878262876793754372910, 3991140553801412823165733347636, 2694895714923303729348908404, 1817191985787797524847544, 1222052445048955968290, 820720245163838796, 549712153492189, 366719248493, 242699701, 159356, 104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1481, [5870967754641878262876793754372910, 3964191596652179785872244263587, 2673089411093850159050737871, 1797639146667014229354901, 1207279480636006869949, 808626577787010629, 539444014534363, 357011260446, 234413171, 153111, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1483, [5870967754641878262876793754372910, 3958845417829992085554142787844, 2662303576213848073674608465, 1787980910821926174395304, 1197575961702562742394, 798916585525392089, 528733676720974, 347165907236, 226757614, 146958, 94, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1487, [5870967754641878262876793754372910, 3948196203525136693259444353983, 2651575690748916516628236638, 1776005151204900546971357, 1184793296334156468960, 784112042577204810, 514847040431519, 336281541758, 217940078, 140697, 90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1489, [5870967754641878262876793754372910, 3942893052143638860226187880707, 2640919659841687113346408493, 1761787631648890669343834, 1165974607312303553503, 765577549121670094, 500050652594167, 324076897339, 209216847, 134717, 86, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1493, [5870967754641878262876793754372910, 3932329373504272111772802246733, 2623301783525198206652970144, 1736136190288019991166757, 1139944970642166770299, 744575421712715068, 482550500137858, 311523886467, 200594904, 128668, 82, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1499, [5870967754641878262876793754372910, 3916589562803120922532884425865, 2592051332100013846811968514, 1701937841168754988057760, 1111651104617083597686, 720447896705822163, 465105162495688, 299488192205, 192102753, 122592, 78, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1511, [5870967754641878262876793754372910, 3885484946817920756371140803688, 2551204823911963727098582274, 1666365005821008312931797, 1079951397162027422509, 697192638581037716, 448932800116572, 287962027015, 183766449, 116974, 74, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1523, [5870967754641878262876793754372910, 3854870488930977191645957816397, 2517877523795543560839946320, 1631806561111823435411501, 1053458076895947989290, 678337460976141654, 435110622819847, 277671105819, 176747998, 111936, 70, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1531, [5870967754641878262876793754372910, 3834727468740612843159238245834, 2485241392573307092131716296, 1604416651112528787689939, 1033107953066663739658, 662673478554627158, 422893094163769, 269187201886, 170479545, 107693, 67, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1543, [5870967754641878262876793754372910, 3804904572029733158053657650274, 2456361892853281573953297385, 1581688276145062185417448, 1014553095667134179228, 647449327164731448, 412125606088307, 261004183716, 164879459, 103243, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1549, [5870967754641878262876793754372910, 3790166400672613468609937865960, 2440545010091830952099122901, 1565455426614388038549790, 999014311815180624473, 635909810194258831, 402729455474514, 254409005353, 159304323, 99503, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1553, [5870967754641878262876793754372910, 3780404220632246144801541374354, 2424890455825687071713624999, 1547473169001714787309269, 985024295990906930177, 623827926530023388, 394079549292497, 246762397803, 154130167, 95911, 59, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1559, [5870967754641878262876793754372910, 3765854877897292022371259624357, 2403225831459663064691295229, 1529742731673878462566069, 968804769901126322081, 612005540051248466, 383222003789134, 239364149774, 148950933, 92573, 57, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1567, [5870967754641878262876793754372910, 3746629071245614717853729262522, 2384868918679576523140502394, 1510366636275855936124447, 954116636939896358890, 597443103907261339, 373168709498601, 232214504977, 144322252, 89474, 55, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1571, [5870967754641878262876793754372910, 3737089595570896411761167252942, 2366744519044266251907009026, 1495100770084817594382191, 936193343822678518711, 584755367784308881, 363880129299507, 226152970353, 140206429, 86600, 53, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1579, [5870967754641878262876793754372910, 3718155639418542281745911180730, 2348803309803248440774422729, 1470759743145427952895693, 918650682789149252277, 571655683129526603, 355286316426057, 220264300326, 136049598, 83929, 51, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1583, [5870967754641878262876793754372910, 3708760426179329287982813489812, 2322329634426630737622300244, 1450549428124066669345596, 902644323661522507371, 560997093636744877, 347797330214968, 214822316377, 132524562, 81453, 49, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1597, [5870967754641878262876793754372910, 3676247811297356457656101286395, 2296219744720397537574079504, 1428885964356190129168686, 888058399226967140564, 550563173730295809, 340063726825383, 209786382989, 128940616, 78766, 47, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1601, [5870967754641878262876793754372910, 3667062932318474867505804968377, 2281930885076835636282392637, 1418229263565466523481909, 879249388447282407614, 543081771740137373, 335028853633644, 205918164495, 125789959, 75914, 45, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1607, [5870967754641878262876793754372910, 3653371347008013853688110612553, 2270585050968311904094537360, 1407678270904099134590537, 869473916555959934892, 536381194667464487, 329674981356769, 201389725935, 121538760, 73084, 43, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1609, [5870967754641878262876793754372910, 3648830176906077229879921537832, 2262138981342887309286994133, 1397244583905427615371830, 861964579830615432061, 529787695040329091, 323633289578698, 195312787917, 117446054, 70453, 42, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1613, [5870967754641878262876793754372910, 3639781620980705680642773561297, 2248166535503833033133275825, 1386901008947460230187091, 852428401319889508412, 520725962932125539, 314258275758675, 188970700997, 113359748, 67920, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1619, [5870967754641878262876793754372910, 3626292621767682682443973906345, 2237071327432253351291779090, 1374967011328981777069317, 839930978209518495460, 506898598798743811, 304809740708805, 182849274570, 109556186, 64711, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowPart14_256 : List (ℕ × List ℕ) := [
  (1621, [5870967754641878262876793754372910, 3621818479112818175741390348163, 2226071591341621497075224553, 1359848253721210444151022, 820668831455166230628, 493486970207556362, 296032975529427, 177371465266, 104767551, 61736, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1627, [5870967754641878262876793754372910, 3608462049564768446758939000843, 2204314019282082129968808186, 1330304175788824459848405, 799942378706448863408, 479869453333202677, 287519145196646, 169828201533, 100075545, 58902, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1637, [5870967754641878262876793754372910, 3586418909371947625459250918981, 2164404894008417396173356016, 1301506250155392300765698, 780747600573120756308, 467793649234943532, 276310483895418, 162822913314, 95834557, 56076, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1657, [5870967754641878262876793754372910, 3543130811491779277535783798655, 2130565731504377196353447864, 1278083822138198678076453, 765778203797602563257, 452320262136800096, 266541109096523, 156881170745, 91797057, 53339, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1663, [5870967754641878262876793754372910, 3530347417102753014357663111468, 2117784893282995209572683330, 1268894483692627447317365, 749494674360677759785, 441658617772939163, 259952099925214, 152107723771, 88383337, 51296, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1667, [5870967754641878262876793754372910, 3521876277529621033519372378148, 2110171526380839444888779136, 1246409643461807114523791, 734478281356397828240, 432300342175631446, 252955144631732, 146981490198, 85305565, 49224, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1669, [5870967754641878262876793754372910, 3517655934476859354629594819875, 2077764875650832459911160555, 1224375295021115179676582, 720644670406777621940, 421676226101098667, 245018144161010, 142204378503, 82056767, 47131, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1693, [5870967754641878262876793754372910, 3467789577461239375591726966552, 2043482367390241234880216244, 1202755954908911851018373, 703777621362733675259, 408935282604726133, 237339107721837, 136952745367, 78663265, 45027, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1697, [5870967754641878262876793754372910, 3459615647991678410652206101575, 2036265831660787763774106004, 1191495512967108112214222, 692327433449801343529, 401815109373071006, 231860997907138, 133176908619, 76231773, 43486, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1699, [5870967754641878262876793754372910, 3455543116328356835124657889566, 2021967885505182466427535336, 1174879654564312879969515, 681880240606101497370, 393468113448414020, 226001213927865, 129365319935, 73796531, 41953, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1709, [5870967754641878262876793754372910, 3435323437473305010460382536204, 1996120533104767583068206005, 1158514528789766444032621, 668502324748855420676, 383976062463443664, 219791678570946, 125380307228, 71279310, 40112, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1721, [5870967754641878262876793754372910, 3411369991076047799463564064133, 1979901329701710852851749311, 1142470472995793913936381, 656215090750025223398, 375623978677747695, 214274945052907, 121816341701, 68551683, 38447, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1723, [5870967754641878262876793754372910, 3407410188416644377757860565509, 1966191684025761325884512732, 1129346171180793409468416, 646448867304403783324, 368767180436054639, 209645924068251, 117977447421, 66167945, 37027, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1733, [5870967754641878262876793754372910, 3387748271576386764499015438184, 1945863452944507044514081239, 1113831398365487718668621, 635385851891322144134, 361219927169597580, 203275141907483, 114007370671, 63798192, 35661, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1741, [5870967754641878262876793754372910, 3372181363952830708142902788267, 1930269813367390216452720542, 1101123681327661275785921, 625994133784912607041, 352275820925668321, 197574773373902, 110562268256, 61801156, 34314, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1747, [5870967754641878262876793754372910, 3360599745072626366844186465010, 1917056329191458281143289483, 1089855786919532848859175, 613312204231588547472, 343977680443964412, 192488909034115, 107595812763, 59742261, 32988, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18]),
  (1753, [5870967754641878262876793754372910, 3349097407097477617157326728107, 1903978059748423886956979379, 1071456420792585192434991, 600929007735605828623, 336278124082599792, 187969884898043, 104369730648, 57630994, 31613, 31613, 31613, 31613, 31613, 31613, 31613, 31613, 31613, 31613, 31613, 31613, 31613, 31613, 31613, 31613]),
  (1759, [5870967754641878262876793754372910, 3337673538738987073835584851832, 1878263105649401842338539590, 1053428550560517017576298, 589495551516797435689, 329511208226270226, 182960137826912, 101027132980, 55418065, 55418065, 55418065, 55418065, 55418065, 55418065, 55418065, 55418065, 55418065, 55418065, 55418065, 55418065, 55418065, 55418065, 55418065, 55418065, 55418065]),
  (1777, [5870967754641878262876793754372910, 3303864802837297840673491139208, 1852980820435949433916708434, 1036922675118046689377005, 579610215270009328885, 321826882437539882, 177706726911949, 97480376803, 97480376803, 97480376803, 97480376803, 97480376803, 97480376803, 97480376803, 97480376803, 97480376803, 97480376803, 97480376803, 97480376803, 97480376803, 97480376803, 97480376803, 97480376803, 97480376803, 97480376803]),
  (1783, [5870967754641878262876793754372910, 3292746917914682144069990888599, 1842611593684768967022938381, 1029967352534806577430373, 571886370091508371699, 315784853722533612, 173222629579009, 173222629579009, 173222629579009, 173222629579009, 173222629579009, 173222629579009, 173222629579009, 173222629579009, 173222629579009, 173222629579009, 173222629579009, 173222629579009, 173222629579009, 173222629579009, 173222629579009, 173222629579009, 173222629579009, 173222629579009, 173222629579009]),
  (1787, [5870967754641878262876793754372910, 3285376471539943068201899135071, 1836431789569560127558356140, 1019673397873159426739786, 563044394187277430557, 308855948539373247, 308855948539373247, 308855948539373247, 308855948539373247, 308855948539373247, 308855948539373247, 308855948539373247, 308855948539373247, 308855948539373247, 308855948539373247, 308855948539373247, 308855948539373247, 308855948539373247, 308855948539373247, 308855948539373247, 308855948539373247, 308855948539373247, 308855948539373247, 308855948539373247, 308855948539373247]),
  (1789, [5870967754641878262876793754372910, 3281703607960803947946782422790, 1822156361999335895583999124, 1006160332412664768406404, 551925580039859993640, 551925580039859993640, 551925580039859993640, 551925580039859993640, 551925580039859993640, 551925580039859993640, 551925580039859993640, 551925580039859993640, 551925580039859993640, 551925580039859993640, 551925580039859993640, 551925580039859993640, 551925580039859993640, 551925580039859993640, 551925580039859993640, 551925580039859993640, 551925580039859993640, 551925580039859993640, 551925580039859993640, 551925580039859993640, 551925580039859993640]),
  (1801, [5870967754641878262876793754372910, 3259837731616811917199774433299, 1800020834686257270679058218, 987394862691309528622632, 987394862691309528622632, 987394862691309528622632, 987394862691309528622632, 987394862691309528622632, 987394862691309528622632, 987394862691309528622632, 987394862691309528622632, 987394862691309528622632, 987394862691309528622632, 987394862691309528622632, 987394862691309528622632, 987394862691309528622632, 987394862691309528622632, 987394862691309528622632, 987394862691309528622632, 987394862691309528622632, 987394862691309528622632, 987394862691309528622632, 987394862691309528622632, 987394862691309528622632, 987394862691309528622632]),
  (1811, [5870967754641878262876793754372910, 3241837523269949344492983851117, 1778298147707048461049360313, 1778298147707048461049360313, 1778298147707048461049360313, 1778298147707048461049360313, 1778298147707048461049360313, 1778298147707048461049360313, 1778298147707048461049360313, 1778298147707048461049360313, 1778298147707048461049360313, 1778298147707048461049360313, 1778298147707048461049360313, 1778298147707048461049360313, 1778298147707048461049360313, 1778298147707048461049360313, 1778298147707048461049360313, 1778298147707048461049360313, 1778298147707048461049360313, 1778298147707048461049360313, 1778298147707048461049360313, 1778298147707048461049360313, 1778298147707048461049360313, 1778298147707048461049360313, 1778298147707048461049360313]),
  (1823, [5870967754641878262876793754372910, 3220497945497464762960391527357, 3220497945497464762960391527357, 3220497945497464762960391527357, 3220497945497464762960391527357, 3220497945497464762960391527357, 3220497945497464762960391527357, 3220497945497464762960391527357, 3220497945497464762960391527357, 3220497945497464762960391527357, 3220497945497464762960391527357, 3220497945497464762960391527357, 3220497945497464762960391527357, 3220497945497464762960391527357, 3220497945497464762960391527357, 3220497945497464762960391527357, 3220497945497464762960391527357, 3220497945497464762960391527357, 3220497945497464762960391527357, 3220497945497464762960391527357, 3220497945497464762960391527357, 3220497945497464762960391527357, 3220497945497464762960391527357, 3220497945497464762960391527357, 3220497945497464762960391527357])]

private def rows14 : List (ℕ × List ℕ) := rowPart14_0 ++ rowPart14_32 ++ rowPart14_64 ++ rowPart14_96 ++ rowPart14_128 ++ rowPart14_160 ++ rowPart14_192 ++ rowPart14_224 ++ rowPart14_256

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def rowsOk14 : rows14 = prepare cap14 primeList14 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_0 : fastCached wheel cap14 (rows14.drop 21) 2 40729680599249024150621323470 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_1 : fastCached wheel cap14 (rows14.drop 22) 2 44077325580009217916425815810 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_2 : fastCached wheel cap14 (rows14.drop 23) 2 46309088900516013760295477370 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_3 : fastCached wheel cap14 (rows14.drop 24) 2 49656733881276207526099969710 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_4 : fastCached wheel cap14 (rows14.drop 25) 2 54120260522289799213839292830 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_5 : fastCached wheel cap14 (rows14.drop 26) 2 56352023842796595057708954390 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_6 : fastCached wheel cap14 (rows14.drop 26) 3 557940830126698960967415390 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_7 : fastCached wheel cap14 (rows14.drop 22) 2 45318940385079900111254712030 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_8 : fastCached wheel cap14 (rows14.drop 23) 2 47613570277995338091571406310 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_9 : fastCached wheel cap14 (rows14.drop 24) 2 51055515117368495062046447730 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_10 : fastCached wheel cap14 (rows14.drop 25) 2 55644774903199371022679836290 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_11 : fastCached wheel cap14 (rows14.drop 26) 2 57939404796114809002996530570 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_12 : fastCached wheel cap14 (rows14.drop 26) 3 573657473228859495079173570 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_13 : fastCached wheel cap14 (rows14.drop 23) 2 51527014410433311085399193130 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_14 : fastCached wheel cap14 (rows14.drop 24) 2 55251858825645357669885881790 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_15 : fastCached wheel cap14 (rows14.drop 25) 2 60218318045928086449201466670 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_16 : fastCached wheel cap14 (rows14.drop 25) 3 620807402535341097414448110 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_17 : fastCached wheel cap14 (rows14.drop 24) 2 58049421297829932741778837830 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_18 : fastCached wheel cap14 (rows14.drop 24) 3 652240688739662165637964470 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_19 : fastCached wheel cap14 (rows14.drop 24) 3 699390618046143767973239010 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_20 : fastCached wheel cap14 (rows14.drop 25) 3 762257190454785904420271730 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_21 : fastCached wheel cap14 (rows14.drop 26) 3 793690476659106972643788090 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_22 : fastCached wheel cap14 (rows14.drop 26) 4 7858321551080267055879090 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_23 : fastCached wheel cap14 (rows14.drop 22) 2 48024548766278700117896784390 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_24 : fastCached wheel cap14 (rows14.drop 23) 2 50456171488621925440321938030 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_25 : fastCached wheel cap14 (rows14.drop 24) 2 54103605572136763423959668490 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_26 : fastCached wheel cap14 (rows14.drop 25) 2 58966851016823214068809975770 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_27 : fastCached wheel cap14 (rows14.drop 25) 3 607905680585806330606288410 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_28 : fastCached wheel cap14 (rows14.drop 23) 2 54603254076727837120348398690 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_29 : fastCached wheel cap14 (rows14.drop 24) 2 58550477262997319321819367270 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_30 : fastCached wheel cap14 (rows14.drop 24) 3 657870531044913700245161430 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_31 : fastCached wheel cap14 (rows14.drop 24) 2 61515058390237689920392499790 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_32 : fastCached wheel cap14 (rows14.drop 24) 3 691180431350985280004410110 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_33 : fastCached wheel cap14 (rows14.drop 24) 3 741145281810092649643283130 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_34 : fastCached wheel cap14 (rows14.drop 25) 3 807765082422235809161780490 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_35 : fastCached wheel cap14 (rows14.drop 26) 3 841074982728307388921029170 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_36 : fastCached wheel cap14 (rows14.drop 26) 4 8327475076517894939812170 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_37 : fastCached wheel cap14 (rows14.drop 23) 2 56141373909875100137823001470 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_38 : fastCached wheel cap14 (rows14.drop 24) 2 60199786481673300147786110010 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_39 : fastCached wheel cap14 (rows14.drop 24) 3 676402095299700001660518090 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_40 : fastCached wheel cap14 (rows14.drop 23) 3 710650302656646837187632930 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_41 : fastCached wheel cap14 (rows14.drop 24) 3 762022613692067090478305190 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_42 : fastCached wheel cap14 (rows14.drop 25) 3 830519028405960761532534870 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_43 : fastCached wheel cap14 (rows14.drop 25) 4 8562051839236708881778710 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_44 : fastCached wheel cap14 (rows14.drop 23) 3 769059916573631508737301390 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_45 : fastCached wheel cap14 (rows14.drop 24) 3 824654609337990412983371370 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_46 : fastCached wheel cap14 (rows14.drop 25) 3 898780866357135618644798010 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_47 : fastCached wheel cap14 (rows14.drop 25) 4 9265782127393150707678330 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_48 : fastCached wheel cap14 (rows14.drop 24) 3 866409273101939294653415490 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_49 : fastCached wheel cap14 (rows14.drop 24) 4 9734935652830778591611410 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_50 : fastCached wheel cap14 (rows14.drop 24) 4 10438665940987220417511030 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_51 : fastCached wheel cap14 (rows14.drop 24) 5 117288381359406970983270 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_52 : fastCached wheel cap14 (rows14.drop 22) 2 52748274874437260785230894330 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_53 : fastCached wheel cap14 (rows14.drop 23) 2 55419073602256868926255243410 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_54 : fastCached wheel cap14 (rows14.drop 24) 2 59425271693986281137791767030 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_55 : fastCached wheel cap14 (rows14.drop 24) 3 667699681954902035256087270 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_56 : fastCached wheel cap14 (rows14.drop 23) 2 59974065953127296509235126430 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_57 : fastCached wheel cap14 (rows14.drop 23) 3 722579107869003572400423210 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_58 : fastCached wheel cap14 (rows14.drop 23) 3 759165391811737930496647170 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_59 : fastCached wheel cap14 (rows14.drop 24) 3 814044817725839467640983110 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_60 : fastCached wheel cap14 (rows14.drop 25) 3 887217385611308183833431030 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_61 : fastCached wheel cap14 (rows14.drop 25) 4 9146570985683589524055990 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_62 : fastCached wheel cap14 (rows14.drop 23) 2 61663476261666093594002313090 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_63 : fastCached wheel cap14 (rows14.drop 23) 3 742933448935736067397618230 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_64 : fastCached wheel cap14 (rows14.drop 23) 3 780550332426153083468383710 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_65 : fastCached wheel cap14 (rows14.drop 24) 3 836975657661778607574531930 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_66 : fastCached wheel cap14 (rows14.drop 25) 3 912209424642612639716062890 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_67 : fastCached wheel cap14 (rows14.drop 25) 4 9404220872604254017691370 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_68 : fastCached wheel cap14 (rows14.drop 23) 3 844705154269398542383593330 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_69 : fastCached wheel cap14 (rows14.drop 24) 3 905768177469596027375178390 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_70 : fastCached wheel cap14 (rows14.drop 24) 4 10177170533366247498597510 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_71 : fastCached wheel cap14 (rows14.drop 24) 3 951629857341474307242276030 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_72 : fastCached wheel cap14 (rows14.drop 24) 4 10692470307207576485868270 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_73 : fastCached wheel cap14 (rows14.drop 24) 4 11465419967969569966774410 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_74 : fastCached wheel cap14 (rows14.drop 24) 5 128824943460332246817690 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_75 : fastCached wheel cap14 (rows14.drop 22) 3 787287684693093444555684990 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_76 : fastCached wheel cap14 (rows14.drop 23) 3 827150352272490580988884230 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_77 : fastCached wheel cap14 (rows14.drop 24) 3 886944353641586285638683090 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_78 : fastCached wheel cap14 (rows14.drop 24) 4 9965666894849284108299810 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_79 : fastCached wheel cap14 (rows14.drop 23) 3 895135312733243231481121290 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_80 : fastCached wheel cap14 (rows14.drop 24) 3 959843889557333103636383070 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_81 : fastCached wheel cap14 (rows14.drop 24) 4 10784762804014978692543630 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_82 : fastCached wheel cap14 (rows14.drop 23) 4 11330826743458775082039510 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_83 : fastCached wheel cap14 (rows14.drop 23) 5 136515984860949097373970 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_84 : fastCached wheel cap14 (rows14.drop 23) 3 920350391965165576029885270 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_85 : fastCached wheel cap14 (rows14.drop 24) 3 986881745601201641766985410 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_86 : fastCached wheel cap14 (rows14.drop 24) 4 11088558939339344289516690 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_87 : fastCached wheel cap14 (rows14.drop 23) 4 11650004961584374380125130 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_88 : fastCached wheel cap14 (rows14.drop 23) 5 140361505561257522652110 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_89 : fastCached wheel cap14 (rows14.drop 23) 4 12607539615961172274381990 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_90 : fastCached wheel cap14 (rows14.drop 23) 5 151898067662182798486530 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_91 : fastCached wheel cap14 (rows14.drop 22) 6 1922760350154212639070 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_92 : fastCached wheel cap14 (rows14.drop 22) 2 54536351988824964540662450070 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_93 : fastCached wheel cap14 (rows14.drop 23) 2 57297686266740152618670675390 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_94 : fastCached wheel cap14 (rows14.drop 24) 2 61439687683612934735683013370 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_95 : fastCached wheel cap14 (rows14.drop 24) 3 690333569478797019502056330 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_96 : fastCached wheel cap14 (rows14.drop 23) 2 62007085137979069272260045970 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_97 : fastCached wheel cap14 (rows14.drop 23) 3 747073314915410473159759590 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_98 : fastCached wheel cap14 (rows14.drop 23) 3 784899811873152775598228430 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_99 : fastCached wheel cap14 (rows14.drop 24) 3 841639557309766229255931690 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_100 : fastCached wheel cap14 (rows14.drop 25) 3 917292551225250834132869370 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_101 : fastCached wheel cap14 (rows14.drop 25) 4 9456624239435575609617210 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_102 : fastCached wheel cap14 (rows14.drop 23) 2 63753763592570028970070188110 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_103 : fastCached wheel cap14 (rows14.drop 23) 3 768117633645422035783978170 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_104 : fastCached wheel cap14 (rows14.drop 23) 3 807009665728734543924939090 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_105 : fastCached wheel cap14 (rows14.drop 24) 3 865347713853703306136380470 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_106 : fastCached wheel cap14 (rows14.drop 24) 4 9723008020828127035240230 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_107 : fastCached wheel cap14 (rows14.drop 23) 3 873339227295479848905071070 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_108 : fastCached wheel cap14 (rows14.drop 24) 3 936472183485514536777726810 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_109 : fastCached wheel cap14 (rows14.drop 24) 4 10522159365005781312109290 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_110 : fastCached wheel cap14 (rows14.drop 24) 3 983888496573388690538624370 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_111 : fastCached wheel cap14 (rows14.drop 24) 4 11054926927790884163355330 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_112 : fastCached wheel cap14 (rows14.drop 24) 4 11854078271968538440224390 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_113 : fastCached wheel cap14 (rows14.drop 24) 5 133191890696275712811510 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_114 : fastCached wheel cap14 (rows14.drop 22) 3 813975402818283052845708210 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_115 : fastCached wheel cap14 (rows14.drop 23) 3 855189347264778397293592170 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_116 : fastCached wheel cap14 (rows14.drop 24) 3 917010263934521413965418110 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_117 : fastCached wheel cap14 (rows14.drop 24) 4 10303486111623836111970990 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_118 : fastCached wheel cap14 (rows14.drop 23) 3 925478882656404018988955910 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_119 : fastCached wheel cap14 (rows14.drop 24) 3 992380970559276598674904530 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_120 : fastCached wheel cap14 (rows14.drop 24) 4 11150347983812096614324770 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_121 : fastCached wheel cap14 (rows14.drop 23) 4 11714922565270936949227290 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_122 : fastCached wheel cap14 (rows14.drop 23) 5 141143645364710083725630 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_123 : fastCached wheel cap14 (rows14.drop 23) 3 951548710336866104030898330 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_124 : fastCached wheel cap14 (rows14.drop 23) 4 11464442293215254265432510 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_125 : fastCached wheel cap14 (rows14.drop 23) 4 12044920384010963342163270 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_126 : fastCached wheel cap14 (rows14.drop 23) 5 145119522698927269182690 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_127 : fastCached wheel cap14 (rows14.drop 23) 4 13034913840231042520971210 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_128 : fastCached wheel cap14 (rows14.drop 23) 5 157047154701578825553870 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_129 : fastCached wheel cap14 (rows14.drop 22) 6 1987938667108592728530 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_130 : fastCached wheel cap14 (rows14.drop 22) 3 894038557193851877715777870 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_131 : fastCached wheel cap14 (rows14.drop 23) 3 939306332241641846207715990 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_132 : fastCached wheel cap14 (rows14.drop 23) 4 11316943761947492122984530 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_133 : fastCached wheel cap14 (rows14.drop 23) 3 1016509592425886381512459770 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_134 : fastCached wheel cap14 (rows14.drop 23) 4 12247103523203450379668190 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_135 : fastCached wheel cap14 (rows14.drop 23) 4 12867210030707422550790630 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_136 : fastCached wheel cap14 (rows14.drop 23) 5 155026626875993042780610 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_137 : fastCached wheel cap14 (rows14.drop 23) 3 1045143665451967688033937510 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_138 : fastCached wheel cap14 (rows14.drop 23) 4 12592092354842984193179970 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_139 : fastCached wheel cap14 (rows14.drop 23) 4 13229666651290730228277690 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_140 : fastCached wheel cap14 (rows14.drop 23) 5 159393574111936508774430 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_141 : fastCached wheel cap14 (rows14.drop 22) 5 172494415819766906755890 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_142 : fastCached wheel cap14 (rows14.drop 22) 6 2183473617971732996910 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_143 : fastCached wheel cap14 (rows14.drop 22) 4 13343859062594804145011610 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_144 : fastCached wheel cap14 (rows14.drop 22) 5 168909608387276001835590 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_145 : fastCached wheel cap14 (rows14.drop 22) 5 182792589898558960890570 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_146 : fastCached wheel cap14 (rows14.drop 22) 6 2313830251880493175830 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_147 : fastCached wheel cap14 (rows14.drop 21) 6 2379008568834873265290 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_148 : fastCached wheel cap14 (rows14.drop 21) 7 32589158477190044730 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_149 : fastCached wheel cap14 (rows14.drop 22) 2 60710278629069300149039331210 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_150 : fastCached wheel cap14 (rows14.drop 23) 2 63784216787503188764180563170 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_151 : fastCached wheel cap14 (rows14.drop 23) 3 768484539608472153785307990 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_152 : fastCached wheel cap14 (rows14.drop 22) 3 831647652453004111630675770 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_153 : fastCached wheel cap14 (rows14.drop 23) 3 873756394349358750194254290 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_154 : fastCached wheel cap14 (rows14.drop 24) 3 936919507193890708039622070 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_155 : fastCached wheel cap14 (rows14.drop 24) 4 10527185474088659640894630 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_156 : fastCached wheel cap14 (rows14.drop 22) 3 855074346888300002099145510 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_157 : fastCached wheel cap14 (rows14.drop 23) 3 898369250528213926256064270 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_158 : fastCached wheel cap14 (rows14.drop 24) 3 963311605988084812491442410 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_159 : fastCached wheel cap14 (rows14.drop 24) 4 10823725909978481039229690 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_160 : fastCached wheel cap14 (rows14.drop 23) 3 972207819064779454441494210 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_161 : fastCached wheel cap14 (rows14.drop 23) 4 11713347217647945234234870 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_162 : fastCached wheel cap14 (rows14.drop 23) 4 12306428089427588030904990 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_163 : fastCached wheel cap14 (rows14.drop 23) 5 148270217944910699167530 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_164 : fastCached wheel cap14 (rows14.drop 22) 3 906123561627900002224467630 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_165 : fastCached wheel cap14 (rows14.drop 23) 3 952003235634375951704187510 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_166 : fastCached wheel cap14 (rows14.drop 23) 4 11469918501618987369929970 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_167 : fastCached wheel cap14 (rows14.drop 23) 3 1030250076919393153214120730 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_168 : fastCached wheel cap14 (rows14.drop 23) 4 12412651529149315098965310 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_169 : fastCached wheel cap14 (rows14.drop 23) 4 13041140214169533584988870 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_170 : fastCached wheel cap14 (rows14.drop 23) 5 157122171255054621505890 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_171 : fastCached wheel cap14 (rows14.drop 23) 3 1059271205846700002600433990 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_172 : fastCached wheel cap14 (rows14.drop 23) 4 12762303684900000031330530 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_173 : fastCached wheel cap14 (rows14.drop 23) 4 13408496276540506362030810 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_174 : fastCached wheel cap14 (rows14.drop 23) 5 161548147910126582675070 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_175 : fastCached wheel cap14 (rows14.drop 22) 5 174826077875342466182610 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_176 : fastCached wheel cap14 (rows14.drop 22) 6 2212988327535980584590 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_177 : fastCached wheel cap14 (rows14.drop 22) 3 995250469329004920476054610 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_178 : fastCached wheel cap14 (rows14.drop 23) 3 1045642898155789979740664970 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_179 : fastCached wheel cap14 (rows14.drop 23) 4 12598107206696264816152590 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_180 : fastCached wheel cap14 (rows14.drop 22) 4 13633568073000067403781570 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_181 : fastCached wheel cap14 (rows14.drop 22) 5 172576811050633764604830 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_182 : fastCached wheel cap14 (rows14.drop 22) 4 14017612244070491837690910 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_183 : fastCached wheel cap14 (rows14.drop 22) 5 177438129671778377692290 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_184 : fastCached wheel cap14 (rows14.drop 21) 6 2430659310572306543730 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_185 : fastCached wheel cap14 (rows14.drop 22) 4 14854484616850819708597830 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_186 : fastCached wheel cap14 (rows14.drop 22) 5 188031450846212907703770 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_187 : fastCached wheel cap14 (rows14.drop 21) 6 2575773299263190516490 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_188 : fastCached wheel cap14 (rows14.drop 20) 7 36278497172720993190 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_189 : fastCached wheel cap14 (rows14.drop 22) 3 1028987773374055934729480190 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_190 : fastCached wheel cap14 (rows14.drop 23) 3 1081088420127172690918314630 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_191 : fastCached wheel cap14 (rows14.drop 23) 4 13025161688279189047208610 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_192 : fastCached wheel cap14 (rows14.drop 22) 4 14095722922932273078486030 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_193 : fastCached wheel cap14 (rows14.drop 22) 5 178426872442180671879570 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_194 : fastCached wheel cap14 (rows14.drop 22) 4 14492785540479661052527890 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_195 : fastCached wheel cap14 (rows14.drop 22) 5 183452981525059000664910 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_196 : fastCached wheel cap14 (rows14.drop 21) 6 2513054541439164392670 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_197 : fastCached wheel cap14 (rows14.drop 22) 4 15358026468269491563126570 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_198 : fastCached wheel cap14 (rows14.drop 22) 5 194405398332525209659830 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_199 : fastCached wheel cap14 (rows14.drop 21) 6 2663087648390756296710 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_200 : fastCached wheel cap14 (rows14.drop 20) 7 37508276737897976010 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_201 : fastCached wheel cap14 (rows14.drop 21) 5 213527240791462115528010 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_202 : fastCached wheel cap14 (rows14.drop 21) 6 2925030695773453637370 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_203 : fastCached wheel cap14 (rows14.drop 20) 7 41197615433428924470 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_204 : fastCached wheel cap14 (rows14.drop 19) 8 614889782588491410 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_205 : fastCached wheel cap14 (rows14.drop 22) 2 68460526964695168253172011790 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_206 : fastCached wheel cap14 (rows14.drop 22) 3 866588948920192003204709010 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_207 : fastCached wheel cap14 (rows14.drop 22) 3 937815437872536551413315230 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_208 : fastCached wheel cap14 (rows14.drop 23) 3 985299763840766250219052710 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_209 : fastCached wheel cap14 (rows14.drop 23) 4 11871081492057424701434370 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_210 : fastCached wheel cap14 (rows14.drop 22) 3 964232774150636172579887490 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_211 : fastCached wheel cap14 (rows14.drop 23) 3 1013054686765858257267476730 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_212 : fastCached wheel cap14 (rows14.drop 23) 4 12205478153805521171897310 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_213 : fastCached wheel cap14 (rows14.drop 22) 4 13208668139049810583286130 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_214 : fastCached wheel cap14 (rows14.drop 22) 5 167198330874048235231470 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_215 : fastCached wheel cap14 (rows14.drop 22) 3 1021798909920823406763761370 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_216 : fastCached wheel cap14 (rows14.drop 23) 3 1073535563587700541283445490 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_217 : fastCached wheel cap14 (rows14.drop 23) 4 12934163416719283629921030 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_218 : fastCached wheel cap14 (rows14.drop 22) 4 13997245341381142558407690 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_219 : fastCached wheel cap14 (rows14.drop 22) 5 177180320776976488081110 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_220 : fastCached wheel cap14 (rows14.drop 22) 4 14391533942546808545968470 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_221 : fastCached wheel cap14 (rows14.drop 22) 5 182171315728440614505930 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_222 : fastCached wheel cap14 (rows14.drop 21) 6 2495497475732063212410 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_223 : fastCached wheel cap14 (rows14.drop 22) 3 1122303720732707676281508390 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_224 : fastCached wheel cap14 (rows14.drop 22) 4 14206376211806426282044410 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_225 : fastCached wheel cap14 (rows14.drop 22) 4 15374023571680927072349430 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_226 : fastCached wheel cap14 (rows14.drop 22) 5 194607893312416798384170 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_227 : fastCached wheel cap14 (rows14.drop 22) 4 15807094658207150370162090 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_228 : fastCached wheel cap14 (rows14.drop 22) 5 200089805800090511014710 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_229 : fastCached wheel cap14 (rows14.drop 21) 6 2740956243836856315270 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_230 : fastCached wheel cap14 (rows14.drop 21) 5 212035465847857108687230 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_231 : fastCached wheel cap14 (rows14.drop 21) 6 2904595422573385050510 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_232 : fastCached wheel cap14 (rows14.drop 20) 7 40909794684132183810 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_233 : fastCached wheel cap14 (rows14.drop 22) 3 1160347914655850309375796810 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_234 : fastCached wheel cap14 (rows14.drop 22) 4 14687948286782915308554390 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_235 : fastCached wheel cap14 (rows14.drop 22) 4 15895176913093839854462970 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_236 : fastCached wheel cap14 (rows14.drop 22) 5 201204771051820757651430 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_237 : fastCached wheel cap14 (rows14.drop 22) 4 16342928375434511399659110 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_238 : fastCached wheel cap14 (rows14.drop 22) 5 206872511081449511388090 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_239 : fastCached wheel cap14 (rows14.drop 21) 6 2833870014814376868330 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_240 : fastCached wheel cap14 (rows14.drop 21) 5 219223108757953959829170 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_241 : fastCached wheel cap14 (rows14.drop 21) 6 3003056284355533696290 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_242 : fastCached wheel cap14 (rows14.drop 20) 7 42296567385289206990 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_243 : fastCached wheel cap14 (rows14.drop 20) 6 3298438869701979633630 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_244 : fastCached wheel cap14 (rows14.drop 20) 7 46456885488760276530 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_245 : fastCached wheel cap14 (rows14.drop 19) 8 693386350578511590 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_246 : fastCached wheel cap14 (rows14.drop 21) 4 16350734885286641569900170 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_247 : fastCached wheel cap14 (rows14.drop 21) 5 223982669661460843423290 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_248 : fastCached wheel cap14 (rows14.drop 21) 5 230292040637840022111270 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_249 : fastCached wheel cap14 (rows14.drop 21) 6 3154685488189589343990 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_250 : fastCached wheel cap14 (rows14.drop 20) 6 3343024920320311095870 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_251 : fastCached wheel cap14 (rows14.drop 20) 7 47084858032680437970 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_252 : fastCached wheel cap14 (rows14.drop 18) 8 771882918568531770 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_253 : fastCached wheel cap14 (rows14.drop 17) 9 13082761331670030 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_254 : fastCached wheel cap14 (rows14.drop 21) 3 947201874401140096526077290 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_255 : fastCached wheel cap14 (rows14.drop 22) 3 1025054083256028323637809670 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_256 : fastCached wheel cap14 (rows14.drop 23) 3 1076955555825953808378964590 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_257 : fastCached wheel cap14 (rows14.drop 23) 4 12975368142481371185288730 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_258 : fastCached wheel cap14 (rows14.drop 22) 3 1053928846164648839796621210 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_259 : fastCached wheel cap14 (rows14.drop 22) 4 13340871470438592908817990 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_260 : fastCached wheel cap14 (rows14.drop 22) 4 14437381454310258079405770 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_261 : fastCached wheel cap14 (rows14.drop 22) 5 182751663978610861764630 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_262 : fastCached wheel cap14 (rows14.drop 22) 3 1116849971308806979485971730 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_263 : fastCached wheel cap14 (rows14.drop 22) 4 14137341408972240246657870 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_264 : fastCached wheel cap14 (rows14.drop 22) 4 15299314675463109308027010 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_265 : fastCached wheel cap14 (rows14.drop 22) 5 193662211081811510228190 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_266 : fastCached wheel cap14 (rows14.drop 22) 4 15730281286039534922337630 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_267 : fastCached wheel cap14 (rows14.drop 22) 5 199117484633411834459970 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_268 : fastCached wheel cap14 (rows14.drop 21) 6 2727636775800162115890 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_269 : fastCached wheel cap14 (rows14.drop 22) 3 1226704066847378157796067310 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_270 : fastCached wheel cap14 (rows14.drop 22) 4 15527899580346558959443890 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_271 : fastCached wheel cap14 (rows14.drop 21) 5 212710953155432314512930 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_272 : fastCached wheel cap14 (rows14.drop 21) 5 218702810990796605062590 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_273 : fastCached wheel cap14 (rows14.drop 21) 6 2995928917682145274830 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_274 : fastCached wheel cap14 (rows14.drop 21) 5 231759695229053118797670 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_275 : fastCached wheel cap14 (rows14.drop 21) 6 3174790345603467380790 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_276 : fastCached wheel cap14 (rows14.drop 20) 7 44715356980330526490 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_277 : fastCached wheel cap14 (rows14.drop 21) 4 16054269057646442314001310 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_278 : fastCached wheel cap14 (rows14.drop 21) 5 219921493940362223479470 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_279 : fastCached wheel cap14 (rows14.drop 21) 5 226116465600654117098610 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_280 : fastCached wheel cap14 (rows14.drop 21) 6 3097485830145946809570 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_281 : fastCached wheel cap14 (rows14.drop 20) 6 3282410357318839156410 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_282 : fastCached wheel cap14 (rows14.drop 20) 7 46231131793223086710 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_283 : fastCached wheel cap14 (rows14.drop 18) 8 757887406446280110 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_284 : fastCached wheel cap14 (rows14.drop 21) 4 17871733479266794274076930 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_285 : fastCached wheel cap14 (rows14.drop 21) 5 244818266839271154439410 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_286 : fastCached wheel cap14 (rows14.drop 20) 6 3448144603370016259710 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_287 : fastCached wheel cap14 (rows14.drop 19) 7 51464844826418153130 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_288 : fastCached wheel cap14 (rows14.drop 18) 8 843685980760953330 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_289 : fastCached wheel cap14 (rows14.drop 17) 9 14299762385778870 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_290 : fastCached wheel cap14 (rows14.drop 20) 5 276071662605986620963590 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_291 : fastCached wheel cap14 (rows14.drop 20) 6 3888333276140656633290 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_292 : fastCached wheel cap14 (rows14.drop 19) 7 58034825017024725870 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_293 : fastCached wheel cap14 (rows14.drop 18) 8 951390574049585670 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_294 : fastCached wheel cap14 (rows14.drop 17) 9 16125263966942130 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_295 : fastCached wheel cap14 (rows14.drop 16) 10 304250263527210 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_296 : fastCached wheel cap14 (rows14.drop 21) 3 993406843884122540259056670 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_297 : fastCached wheel cap14 (rows14.drop 22) 3 1075056721463639461376239410 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_298 : fastCached wheel cap14 (rows14.drop 22) 4 13608312929919486852863790 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_299 : fastCached wheel cap14 (rows14.drop 22) 3 1105340009392192685640358830 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_300 : fastCached wheel cap14 (rows14.drop 22) 4 13991645688508768172662770 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_301 : fastCached wheel cap14 (rows14.drop 22) 4 15141643964276612132059710 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_302 : fastCached wheel cap14 (rows14.drop 22) 5 191666379294640659899490 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_303 : fastCached wheel cap14 (rows14.drop 22) 3 1171330457714114637021872790 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_304 : fastCached wheel cap14 (rows14.drop 22) 4 14826967819166008063568010 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_305 : fastCached wheel cap14 (rows14.drop 22) 4 16045622708412529274272230 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_306 : fastCached wheel cap14 (rows14.drop 22) 5 203109148207753535117370 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_307 : fastCached wheel cap14 (rows14.drop 21) 5 208830532664309972726310 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_308 : fastCached wheel cap14 (rows14.drop 21) 6 2860692228278218804470 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_309 : fastCached wheel cap14 (rows14.drop 21) 4 16285358096461025250148470 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_310 : fastCached wheel cap14 (rows14.drop 21) 5 223087097211794866440390 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_311 : fastCached wheel cap14 (rows14.drop 21) 5 229371240795225707748570 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_312 : fastCached wheel cap14 (rows14.drop 21) 6 3142071791715420654090 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_313 : fastCached wheel cap14 (rows14.drop 20) 6 3329658167340221887170 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_314 : fastCached wheel cap14 (rows14.drop 20) 7 46896593906200308270 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_315 : fastCached wheel cap14 (rows14.drop 21) 4 16837404133629195597611130 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_316 : fastCached wheel cap14 (rows14.drop 21) 5 230649371693550624624810 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_317 : fastCached wheel cap14 (rows14.drop 20) 6 3248582699909163727110 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_318 : fastCached wheel cap14 (rows14.drop 19) 7 48486308953868115330 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_319 : fastCached wheel cap14 (rows14.drop 18) 8 794857523833903530 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_320 : fastCached wheel cap14 (rows14.drop 21) 4 18743525356304198872812390 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_321 : fastCached wheel cap14 (rows14.drop 21) 5 256760621319235600997430 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_322 : fastCached wheel cap14 (rows14.drop 20) 6 3616346779144163394330 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_323 : fastCached wheel cap14 (rows14.drop 19) 7 53975325061853184990 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_324 : fastCached wheel cap14 (rows14.drop 18) 8 884841394456609590 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_325 : fastCached wheel cap14 (rows14.drop 17) 9 14997311770451010 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_326 : fastCached wheel cap14 (rows14.drop 20) 5 289538572977010358571570 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_327 : fastCached wheel cap14 (rows14.drop 20) 6 4078008070098737444670 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_328 : fastCached wheel cap14 (rows14.drop 19) 7 60865792091025932010 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_329 : fastCached wheel cap14 (rows14.drop 18) 8 997799870344687410 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_330 : fastCached wheel cap14 (rows14.drop 17) 9 16911862209231990 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_331 : fastCached wheel cap14 (rows14.drop 16) 10 319091739796830 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_332 : fastCached wheel cap14 (rows14.drop 19) 6 4457357658014899067430 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_333 : fastCached wheel cap14 (rows14.drop 19) 7 66527726239028344290 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_334 : fastCached wheel cap14 (rows14.drop 18) 8 1090618462934890890 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_335 : fastCached wheel cap14 (rows14.drop 17) 9 18485058693811710 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_336 : fastCached wheel cap14 (rows14.drop 16) 10 348774692336070 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_337 : fastCached wheel cap14 (rows14.drop 15) 11 7420738134810 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_338 : fastCached wheel cap14 (rows14.drop 21) 3 1100802178358081733800576310 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_339 : fastCached wheel cap14 (rows14.drop 22) 3 1191279069729978862606103130 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_340 : fastCached wheel cap14 (rows14.drop 22) 4 15079481895316188134254470 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_341 : fastCached wheel cap14 (rows14.drop 22) 3 1224836226623781084087965190 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_342 : fastCached wheel cap14 (rows14.drop 22) 4 15504256033212418785923610 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_343 : fastCached wheel cap14 (rows14.drop 21) 5 212387068948115325834570 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_344 : fastCached wheel cap14 (rows14.drop 21) 4 16429883259075846773142930 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_345 : fastCached wheel cap14 (rows14.drop 21) 5 225066893959943106481410 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_346 : fastCached wheel cap14 (rows14.drop 21) 5 231406806465856996804830 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_347 : fastCached wheel cap14 (rows14.drop 21) 6 3169956252956945161710 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_348 : fastCached wheel cap14 (rows14.drop 21) 4 18045937350132487439353710 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_349 : fastCached wheel cap14 (rows14.drop 21) 5 247204621234691608758270 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_350 : fastCached wheel cap14 (rows14.drop 20) 6 3481755228657628292370 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_351 : fastCached wheel cap14 (rows14.drop 19) 7 51966495950113855110 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_352 : fastCached wheel cap14 (rows14.drop 21) 4 18657664039967487013569090 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_353 : fastCached wheel cap14 (rows14.drop 21) 5 255584438903664205665330 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_354 : fastCached wheel cap14 (rows14.drop 20) 6 3599780829629073319230 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_355 : fastCached wheel cap14 (rows14.drop 19) 7 53728072084016019690 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_356 : fastCached wheel cap14 (rows14.drop 18) 8 880788066951082290 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_357 : fastCached wheel cap14 (rows14.drop 20) 5 284518526326720530834990 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_358 : fastCached wheel cap14 (rows14.drop 20) 6 4007303187700289166690 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_359 : fastCached wheel cap14 (rows14.drop 19) 7 59810495338810286070 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_360 : fastCached wheel cap14 (rows14.drop 18) 8 980499923587053870 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_361 : fastCached wheel cap14 (rows14.drop 17) 9 16618642772661930 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_362 : fastCached wheel cap14 (rows14.drop 18) 7 67445877722488194930 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_363 : fastCached wheel cap14 (rows14.drop 18) 8 1105670126598167130 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_364 : fastCached wheel cap14 (rows14.drop 17) 9 18740171637257070 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_365 : fastCached wheel cap14 (rows14.drop 16) 10 353588144099190 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_366 : fastCached wheel cap14 (rows14.drop 14) 11 8222980095330 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_367 : fastCached wheel cap14 (rows14.drop 13) 12 200560490130 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_368 : fastCached wheel cap14 (rows14.drop 21) 3 1313860664491904004858752370 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_369 : fastCached wheel cap14 (rows14.drop 21) 4 17998091294409643902174690 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_370 : fastCached wheel cap14 (rows14.drop 21) 4 18505079781576112744489470 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_371 : fastCached wheel cap14 (rows14.drop 21) 5 253494243583234421157390 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_372 : fastCached wheel cap14 (rows14.drop 20) 5 268628228274770804510070 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_373 : fastCached wheel cap14 (rows14.drop 20) 6 3783496172884095838170 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_374 : fastCached wheel cap14 (rows14.drop 20) 5 295050676957535145937290 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_375 : fastCached wheel cap14 (rows14.drop 20) 6 4155643337430072477990 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_376 : fastCached wheel cap14 (rows14.drop 19) 7 62024527424329439970 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_377 : fastCached wheel cap14 (rows14.drop 19) 6 4296512603105668155210 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_378 : fastCached wheel cap14 (rows14.drop 19) 7 64127053777696539630 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_379 : fastCached wheel cap14 (rows14.drop 18) 8 1051263176683549830 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_380 : fastCached wheel cap14 (rows14.drop 17) 8 1170274102345838490 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_381 : fastCached wheel cap14 (rows14.drop 17) 9 19835154277048110 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_382 : fastCached wheel cap14 (rows14.drop 15) 10 422024559086130 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_383 : fastCached wheel cap14 (rows14.drop 14) 11 9814524629910 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_384 : fastCached wheel cap14 (rows14.drop 13) 12 239378649510 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_385 : fastCached wheel cap14 (rows14.drop 12) 13 6469693230 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_386 : fastCached wheel cap14 (rows14.drop 20) 4 19239338969886171067841910 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_387 : fastCached wheel cap14 (rows14.drop 20) 5 270976605209664381237210 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_388 : fastCached wheel cap14 (rows14.drop 20) 5 287154312983375687579730 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_389 : fastCached wheel cap14 (rows14.drop 20) 6 4044426943427826585630 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_390 : fastCached wheel cap14 (rows14.drop 19) 6 4442239429666629200610 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_391 : fastCached wheel cap14 (rows14.drop 19) 7 66302081039800435830 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_392 : fastCached wheel cap14 (rows14.drop 18) 7 68549609210641128570 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_393 : fastCached wheel cap14 (rows14.drop 18) 8 1123764085420346370 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_394 : fastCached wheel cap14 (rows14.drop 16) 9 21203095951327290 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_395 : fastCached wheel cap14 (rows14.drop 15) 10 451129701092070 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_396 : fastCached wheel cap14 (rows14.drop 14) 11 10491388397490 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_397 : fastCached wheel cap14 (rows14.drop 13) 12 255887521890 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_398 : fastCached wheel cap14 (rows14.drop 12) 13 6915878970 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_399 : fastCached wheel cap14 (rows14.drop 11) 14 223092870 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_400 : fastCached wheel cap14 (rows14.drop 19) 5 341666154394794219820830 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_401 : fastCached wheel cap14 (rows14.drop 19) 6 5099494841713346564490 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_402 : fastCached wheel cap14 (rows14.drop 18) 7 83598276093661419090 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_403 : fastCached wheel cap14 (rows14.drop 17) 8 1416919933790871510 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_404 : fastCached wheel cap14 (rows14.drop 16) 9 26734338373412670 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_405 : fastCached wheel cap14 (rows14.drop 15) 10 568815710072610 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_406 : fastCached wheel cap14 (rows14.drop 14) 11 13228272327270 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_407 : fastCached wheel cap14 (rows14.drop 13) 12 322640788470 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_408 : fastCached wheel cap14 (rows14.drop 12) 13 8720021310 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_409 : fastCached wheel cap14 (rows14.drop 11) 14 281291010 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_410 : fastCached wheel cap14 (rows14.drop 10) 15 9699690 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_411 : fastCached wheel cap14 (rows14.drop 17) 7 101197913166011191530 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_412 : fastCached wheel cap14 (rows14.drop 17) 8 1715218867220528670 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_413 : fastCached wheel cap14 (rows14.drop 16) 9 32362620136236390 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_414 : fastCached wheel cap14 (rows14.drop 15) 10 688566385877370 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_415 : fastCached wheel cap14 (rows14.drop 14) 11 16013171764590 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_416 : fastCached wheel cap14 (rows14.drop 13) 12 390565164990 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_417 : fastCached wheel cap14 (rows14.drop 12) 13 10555815270 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_418 : fastCached wheel cap14 (rows14.drop 11) 14 340510170 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_419 : fastCached wheel cap14 (rows14.drop 10) 15 11741730 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_420 : fastCached wheel cap14 (rows14.drop 9) 16 510510 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_421 : fastCached wheel cap14 (rows14.drop 7) 17 30030 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_422 : fastCached wheel cap14 (rows14.drop 6) 18 2310 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_423 : fastCached wheel cap14 (rows14.drop 5) 19 210 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_424 : fastCached wheel cap14 (rows14.drop 4) 20 30 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_425 : fastCached wheel cap14 (rows14.drop 3) 21 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_426 : fastCached wheel cap14 (rows14.drop 2) 22 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def check14_427 : fastCached wheel cap14 (rows14.drop 1) 23 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert14 : reject (76622240600506314*(76622240600506314+1)) primeList14 23 1 = true := by
  apply wheelSearch_sound
  change search wheel cap14 primeList14 23 1 = true
  rw [← cached_eq wheel cap14 primeList14 (primeList_positive (by decide +kernel)) 23 1 (by decide),
    ← rowsOk14, ← fastCached_eq]
  change fastCached wheel cap14 (rows14.drop 0) 23 1 = true
  exact
    (joinCached (rows := rows14) (bound := cap14) (i := 0) (k := 22) (a := 1) (p := 2) (b := 2) rfl rfl (by decide +kernel)
      (joinCached (rows := rows14) (bound := cap14) (i := 1) (k := 21) (a := 2) (p := 3) (b := 6) rfl rfl (by decide +kernel)
        (joinCached (rows := rows14) (bound := cap14) (i := 2) (k := 20) (a := 6) (p := 5) (b := 30) rfl rfl (by decide +kernel)
          (joinCached (rows := rows14) (bound := cap14) (i := 3) (k := 19) (a := 30) (p := 7) (b := 210) rfl rfl (by decide +kernel)
            (joinCached (rows := rows14) (bound := cap14) (i := 4) (k := 18) (a := 210) (p := 11) (b := 2310) rfl rfl (by decide +kernel)
              (joinCached (rows := rows14) (bound := cap14) (i := 5) (k := 17) (a := 2310) (p := 13) (b := 30030) rfl rfl (by decide +kernel)
                (joinCached (rows := rows14) (bound := cap14) (i := 6) (k := 16) (a := 30030) (p := 17) (b := 510510) rfl rfl (by decide +kernel)
                  (joinCached (rows := rows14) (bound := cap14) (i := 7) (k := 15) (a := 510510) (p := 19) (b := 9699690) rfl rfl (by decide +kernel)
                    (joinCached (rows := rows14) (bound := cap14) (i := 8) (k := 14) (a := 9699690) (p := 23) (b := 223092870) rfl rfl (by decide +kernel)
                      (joinCached (rows := rows14) (bound := cap14) (i := 9) (k := 13) (a := 223092870) (p := 29) (b := 6469693230) rfl rfl (by decide +kernel)
                        (joinCached (rows := rows14) (bound := cap14) (i := 10) (k := 12) (a := 6469693230) (p := 31) (b := 200560490130) rfl rfl (by decide +kernel)
                          (joinCached (rows := rows14) (bound := cap14) (i := 11) (k := 11) (a := 200560490130) (p := 37) (b := 7420738134810) rfl rfl (by decide +kernel)
                            (joinCached (rows := rows14) (bound := cap14) (i := 12) (k := 10) (a := 7420738134810) (p := 41) (b := 304250263527210) rfl rfl (by decide +kernel)
                              (joinCached (rows := rows14) (bound := cap14) (i := 13) (k := 9) (a := 304250263527210) (p := 43) (b := 13082761331670030) rfl rfl (by decide +kernel)
                                (joinCached (rows := rows14) (bound := cap14) (i := 14) (k := 8) (a := 13082761331670030) (p := 47) (b := 614889782588491410) rfl rfl (by decide +kernel)
                                  (joinCached (rows := rows14) (bound := cap14) (i := 15) (k := 7) (a := 614889782588491410) (p := 53) (b := 32589158477190044730) rfl rfl (by decide +kernel)
                                    (joinCached (rows := rows14) (bound := cap14) (i := 16) (k := 6) (a := 32589158477190044730) (p := 59) (b := 1922760350154212639070) rfl rfl (by decide +kernel)
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 5) (a := 1922760350154212639070) (p := 61) (b := 117288381359406970983270) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 4) (a := 117288381359406970983270) (p := 67) (b := 7858321551080267055879090) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 3) (a := 7858321551080267055879090) (p := 71) (b := 557940830126698960967415390) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 2) (a := 557940830126698960967415390) (p := 73) (b := 40729680599249024150621323470) rfl rfl (by decide +kernel)
                                              check14_0
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 2) (a := 557940830126698960967415390) (p := 79) (b := 44077325580009217916425815810) rfl rfl (by decide +kernel)
                                                check14_1
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 2) (a := 557940830126698960967415390) (p := 83) (b := 46309088900516013760295477370) rfl rfl (by decide +kernel)
                                                  check14_2
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 2) (a := 557940830126698960967415390) (p := 89) (b := 49656733881276207526099969710) rfl rfl (by decide +kernel)
                                                    check14_3
                                                    (joinCached (rows := rows14) (bound := cap14) (i := 24) (k := 2) (a := 557940830126698960967415390) (p := 97) (b := 54120260522289799213839292830) rfl rfl (by decide +kernel)
                                                      check14_4
                                                      (joinCached (rows := rows14) (bound := cap14) (i := 25) (k := 2) (a := 557940830126698960967415390) (p := 101) (b := 56352023842796595057708954390) rfl rfl (by decide +kernel)
                                                        check14_5
                                                        check14_6))))))
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 3) (a := 7858321551080267055879090) (p := 73) (b := 573657473228859495079173570) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 2) (a := 573657473228859495079173570) (p := 79) (b := 45318940385079900111254712030) rfl rfl (by decide +kernel)
                                                check14_7
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 2) (a := 573657473228859495079173570) (p := 83) (b := 47613570277995338091571406310) rfl rfl (by decide +kernel)
                                                  check14_8
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 2) (a := 573657473228859495079173570) (p := 89) (b := 51055515117368495062046447730) rfl rfl (by decide +kernel)
                                                    check14_9
                                                    (joinCached (rows := rows14) (bound := cap14) (i := 24) (k := 2) (a := 573657473228859495079173570) (p := 97) (b := 55644774903199371022679836290) rfl rfl (by decide +kernel)
                                                      check14_10
                                                      (joinCached (rows := rows14) (bound := cap14) (i := 25) (k := 2) (a := 573657473228859495079173570) (p := 101) (b := 57939404796114809002996530570) rfl rfl (by decide +kernel)
                                                        check14_11
                                                        check14_12)))))
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 7858321551080267055879090) (p := 79) (b := 620807402535341097414448110) rfl rfl (by decide +kernel)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 2) (a := 620807402535341097414448110) (p := 83) (b := 51527014410433311085399193130) rfl rfl (by decide +kernel)
                                                  check14_13
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 2) (a := 620807402535341097414448110) (p := 89) (b := 55251858825645357669885881790) rfl rfl (by decide +kernel)
                                                    check14_14
                                                    (joinCached (rows := rows14) (bound := cap14) (i := 24) (k := 2) (a := 620807402535341097414448110) (p := 97) (b := 60218318045928086449201466670) rfl rfl (by decide +kernel)
                                                      check14_15
                                                      check14_16)))
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 7858321551080267055879090) (p := 83) (b := 652240688739662165637964470) rfl rfl (by decide +kernel)
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 2) (a := 652240688739662165637964470) (p := 89) (b := 58049421297829932741778837830) rfl rfl (by decide +kernel)
                                                    check14_17
                                                    check14_18)
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 3) (a := 7858321551080267055879090) (p := 89) (b := 699390618046143767973239010) rfl rfl (by decide +kernel)
                                                    check14_19
                                                    (joinCached (rows := rows14) (bound := cap14) (i := 24) (k := 3) (a := 7858321551080267055879090) (p := 97) (b := 762257190454785904420271730) rfl rfl (by decide +kernel)
                                                      check14_20
                                                      (joinCached (rows := rows14) (bound := cap14) (i := 25) (k := 3) (a := 7858321551080267055879090) (p := 101) (b := 793690476659106972643788090) rfl rfl (by decide +kernel)
                                                        check14_21
                                                        check14_22)))))))
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 4) (a := 117288381359406970983270) (p := 71) (b := 8327475076517894939812170) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 3) (a := 8327475076517894939812170) (p := 73) (b := 607905680585806330606288410) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 2) (a := 607905680585806330606288410) (p := 79) (b := 48024548766278700117896784390) rfl rfl (by decide +kernel)
                                                check14_23
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 2) (a := 607905680585806330606288410) (p := 83) (b := 50456171488621925440321938030) rfl rfl (by decide +kernel)
                                                  check14_24
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 2) (a := 607905680585806330606288410) (p := 89) (b := 54103605572136763423959668490) rfl rfl (by decide +kernel)
                                                    check14_25
                                                    (joinCached (rows := rows14) (bound := cap14) (i := 24) (k := 2) (a := 607905680585806330606288410) (p := 97) (b := 58966851016823214068809975770) rfl rfl (by decide +kernel)
                                                      check14_26
                                                      check14_27))))
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 8327475076517894939812170) (p := 79) (b := 657870531044913700245161430) rfl rfl (by decide +kernel)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 2) (a := 657870531044913700245161430) (p := 83) (b := 54603254076727837120348398690) rfl rfl (by decide +kernel)
                                                  check14_28
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 2) (a := 657870531044913700245161430) (p := 89) (b := 58550477262997319321819367270) rfl rfl (by decide +kernel)
                                                    check14_29
                                                    check14_30))
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 8327475076517894939812170) (p := 83) (b := 691180431350985280004410110) rfl rfl (by decide +kernel)
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 2) (a := 691180431350985280004410110) (p := 89) (b := 61515058390237689920392499790) rfl rfl (by decide +kernel)
                                                    check14_31
                                                    check14_32)
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 3) (a := 8327475076517894939812170) (p := 89) (b := 741145281810092649643283130) rfl rfl (by decide +kernel)
                                                    check14_33
                                                    (joinCached (rows := rows14) (bound := cap14) (i := 24) (k := 3) (a := 8327475076517894939812170) (p := 97) (b := 807765082422235809161780490) rfl rfl (by decide +kernel)
                                                      check14_34
                                                      (joinCached (rows := rows14) (bound := cap14) (i := 25) (k := 3) (a := 8327475076517894939812170) (p := 101) (b := 841074982728307388921029170) rfl rfl (by decide +kernel)
                                                        check14_35
                                                        check14_36))))))
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 117288381359406970983270) (p := 73) (b := 8562051839236708881778710) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 8562051839236708881778710) (p := 79) (b := 676402095299700001660518090) rfl rfl (by decide +kernel)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 2) (a := 676402095299700001660518090) (p := 83) (b := 56141373909875100137823001470) rfl rfl (by decide +kernel)
                                                  check14_37
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 2) (a := 676402095299700001660518090) (p := 89) (b := 60199786481673300147786110010) rfl rfl (by decide +kernel)
                                                    check14_38
                                                    check14_39))
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 8562051839236708881778710) (p := 83) (b := 710650302656646837187632930) rfl rfl (by decide +kernel)
                                                  check14_40
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 3) (a := 8562051839236708881778710) (p := 89) (b := 762022613692067090478305190) rfl rfl (by decide +kernel)
                                                    check14_41
                                                    (joinCached (rows := rows14) (bound := cap14) (i := 24) (k := 3) (a := 8562051839236708881778710) (p := 97) (b := 830519028405960761532534870) rfl rfl (by decide +kernel)
                                                      check14_42
                                                      check14_43))))
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 117288381359406970983270) (p := 79) (b := 9265782127393150707678330) rfl rfl (by decide +kernel)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 9265782127393150707678330) (p := 83) (b := 769059916573631508737301390) rfl rfl (by decide +kernel)
                                                  check14_44
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 3) (a := 9265782127393150707678330) (p := 89) (b := 824654609337990412983371370) rfl rfl (by decide +kernel)
                                                    check14_45
                                                    (joinCached (rows := rows14) (bound := cap14) (i := 24) (k := 3) (a := 9265782127393150707678330) (p := 97) (b := 898780866357135618644798010) rfl rfl (by decide +kernel)
                                                      check14_46
                                                      check14_47)))
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 4) (a := 117288381359406970983270) (p := 83) (b := 9734935652830778591611410) rfl rfl (by decide +kernel)
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 3) (a := 9734935652830778591611410) (p := 89) (b := 866409273101939294653415490) rfl rfl (by decide +kernel)
                                                    check14_48
                                                    check14_49)
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 4) (a := 117288381359406970983270) (p := 89) (b := 10438665940987220417511030) rfl rfl (by decide +kernel)
                                                    check14_50
                                                    check14_51))))))
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 5) (a := 1922760350154212639070) (p := 67) (b := 128824943460332246817690) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 4) (a := 128824943460332246817690) (p := 71) (b := 9146570985683589524055990) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 3) (a := 9146570985683589524055990) (p := 73) (b := 667699681954902035256087270) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 2) (a := 667699681954902035256087270) (p := 79) (b := 52748274874437260785230894330) rfl rfl (by decide +kernel)
                                                check14_52
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 2) (a := 667699681954902035256087270) (p := 83) (b := 55419073602256868926255243410) rfl rfl (by decide +kernel)
                                                  check14_53
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 2) (a := 667699681954902035256087270) (p := 89) (b := 59425271693986281137791767030) rfl rfl (by decide +kernel)
                                                    check14_54
                                                    check14_55)))
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 9146570985683589524055990) (p := 79) (b := 722579107869003572400423210) rfl rfl (by decide +kernel)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 2) (a := 722579107869003572400423210) (p := 83) (b := 59974065953127296509235126430) rfl rfl (by decide +kernel)
                                                  check14_56
                                                  check14_57)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 9146570985683589524055990) (p := 83) (b := 759165391811737930496647170) rfl rfl (by decide +kernel)
                                                  check14_58
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 3) (a := 9146570985683589524055990) (p := 89) (b := 814044817725839467640983110) rfl rfl (by decide +kernel)
                                                    check14_59
                                                    (joinCached (rows := rows14) (bound := cap14) (i := 24) (k := 3) (a := 9146570985683589524055990) (p := 97) (b := 887217385611308183833431030) rfl rfl (by decide +kernel)
                                                      check14_60
                                                      check14_61)))))
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 128824943460332246817690) (p := 73) (b := 9404220872604254017691370) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 9404220872604254017691370) (p := 79) (b := 742933448935736067397618230) rfl rfl (by decide +kernel)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 2) (a := 742933448935736067397618230) (p := 83) (b := 61663476261666093594002313090) rfl rfl (by decide +kernel)
                                                  check14_62
                                                  check14_63)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 9404220872604254017691370) (p := 83) (b := 780550332426153083468383710) rfl rfl (by decide +kernel)
                                                  check14_64
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 3) (a := 9404220872604254017691370) (p := 89) (b := 836975657661778607574531930) rfl rfl (by decide +kernel)
                                                    check14_65
                                                    (joinCached (rows := rows14) (bound := cap14) (i := 24) (k := 3) (a := 9404220872604254017691370) (p := 97) (b := 912209424642612639716062890) rfl rfl (by decide +kernel)
                                                      check14_66
                                                      check14_67))))
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 128824943460332246817690) (p := 79) (b := 10177170533366247498597510) rfl rfl (by decide +kernel)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 10177170533366247498597510) (p := 83) (b := 844705154269398542383593330) rfl rfl (by decide +kernel)
                                                  check14_68
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 3) (a := 10177170533366247498597510) (p := 89) (b := 905768177469596027375178390) rfl rfl (by decide +kernel)
                                                    check14_69
                                                    check14_70))
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 4) (a := 128824943460332246817690) (p := 83) (b := 10692470307207576485868270) rfl rfl (by decide +kernel)
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 3) (a := 10692470307207576485868270) (p := 89) (b := 951629857341474307242276030) rfl rfl (by decide +kernel)
                                                    check14_71
                                                    check14_72)
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 4) (a := 128824943460332246817690) (p := 89) (b := 11465419967969569966774410) rfl rfl (by decide +kernel)
                                                    check14_73
                                                    check14_74)))))
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 1922760350154212639070) (p := 71) (b := 136515984860949097373970) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 136515984860949097373970) (p := 73) (b := 9965666894849284108299810) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 9965666894849284108299810) (p := 79) (b := 787287684693093444555684990) rfl rfl (by decide +kernel)
                                                check14_75
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 9965666894849284108299810) (p := 83) (b := 827150352272490580988884230) rfl rfl (by decide +kernel)
                                                  check14_76
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 3) (a := 9965666894849284108299810) (p := 89) (b := 886944353641586285638683090) rfl rfl (by decide +kernel)
                                                    check14_77
                                                    check14_78)))
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 136515984860949097373970) (p := 79) (b := 10784762804014978692543630) rfl rfl (by decide +kernel)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 10784762804014978692543630) (p := 83) (b := 895135312733243231481121290) rfl rfl (by decide +kernel)
                                                  check14_79
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 3) (a := 10784762804014978692543630) (p := 89) (b := 959843889557333103636383070) rfl rfl (by decide +kernel)
                                                    check14_80
                                                    check14_81))
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 4) (a := 136515984860949097373970) (p := 83) (b := 11330826743458775082039510) rfl rfl (by decide +kernel)
                                                  check14_82
                                                  check14_83)))
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 5) (a := 1922760350154212639070) (p := 73) (b := 140361505561257522652110) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 140361505561257522652110) (p := 79) (b := 11088558939339344289516690) rfl rfl (by decide +kernel)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 11088558939339344289516690) (p := 83) (b := 920350391965165576029885270) rfl rfl (by decide +kernel)
                                                  check14_84
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 3) (a := 11088558939339344289516690) (p := 89) (b := 986881745601201641766985410) rfl rfl (by decide +kernel)
                                                    check14_85
                                                    check14_86))
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 4) (a := 140361505561257522652110) (p := 83) (b := 11650004961584374380125130) rfl rfl (by decide +kernel)
                                                  check14_87
                                                  check14_88))
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 5) (a := 1922760350154212639070) (p := 79) (b := 151898067662182798486530) rfl rfl (by decide +kernel)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 4) (a := 151898067662182798486530) (p := 83) (b := 12607539615961172274381990) rfl rfl (by decide +kernel)
                                                  check14_89
                                                  check14_90)
                                                check14_91)))))
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 6) (a := 32589158477190044730) (p := 61) (b := 1987938667108592728530) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 5) (a := 1987938667108592728530) (p := 67) (b := 133191890696275712811510) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 4) (a := 133191890696275712811510) (p := 71) (b := 9456624239435575609617210) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 3) (a := 9456624239435575609617210) (p := 73) (b := 690333569478797019502056330) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 2) (a := 690333569478797019502056330) (p := 79) (b := 54536351988824964540662450070) rfl rfl (by decide +kernel)
                                                check14_92
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 2) (a := 690333569478797019502056330) (p := 83) (b := 57297686266740152618670675390) rfl rfl (by decide +kernel)
                                                  check14_93
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 2) (a := 690333569478797019502056330) (p := 89) (b := 61439687683612934735683013370) rfl rfl (by decide +kernel)
                                                    check14_94
                                                    check14_95)))
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 9456624239435575609617210) (p := 79) (b := 747073314915410473159759590) rfl rfl (by decide +kernel)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 2) (a := 747073314915410473159759590) (p := 83) (b := 62007085137979069272260045970) rfl rfl (by decide +kernel)
                                                  check14_96
                                                  check14_97)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 9456624239435575609617210) (p := 83) (b := 784899811873152775598228430) rfl rfl (by decide +kernel)
                                                  check14_98
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 3) (a := 9456624239435575609617210) (p := 89) (b := 841639557309766229255931690) rfl rfl (by decide +kernel)
                                                    check14_99
                                                    (joinCached (rows := rows14) (bound := cap14) (i := 24) (k := 3) (a := 9456624239435575609617210) (p := 97) (b := 917292551225250834132869370) rfl rfl (by decide +kernel)
                                                      check14_100
                                                      check14_101)))))
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 133191890696275712811510) (p := 73) (b := 9723008020828127035240230) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 9723008020828127035240230) (p := 79) (b := 768117633645422035783978170) rfl rfl (by decide +kernel)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 2) (a := 768117633645422035783978170) (p := 83) (b := 63753763592570028970070188110) rfl rfl (by decide +kernel)
                                                  check14_102
                                                  check14_103)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 9723008020828127035240230) (p := 83) (b := 807009665728734543924939090) rfl rfl (by decide +kernel)
                                                  check14_104
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 3) (a := 9723008020828127035240230) (p := 89) (b := 865347713853703306136380470) rfl rfl (by decide +kernel)
                                                    check14_105
                                                    check14_106)))
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 133191890696275712811510) (p := 79) (b := 10522159365005781312109290) rfl rfl (by decide +kernel)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 10522159365005781312109290) (p := 83) (b := 873339227295479848905071070) rfl rfl (by decide +kernel)
                                                  check14_107
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 3) (a := 10522159365005781312109290) (p := 89) (b := 936472183485514536777726810) rfl rfl (by decide +kernel)
                                                    check14_108
                                                    check14_109))
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 4) (a := 133191890696275712811510) (p := 83) (b := 11054926927790884163355330) rfl rfl (by decide +kernel)
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 3) (a := 11054926927790884163355330) (p := 89) (b := 983888496573388690538624370) rfl rfl (by decide +kernel)
                                                    check14_110
                                                    check14_111)
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 4) (a := 133191890696275712811510) (p := 89) (b := 11854078271968538440224390) rfl rfl (by decide +kernel)
                                                    check14_112
                                                    check14_113)))))
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 1987938667108592728530) (p := 71) (b := 141143645364710083725630) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 141143645364710083725630) (p := 73) (b := 10303486111623836111970990) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 10303486111623836111970990) (p := 79) (b := 813975402818283052845708210) rfl rfl (by decide +kernel)
                                                check14_114
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 10303486111623836111970990) (p := 83) (b := 855189347264778397293592170) rfl rfl (by decide +kernel)
                                                  check14_115
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 3) (a := 10303486111623836111970990) (p := 89) (b := 917010263934521413965418110) rfl rfl (by decide +kernel)
                                                    check14_116
                                                    check14_117)))
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 141143645364710083725630) (p := 79) (b := 11150347983812096614324770) rfl rfl (by decide +kernel)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 11150347983812096614324770) (p := 83) (b := 925478882656404018988955910) rfl rfl (by decide +kernel)
                                                  check14_118
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 3) (a := 11150347983812096614324770) (p := 89) (b := 992380970559276598674904530) rfl rfl (by decide +kernel)
                                                    check14_119
                                                    check14_120))
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 4) (a := 141143645364710083725630) (p := 83) (b := 11714922565270936949227290) rfl rfl (by decide +kernel)
                                                  check14_121
                                                  check14_122)))
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 5) (a := 1987938667108592728530) (p := 73) (b := 145119522698927269182690) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 145119522698927269182690) (p := 79) (b := 11464442293215254265432510) rfl rfl (by decide +kernel)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 11464442293215254265432510) (p := 83) (b := 951548710336866104030898330) rfl rfl (by decide +kernel)
                                                  check14_123
                                                  check14_124)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 4) (a := 145119522698927269182690) (p := 83) (b := 12044920384010963342163270) rfl rfl (by decide +kernel)
                                                  check14_125
                                                  check14_126))
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 5) (a := 1987938667108592728530) (p := 79) (b := 157047154701578825553870) rfl rfl (by decide +kernel)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 4) (a := 157047154701578825553870) (p := 83) (b := 13034913840231042520971210) rfl rfl (by decide +kernel)
                                                  check14_127
                                                  check14_128)
                                                check14_129))))
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 6) (a := 32589158477190044730) (p := 67) (b := 2183473617971732996910) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 2183473617971732996910) (p := 71) (b := 155026626875993042780610) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 155026626875993042780610) (p := 73) (b := 11316943761947492122984530) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 11316943761947492122984530) (p := 79) (b := 894038557193851877715777870) rfl rfl (by decide +kernel)
                                                check14_130
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 11316943761947492122984530) (p := 83) (b := 939306332241641846207715990) rfl rfl (by decide +kernel)
                                                  check14_131
                                                  check14_132))
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 155026626875993042780610) (p := 79) (b := 12247103523203450379668190) rfl rfl (by decide +kernel)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 12247103523203450379668190) (p := 83) (b := 1016509592425886381512459770) rfl rfl (by decide +kernel)
                                                  check14_133
                                                  check14_134)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 4) (a := 155026626875993042780610) (p := 83) (b := 12867210030707422550790630) rfl rfl (by decide +kernel)
                                                  check14_135
                                                  check14_136)))
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 5) (a := 2183473617971732996910) (p := 73) (b := 159393574111936508774430) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 159393574111936508774430) (p := 79) (b := 12592092354842984193179970) rfl rfl (by decide +kernel)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 12592092354842984193179970) (p := 83) (b := 1045143665451967688033937510) rfl rfl (by decide +kernel)
                                                  check14_137
                                                  check14_138)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 4) (a := 159393574111936508774430) (p := 83) (b := 13229666651290730228277690) rfl rfl (by decide +kernel)
                                                  check14_139
                                                  check14_140))
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 5) (a := 2183473617971732996910) (p := 79) (b := 172494415819766906755890) rfl rfl (by decide +kernel)
                                                check14_141
                                                check14_142)))
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 6) (a := 32589158477190044730) (p := 71) (b := 2313830251880493175830) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 5) (a := 2313830251880493175830) (p := 73) (b := 168909608387276001835590) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 168909608387276001835590) (p := 79) (b := 13343859062594804145011610) rfl rfl (by decide +kernel)
                                                check14_143
                                                check14_144)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 5) (a := 2313830251880493175830) (p := 79) (b := 182792589898558960890570) rfl rfl (by decide +kernel)
                                                check14_145
                                                check14_146))
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 6) (a := 32589158477190044730) (p := 73) (b := 2379008568834873265290) rfl rfl (by decide +kernel)
                                              check14_147
                                              check14_148)))))
                                    (joinCached (rows := rows14) (bound := cap14) (i := 16) (k := 7) (a := 614889782588491410) (p := 59) (b := 36278497172720993190) rfl rfl (by decide +kernel)
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 6) (a := 36278497172720993190) (p := 61) (b := 2212988327535980584590) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 5) (a := 2212988327535980584590) (p := 67) (b := 148270217944910699167530) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 4) (a := 148270217944910699167530) (p := 71) (b := 10527185474088659640894630) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 3) (a := 10527185474088659640894630) (p := 73) (b := 768484539608472153785307990) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 2) (a := 768484539608472153785307990) (p := 79) (b := 60710278629069300149039331210) rfl rfl (by decide +kernel)
                                                check14_149
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 2) (a := 768484539608472153785307990) (p := 83) (b := 63784216787503188764180563170) rfl rfl (by decide +kernel)
                                                  check14_150
                                                  check14_151))
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 10527185474088659640894630) (p := 79) (b := 831647652453004111630675770) rfl rfl (by decide +kernel)
                                                check14_152
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 10527185474088659640894630) (p := 83) (b := 873756394349358750194254290) rfl rfl (by decide +kernel)
                                                  check14_153
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 3) (a := 10527185474088659640894630) (p := 89) (b := 936919507193890708039622070) rfl rfl (by decide +kernel)
                                                    check14_154
                                                    check14_155))))
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 148270217944910699167530) (p := 73) (b := 10823725909978481039229690) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 10823725909978481039229690) (p := 79) (b := 855074346888300002099145510) rfl rfl (by decide +kernel)
                                                check14_156
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 10823725909978481039229690) (p := 83) (b := 898369250528213926256064270) rfl rfl (by decide +kernel)
                                                  check14_157
                                                  (joinCached (rows := rows14) (bound := cap14) (i := 23) (k := 3) (a := 10823725909978481039229690) (p := 89) (b := 963311605988084812491442410) rfl rfl (by decide +kernel)
                                                    check14_158
                                                    check14_159)))
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 148270217944910699167530) (p := 79) (b := 11713347217647945234234870) rfl rfl (by decide +kernel)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 11713347217647945234234870) (p := 83) (b := 972207819064779454441494210) rfl rfl (by decide +kernel)
                                                  check14_160
                                                  check14_161)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 4) (a := 148270217944910699167530) (p := 83) (b := 12306428089427588030904990) rfl rfl (by decide +kernel)
                                                  check14_162
                                                  check14_163))))
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 2212988327535980584590) (p := 71) (b := 157122171255054621505890) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 157122171255054621505890) (p := 73) (b := 11469918501618987369929970) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 11469918501618987369929970) (p := 79) (b := 906123561627900002224467630) rfl rfl (by decide +kernel)
                                                check14_164
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 11469918501618987369929970) (p := 83) (b := 952003235634375951704187510) rfl rfl (by decide +kernel)
                                                  check14_165
                                                  check14_166))
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 157122171255054621505890) (p := 79) (b := 12412651529149315098965310) rfl rfl (by decide +kernel)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 12412651529149315098965310) (p := 83) (b := 1030250076919393153214120730) rfl rfl (by decide +kernel)
                                                  check14_167
                                                  check14_168)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 4) (a := 157122171255054621505890) (p := 83) (b := 13041140214169533584988870) rfl rfl (by decide +kernel)
                                                  check14_169
                                                  check14_170)))
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 5) (a := 2212988327535980584590) (p := 73) (b := 161548147910126582675070) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 161548147910126582675070) (p := 79) (b := 12762303684900000031330530) rfl rfl (by decide +kernel)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 12762303684900000031330530) (p := 83) (b := 1059271205846700002600433990) rfl rfl (by decide +kernel)
                                                  check14_171
                                                  check14_172)
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 4) (a := 161548147910126582675070) (p := 83) (b := 13408496276540506362030810) rfl rfl (by decide +kernel)
                                                  check14_173
                                                  check14_174))
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 5) (a := 2212988327535980584590) (p := 79) (b := 174826077875342466182610) rfl rfl (by decide +kernel)
                                                check14_175
                                                check14_176))))
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 6) (a := 36278497172720993190) (p := 67) (b := 2430659310572306543730) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 2430659310572306543730) (p := 71) (b := 172576811050633764604830) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 172576811050633764604830) (p := 73) (b := 12598107206696264816152590) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 12598107206696264816152590) (p := 79) (b := 995250469329004920476054610) rfl rfl (by decide +kernel)
                                                check14_177
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 12598107206696264816152590) (p := 83) (b := 1045642898155789979740664970) rfl rfl (by decide +kernel)
                                                  check14_178
                                                  check14_179))
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 172576811050633764604830) (p := 79) (b := 13633568073000067403781570) rfl rfl (by decide +kernel)
                                                check14_180
                                                check14_181))
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 5) (a := 2430659310572306543730) (p := 73) (b := 177438129671778377692290) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 177438129671778377692290) (p := 79) (b := 14017612244070491837690910) rfl rfl (by decide +kernel)
                                                check14_182
                                                check14_183)
                                              check14_184))
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 6) (a := 36278497172720993190) (p := 71) (b := 2575773299263190516490) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 5) (a := 2575773299263190516490) (p := 73) (b := 188031450846212907703770) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 188031450846212907703770) (p := 79) (b := 14854484616850819708597830) rfl rfl (by decide +kernel)
                                                check14_185
                                                check14_186)
                                              check14_187)
                                            check14_188)))
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 7) (a := 614889782588491410) (p := 61) (b := 37508276737897976010) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 6) (a := 37508276737897976010) (p := 67) (b := 2513054541439164392670) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 2513054541439164392670) (p := 71) (b := 178426872442180671879570) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 178426872442180671879570) (p := 73) (b := 13025161688279189047208610) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 13025161688279189047208610) (p := 79) (b := 1028987773374055934729480190) rfl rfl (by decide +kernel)
                                                check14_189
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 13025161688279189047208610) (p := 83) (b := 1081088420127172690918314630) rfl rfl (by decide +kernel)
                                                  check14_190
                                                  check14_191))
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 178426872442180671879570) (p := 79) (b := 14095722922932273078486030) rfl rfl (by decide +kernel)
                                                check14_192
                                                check14_193))
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 5) (a := 2513054541439164392670) (p := 73) (b := 183452981525059000664910) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 183452981525059000664910) (p := 79) (b := 14492785540479661052527890) rfl rfl (by decide +kernel)
                                                check14_194
                                                check14_195)
                                              check14_196))
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 6) (a := 37508276737897976010) (p := 71) (b := 2663087648390756296710) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 5) (a := 2663087648390756296710) (p := 73) (b := 194405398332525209659830) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 194405398332525209659830) (p := 79) (b := 15358026468269491563126570) rfl rfl (by decide +kernel)
                                                check14_197
                                                check14_198)
                                              check14_199)
                                            check14_200))
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 7) (a := 614889782588491410) (p := 67) (b := 41197615433428924470) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 6) (a := 41197615433428924470) (p := 71) (b := 2925030695773453637370) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 5) (a := 2925030695773453637370) (p := 73) (b := 213527240791462115528010) rfl rfl (by decide +kernel)
                                              check14_201
                                              check14_202)
                                            check14_203)
                                          check14_204))))
                                  (joinCached (rows := rows14) (bound := cap14) (i := 15) (k := 8) (a := 13082761331670030) (p := 53) (b := 693386350578511590) rfl rfl (by decide +kernel)
                                    (joinCached (rows := rows14) (bound := cap14) (i := 16) (k := 7) (a := 693386350578511590) (p := 59) (b := 40909794684132183810) rfl rfl (by decide +kernel)
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 6) (a := 40909794684132183810) (p := 61) (b := 2495497475732063212410) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 5) (a := 2495497475732063212410) (p := 67) (b := 167198330874048235231470) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 4) (a := 167198330874048235231470) (p := 71) (b := 11871081492057424701434370) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 3) (a := 11871081492057424701434370) (p := 73) (b := 866588948920192003204709010) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 2) (a := 866588948920192003204709010) (p := 79) (b := 68460526964695168253172011790) rfl rfl (by decide +kernel)
                                                check14_205
                                                check14_206)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 11871081492057424701434370) (p := 79) (b := 937815437872536551413315230) rfl rfl (by decide +kernel)
                                                check14_207
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 11871081492057424701434370) (p := 83) (b := 985299763840766250219052710) rfl rfl (by decide +kernel)
                                                  check14_208
                                                  check14_209)))
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 167198330874048235231470) (p := 73) (b := 12205478153805521171897310) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 12205478153805521171897310) (p := 79) (b := 964232774150636172579887490) rfl rfl (by decide +kernel)
                                                check14_210
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 12205478153805521171897310) (p := 83) (b := 1013054686765858257267476730) rfl rfl (by decide +kernel)
                                                  check14_211
                                                  check14_212))
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 167198330874048235231470) (p := 79) (b := 13208668139049810583286130) rfl rfl (by decide +kernel)
                                                check14_213
                                                check14_214)))
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 2495497475732063212410) (p := 71) (b := 177180320776976488081110) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 177180320776976488081110) (p := 73) (b := 12934163416719283629921030) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 12934163416719283629921030) (p := 79) (b := 1021798909920823406763761370) rfl rfl (by decide +kernel)
                                                check14_215
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 12934163416719283629921030) (p := 83) (b := 1073535563587700541283445490) rfl rfl (by decide +kernel)
                                                  check14_216
                                                  check14_217))
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 177180320776976488081110) (p := 79) (b := 13997245341381142558407690) rfl rfl (by decide +kernel)
                                                check14_218
                                                check14_219))
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 5) (a := 2495497475732063212410) (p := 73) (b := 182171315728440614505930) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 182171315728440614505930) (p := 79) (b := 14391533942546808545968470) rfl rfl (by decide +kernel)
                                                check14_220
                                                check14_221)
                                              check14_222)))
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 6) (a := 40909794684132183810) (p := 67) (b := 2740956243836856315270) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 2740956243836856315270) (p := 71) (b := 194607893312416798384170) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 194607893312416798384170) (p := 73) (b := 14206376211806426282044410) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 14206376211806426282044410) (p := 79) (b := 1122303720732707676281508390) rfl rfl (by decide +kernel)
                                                check14_223
                                                check14_224)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 194607893312416798384170) (p := 79) (b := 15374023571680927072349430) rfl rfl (by decide +kernel)
                                                check14_225
                                                check14_226))
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 5) (a := 2740956243836856315270) (p := 73) (b := 200089805800090511014710) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 200089805800090511014710) (p := 79) (b := 15807094658207150370162090) rfl rfl (by decide +kernel)
                                                check14_227
                                                check14_228)
                                              check14_229))
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 6) (a := 40909794684132183810) (p := 71) (b := 2904595422573385050510) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 5) (a := 2904595422573385050510) (p := 73) (b := 212035465847857108687230) rfl rfl (by decide +kernel)
                                              check14_230
                                              check14_231)
                                            check14_232)))
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 7) (a := 693386350578511590) (p := 61) (b := 42296567385289206990) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 6) (a := 42296567385289206990) (p := 67) (b := 2833870014814376868330) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 2833870014814376868330) (p := 71) (b := 201204771051820757651430) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 201204771051820757651430) (p := 73) (b := 14687948286782915308554390) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 14687948286782915308554390) (p := 79) (b := 1160347914655850309375796810) rfl rfl (by decide +kernel)
                                                check14_233
                                                check14_234)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 201204771051820757651430) (p := 79) (b := 15895176913093839854462970) rfl rfl (by decide +kernel)
                                                check14_235
                                                check14_236))
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 5) (a := 2833870014814376868330) (p := 73) (b := 206872511081449511388090) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 206872511081449511388090) (p := 79) (b := 16342928375434511399659110) rfl rfl (by decide +kernel)
                                                check14_237
                                                check14_238)
                                              check14_239))
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 6) (a := 42296567385289206990) (p := 71) (b := 3003056284355533696290) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 5) (a := 3003056284355533696290) (p := 73) (b := 219223108757953959829170) rfl rfl (by decide +kernel)
                                              check14_240
                                              check14_241)
                                            check14_242))
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 7) (a := 693386350578511590) (p := 67) (b := 46456885488760276530) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 6) (a := 46456885488760276530) (p := 71) (b := 3298438869701979633630) rfl rfl (by decide +kernel)
                                            check14_243
                                            check14_244)
                                          check14_245)))
                                    (joinCached (rows := rows14) (bound := cap14) (i := 16) (k := 8) (a := 13082761331670030) (p := 59) (b := 771882918568531770) rfl rfl (by decide +kernel)
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 7) (a := 771882918568531770) (p := 61) (b := 47084858032680437970) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 6) (a := 47084858032680437970) (p := 67) (b := 3154685488189589343990) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 3154685488189589343990) (p := 71) (b := 223982669661460843423290) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 223982669661460843423290) (p := 73) (b := 16350734885286641569900170) rfl rfl (by decide +kernel)
                                              check14_246
                                              check14_247)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 5) (a := 3154685488189589343990) (p := 73) (b := 230292040637840022111270) rfl rfl (by decide +kernel)
                                              check14_248
                                              check14_249))
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 6) (a := 47084858032680437970) (p := 71) (b := 3343024920320311095870) rfl rfl (by decide +kernel)
                                            check14_250
                                            check14_251))
                                        check14_252)
                                      check14_253)))
                                (joinCached (rows := rows14) (bound := cap14) (i := 14) (k := 9) (a := 304250263527210) (p := 47) (b := 14299762385778870) rfl rfl (by decide +kernel)
                                  (joinCached (rows := rows14) (bound := cap14) (i := 15) (k := 8) (a := 14299762385778870) (p := 53) (b := 757887406446280110) rfl rfl (by decide +kernel)
                                    (joinCached (rows := rows14) (bound := cap14) (i := 16) (k := 7) (a := 757887406446280110) (p := 59) (b := 44715356980330526490) rfl rfl (by decide +kernel)
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 6) (a := 44715356980330526490) (p := 61) (b := 2727636775800162115890) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 5) (a := 2727636775800162115890) (p := 67) (b := 182751663978610861764630) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 4) (a := 182751663978610861764630) (p := 71) (b := 12975368142481371185288730) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 3) (a := 12975368142481371185288730) (p := 73) (b := 947201874401140096526077290) rfl rfl (by decide +kernel)
                                              check14_254
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 12975368142481371185288730) (p := 79) (b := 1025054083256028323637809670) rfl rfl (by decide +kernel)
                                                check14_255
                                                (joinCached (rows := rows14) (bound := cap14) (i := 22) (k := 3) (a := 12975368142481371185288730) (p := 83) (b := 1076955555825953808378964590) rfl rfl (by decide +kernel)
                                                  check14_256
                                                  check14_257)))
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 182751663978610861764630) (p := 73) (b := 13340871470438592908817990) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 13340871470438592908817990) (p := 79) (b := 1053928846164648839796621210) rfl rfl (by decide +kernel)
                                                check14_258
                                                check14_259)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 182751663978610861764630) (p := 79) (b := 14437381454310258079405770) rfl rfl (by decide +kernel)
                                                check14_260
                                                check14_261)))
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 2727636775800162115890) (p := 71) (b := 193662211081811510228190) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 193662211081811510228190) (p := 73) (b := 14137341408972240246657870) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 14137341408972240246657870) (p := 79) (b := 1116849971308806979485971730) rfl rfl (by decide +kernel)
                                                check14_262
                                                check14_263)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 193662211081811510228190) (p := 79) (b := 15299314675463109308027010) rfl rfl (by decide +kernel)
                                                check14_264
                                                check14_265))
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 5) (a := 2727636775800162115890) (p := 73) (b := 199117484633411834459970) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 199117484633411834459970) (p := 79) (b := 15730281286039534922337630) rfl rfl (by decide +kernel)
                                                check14_266
                                                check14_267)
                                              check14_268)))
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 6) (a := 44715356980330526490) (p := 67) (b := 2995928917682145274830) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 2995928917682145274830) (p := 71) (b := 212710953155432314512930) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 212710953155432314512930) (p := 73) (b := 15527899580346558959443890) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 15527899580346558959443890) (p := 79) (b := 1226704066847378157796067310) rfl rfl (by decide +kernel)
                                                check14_269
                                                check14_270)
                                              check14_271)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 5) (a := 2995928917682145274830) (p := 73) (b := 218702810990796605062590) rfl rfl (by decide +kernel)
                                              check14_272
                                              check14_273))
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 6) (a := 44715356980330526490) (p := 71) (b := 3174790345603467380790) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 5) (a := 3174790345603467380790) (p := 73) (b := 231759695229053118797670) rfl rfl (by decide +kernel)
                                              check14_274
                                              check14_275)
                                            check14_276)))
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 7) (a := 757887406446280110) (p := 61) (b := 46231131793223086710) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 6) (a := 46231131793223086710) (p := 67) (b := 3097485830145946809570) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 3097485830145946809570) (p := 71) (b := 219921493940362223479470) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 219921493940362223479470) (p := 73) (b := 16054269057646442314001310) rfl rfl (by decide +kernel)
                                              check14_277
                                              check14_278)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 5) (a := 3097485830145946809570) (p := 73) (b := 226116465600654117098610) rfl rfl (by decide +kernel)
                                              check14_279
                                              check14_280))
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 6) (a := 46231131793223086710) (p := 71) (b := 3282410357318839156410) rfl rfl (by decide +kernel)
                                            check14_281
                                            check14_282))
                                        check14_283))
                                    (joinCached (rows := rows14) (bound := cap14) (i := 16) (k := 8) (a := 14299762385778870) (p := 59) (b := 843685980760953330) rfl rfl (by decide +kernel)
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 7) (a := 843685980760953330) (p := 61) (b := 51464844826418153130) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 6) (a := 51464844826418153130) (p := 67) (b := 3448144603370016259710) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 3448144603370016259710) (p := 71) (b := 244818266839271154439410) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 244818266839271154439410) (p := 73) (b := 17871733479266794274076930) rfl rfl (by decide +kernel)
                                              check14_284
                                              check14_285)
                                            check14_286)
                                          check14_287)
                                        check14_288)
                                      check14_289))
                                  (joinCached (rows := rows14) (bound := cap14) (i := 15) (k := 9) (a := 304250263527210) (p := 53) (b := 16125263966942130) rfl rfl (by decide +kernel)
                                    (joinCached (rows := rows14) (bound := cap14) (i := 16) (k := 8) (a := 16125263966942130) (p := 59) (b := 951390574049585670) rfl rfl (by decide +kernel)
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 7) (a := 951390574049585670) (p := 61) (b := 58034825017024725870) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 6) (a := 58034825017024725870) (p := 67) (b := 3888333276140656633290) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 3888333276140656633290) (p := 71) (b := 276071662605986620963590) rfl rfl (by decide +kernel)
                                            check14_290
                                            check14_291)
                                          check14_292)
                                        check14_293)
                                      check14_294)
                                    check14_295)))
                              (joinCached (rows := rows14) (bound := cap14) (i := 13) (k := 10) (a := 7420738134810) (p := 43) (b := 319091739796830) rfl rfl (by decide +kernel)
                                (joinCached (rows := rows14) (bound := cap14) (i := 14) (k := 9) (a := 319091739796830) (p := 47) (b := 14997311770451010) rfl rfl (by decide +kernel)
                                  (joinCached (rows := rows14) (bound := cap14) (i := 15) (k := 8) (a := 14997311770451010) (p := 53) (b := 794857523833903530) rfl rfl (by decide +kernel)
                                    (joinCached (rows := rows14) (bound := cap14) (i := 16) (k := 7) (a := 794857523833903530) (p := 59) (b := 46896593906200308270) rfl rfl (by decide +kernel)
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 6) (a := 46896593906200308270) (p := 61) (b := 2860692228278218804470) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 5) (a := 2860692228278218804470) (p := 67) (b := 191666379294640659899490) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 4) (a := 191666379294640659899490) (p := 71) (b := 13608312929919486852863790) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 3) (a := 13608312929919486852863790) (p := 73) (b := 993406843884122540259056670) rfl rfl (by decide +kernel)
                                              check14_296
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 13608312929919486852863790) (p := 79) (b := 1075056721463639461376239410) rfl rfl (by decide +kernel)
                                                check14_297
                                                check14_298))
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 191666379294640659899490) (p := 73) (b := 13991645688508768172662770) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 13991645688508768172662770) (p := 79) (b := 1105340009392192685640358830) rfl rfl (by decide +kernel)
                                                check14_299
                                                check14_300)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 191666379294640659899490) (p := 79) (b := 15141643964276612132059710) rfl rfl (by decide +kernel)
                                                check14_301
                                                check14_302)))
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 2860692228278218804470) (p := 71) (b := 203109148207753535117370) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 203109148207753535117370) (p := 73) (b := 14826967819166008063568010) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 14826967819166008063568010) (p := 79) (b := 1171330457714114637021872790) rfl rfl (by decide +kernel)
                                                check14_303
                                                check14_304)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 4) (a := 203109148207753535117370) (p := 79) (b := 16045622708412529274272230) rfl rfl (by decide +kernel)
                                                check14_305
                                                check14_306))
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 5) (a := 2860692228278218804470) (p := 73) (b := 208830532664309972726310) rfl rfl (by decide +kernel)
                                              check14_307
                                              check14_308)))
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 6) (a := 46896593906200308270) (p := 67) (b := 3142071791715420654090) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 3142071791715420654090) (p := 71) (b := 223087097211794866440390) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 223087097211794866440390) (p := 73) (b := 16285358096461025250148470) rfl rfl (by decide +kernel)
                                              check14_309
                                              check14_310)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 5) (a := 3142071791715420654090) (p := 73) (b := 229371240795225707748570) rfl rfl (by decide +kernel)
                                              check14_311
                                              check14_312))
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 6) (a := 46896593906200308270) (p := 71) (b := 3329658167340221887170) rfl rfl (by decide +kernel)
                                            check14_313
                                            check14_314)))
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 7) (a := 794857523833903530) (p := 61) (b := 48486308953868115330) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 6) (a := 48486308953868115330) (p := 67) (b := 3248582699909163727110) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 3248582699909163727110) (p := 71) (b := 230649371693550624624810) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 230649371693550624624810) (p := 73) (b := 16837404133629195597611130) rfl rfl (by decide +kernel)
                                              check14_315
                                              check14_316)
                                            check14_317)
                                          check14_318)
                                        check14_319))
                                    (joinCached (rows := rows14) (bound := cap14) (i := 16) (k := 8) (a := 14997311770451010) (p := 59) (b := 884841394456609590) rfl rfl (by decide +kernel)
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 7) (a := 884841394456609590) (p := 61) (b := 53975325061853184990) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 6) (a := 53975325061853184990) (p := 67) (b := 3616346779144163394330) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 3616346779144163394330) (p := 71) (b := 256760621319235600997430) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 256760621319235600997430) (p := 73) (b := 18743525356304198872812390) rfl rfl (by decide +kernel)
                                              check14_320
                                              check14_321)
                                            check14_322)
                                          check14_323)
                                        check14_324)
                                      check14_325))
                                  (joinCached (rows := rows14) (bound := cap14) (i := 15) (k := 9) (a := 319091739796830) (p := 53) (b := 16911862209231990) rfl rfl (by decide +kernel)
                                    (joinCached (rows := rows14) (bound := cap14) (i := 16) (k := 8) (a := 16911862209231990) (p := 59) (b := 997799870344687410) rfl rfl (by decide +kernel)
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 7) (a := 997799870344687410) (p := 61) (b := 60865792091025932010) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 6) (a := 60865792091025932010) (p := 67) (b := 4078008070098737444670) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 4078008070098737444670) (p := 71) (b := 289538572977010358571570) rfl rfl (by decide +kernel)
                                            check14_326
                                            check14_327)
                                          check14_328)
                                        check14_329)
                                      check14_330)
                                    check14_331))
                                (joinCached (rows := rows14) (bound := cap14) (i := 14) (k := 10) (a := 7420738134810) (p := 47) (b := 348774692336070) rfl rfl (by decide +kernel)
                                  (joinCached (rows := rows14) (bound := cap14) (i := 15) (k := 9) (a := 348774692336070) (p := 53) (b := 18485058693811710) rfl rfl (by decide +kernel)
                                    (joinCached (rows := rows14) (bound := cap14) (i := 16) (k := 8) (a := 18485058693811710) (p := 59) (b := 1090618462934890890) rfl rfl (by decide +kernel)
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 7) (a := 1090618462934890890) (p := 61) (b := 66527726239028344290) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 6) (a := 66527726239028344290) (p := 67) (b := 4457357658014899067430) rfl rfl (by decide +kernel)
                                          check14_332
                                          check14_333)
                                        check14_334)
                                      check14_335)
                                    check14_336)
                                  check14_337)))
                            (joinCached (rows := rows14) (bound := cap14) (i := 12) (k := 11) (a := 200560490130) (p := 41) (b := 8222980095330) rfl rfl (by decide +kernel)
                              (joinCached (rows := rows14) (bound := cap14) (i := 13) (k := 10) (a := 8222980095330) (p := 43) (b := 353588144099190) rfl rfl (by decide +kernel)
                                (joinCached (rows := rows14) (bound := cap14) (i := 14) (k := 9) (a := 353588144099190) (p := 47) (b := 16618642772661930) rfl rfl (by decide +kernel)
                                  (joinCached (rows := rows14) (bound := cap14) (i := 15) (k := 8) (a := 16618642772661930) (p := 53) (b := 880788066951082290) rfl rfl (by decide +kernel)
                                    (joinCached (rows := rows14) (bound := cap14) (i := 16) (k := 7) (a := 880788066951082290) (p := 59) (b := 51966495950113855110) rfl rfl (by decide +kernel)
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 6) (a := 51966495950113855110) (p := 61) (b := 3169956252956945161710) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 5) (a := 3169956252956945161710) (p := 67) (b := 212387068948115325834570) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 4) (a := 212387068948115325834570) (p := 71) (b := 15079481895316188134254470) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 3) (a := 15079481895316188134254470) (p := 73) (b := 1100802178358081733800576310) rfl rfl (by decide +kernel)
                                              check14_338
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 15079481895316188134254470) (p := 79) (b := 1191279069729978862606103130) rfl rfl (by decide +kernel)
                                                check14_339
                                                check14_340))
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 212387068948115325834570) (p := 73) (b := 15504256033212418785923610) rfl rfl (by decide +kernel)
                                              (joinCached (rows := rows14) (bound := cap14) (i := 21) (k := 3) (a := 15504256033212418785923610) (p := 79) (b := 1224836226623781084087965190) rfl rfl (by decide +kernel)
                                                check14_341
                                                check14_342)
                                              check14_343))
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 3169956252956945161710) (p := 71) (b := 225066893959943106481410) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 225066893959943106481410) (p := 73) (b := 16429883259075846773142930) rfl rfl (by decide +kernel)
                                              check14_344
                                              check14_345)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 5) (a := 3169956252956945161710) (p := 73) (b := 231406806465856996804830) rfl rfl (by decide +kernel)
                                              check14_346
                                              check14_347)))
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 6) (a := 51966495950113855110) (p := 67) (b := 3481755228657628292370) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 3481755228657628292370) (p := 71) (b := 247204621234691608758270) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 247204621234691608758270) (p := 73) (b := 18045937350132487439353710) rfl rfl (by decide +kernel)
                                              check14_348
                                              check14_349)
                                            check14_350)
                                          check14_351))
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 7) (a := 880788066951082290) (p := 61) (b := 53728072084016019690) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 6) (a := 53728072084016019690) (p := 67) (b := 3599780829629073319230) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 3599780829629073319230) (p := 71) (b := 255584438903664205665330) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 255584438903664205665330) (p := 73) (b := 18657664039967487013569090) rfl rfl (by decide +kernel)
                                              check14_352
                                              check14_353)
                                            check14_354)
                                          check14_355)
                                        check14_356))
                                    (joinCached (rows := rows14) (bound := cap14) (i := 16) (k := 8) (a := 16618642772661930) (p := 59) (b := 980499923587053870) rfl rfl (by decide +kernel)
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 7) (a := 980499923587053870) (p := 61) (b := 59810495338810286070) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 6) (a := 59810495338810286070) (p := 67) (b := 4007303187700289166690) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 4007303187700289166690) (p := 71) (b := 284518526326720530834990) rfl rfl (by decide +kernel)
                                            check14_357
                                            check14_358)
                                          check14_359)
                                        check14_360)
                                      check14_361))
                                  (joinCached (rows := rows14) (bound := cap14) (i := 15) (k := 9) (a := 353588144099190) (p := 53) (b := 18740171637257070) rfl rfl (by decide +kernel)
                                    (joinCached (rows := rows14) (bound := cap14) (i := 16) (k := 8) (a := 18740171637257070) (p := 59) (b := 1105670126598167130) rfl rfl (by decide +kernel)
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 7) (a := 1105670126598167130) (p := 61) (b := 67445877722488194930) rfl rfl (by decide +kernel)
                                        check14_362
                                        check14_363)
                                      check14_364)
                                    check14_365))
                                check14_366)
                              check14_367))
                          (joinCached (rows := rows14) (bound := cap14) (i := 11) (k := 12) (a := 6469693230) (p := 37) (b := 239378649510) rfl rfl (by decide +kernel)
                            (joinCached (rows := rows14) (bound := cap14) (i := 12) (k := 11) (a := 239378649510) (p := 41) (b := 9814524629910) rfl rfl (by decide +kernel)
                              (joinCached (rows := rows14) (bound := cap14) (i := 13) (k := 10) (a := 9814524629910) (p := 43) (b := 422024559086130) rfl rfl (by decide +kernel)
                                (joinCached (rows := rows14) (bound := cap14) (i := 14) (k := 9) (a := 422024559086130) (p := 47) (b := 19835154277048110) rfl rfl (by decide +kernel)
                                  (joinCached (rows := rows14) (bound := cap14) (i := 15) (k := 8) (a := 19835154277048110) (p := 53) (b := 1051263176683549830) rfl rfl (by decide +kernel)
                                    (joinCached (rows := rows14) (bound := cap14) (i := 16) (k := 7) (a := 1051263176683549830) (p := 59) (b := 62024527424329439970) rfl rfl (by decide +kernel)
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 6) (a := 62024527424329439970) (p := 61) (b := 3783496172884095838170) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 5) (a := 3783496172884095838170) (p := 67) (b := 253494243583234421157390) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 4) (a := 253494243583234421157390) (p := 71) (b := 17998091294409643902174690) rfl rfl (by decide +kernel)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 3) (a := 17998091294409643902174690) (p := 73) (b := 1313860664491904004858752370) rfl rfl (by decide +kernel)
                                              check14_368
                                              check14_369)
                                            (joinCached (rows := rows14) (bound := cap14) (i := 20) (k := 4) (a := 253494243583234421157390) (p := 73) (b := 18505079781576112744489470) rfl rfl (by decide +kernel)
                                              check14_370
                                              check14_371))
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 3783496172884095838170) (p := 71) (b := 268628228274770804510070) rfl rfl (by decide +kernel)
                                            check14_372
                                            check14_373))
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 6) (a := 62024527424329439970) (p := 67) (b := 4155643337430072477990) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 4155643337430072477990) (p := 71) (b := 295050676957535145937290) rfl rfl (by decide +kernel)
                                            check14_374
                                            check14_375)
                                          check14_376))
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 7) (a := 1051263176683549830) (p := 61) (b := 64127053777696539630) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 6) (a := 64127053777696539630) (p := 67) (b := 4296512603105668155210) rfl rfl (by decide +kernel)
                                          check14_377
                                          check14_378)
                                        check14_379))
                                    (joinCached (rows := rows14) (bound := cap14) (i := 16) (k := 8) (a := 19835154277048110) (p := 59) (b := 1170274102345838490) rfl rfl (by decide +kernel)
                                      check14_380
                                      check14_381))
                                  check14_382)
                                check14_383)
                              check14_384)
                            check14_385))
                        (joinCached (rows := rows14) (bound := cap14) (i := 10) (k := 13) (a := 223092870) (p := 31) (b := 6915878970) rfl rfl (by decide +kernel)
                          (joinCached (rows := rows14) (bound := cap14) (i := 11) (k := 12) (a := 6915878970) (p := 37) (b := 255887521890) rfl rfl (by decide +kernel)
                            (joinCached (rows := rows14) (bound := cap14) (i := 12) (k := 11) (a := 255887521890) (p := 41) (b := 10491388397490) rfl rfl (by decide +kernel)
                              (joinCached (rows := rows14) (bound := cap14) (i := 13) (k := 10) (a := 10491388397490) (p := 43) (b := 451129701092070) rfl rfl (by decide +kernel)
                                (joinCached (rows := rows14) (bound := cap14) (i := 14) (k := 9) (a := 451129701092070) (p := 47) (b := 21203095951327290) rfl rfl (by decide +kernel)
                                  (joinCached (rows := rows14) (bound := cap14) (i := 15) (k := 8) (a := 21203095951327290) (p := 53) (b := 1123764085420346370) rfl rfl (by decide +kernel)
                                    (joinCached (rows := rows14) (bound := cap14) (i := 16) (k := 7) (a := 1123764085420346370) (p := 59) (b := 66302081039800435830) rfl rfl (by decide +kernel)
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 6) (a := 66302081039800435830) (p := 61) (b := 4044426943427826585630) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 5) (a := 4044426943427826585630) (p := 67) (b := 270976605209664381237210) rfl rfl (by decide +kernel)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 4) (a := 270976605209664381237210) (p := 71) (b := 19239338969886171067841910) rfl rfl (by decide +kernel)
                                            check14_386
                                            check14_387)
                                          (joinCached (rows := rows14) (bound := cap14) (i := 19) (k := 5) (a := 4044426943427826585630) (p := 71) (b := 287154312983375687579730) rfl rfl (by decide +kernel)
                                            check14_388
                                            check14_389))
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 6) (a := 66302081039800435830) (p := 67) (b := 4442239429666629200610) rfl rfl (by decide +kernel)
                                          check14_390
                                          check14_391))
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 7) (a := 1123764085420346370) (p := 61) (b := 68549609210641128570) rfl rfl (by decide +kernel)
                                        check14_392
                                        check14_393))
                                    check14_394)
                                  check14_395)
                                check14_396)
                              check14_397)
                            check14_398)
                          check14_399))
                      (joinCached (rows := rows14) (bound := cap14) (i := 9) (k := 14) (a := 9699690) (p := 29) (b := 281291010) rfl rfl (by decide +kernel)
                        (joinCached (rows := rows14) (bound := cap14) (i := 10) (k := 13) (a := 281291010) (p := 31) (b := 8720021310) rfl rfl (by decide +kernel)
                          (joinCached (rows := rows14) (bound := cap14) (i := 11) (k := 12) (a := 8720021310) (p := 37) (b := 322640788470) rfl rfl (by decide +kernel)
                            (joinCached (rows := rows14) (bound := cap14) (i := 12) (k := 11) (a := 322640788470) (p := 41) (b := 13228272327270) rfl rfl (by decide +kernel)
                              (joinCached (rows := rows14) (bound := cap14) (i := 13) (k := 10) (a := 13228272327270) (p := 43) (b := 568815710072610) rfl rfl (by decide +kernel)
                                (joinCached (rows := rows14) (bound := cap14) (i := 14) (k := 9) (a := 568815710072610) (p := 47) (b := 26734338373412670) rfl rfl (by decide +kernel)
                                  (joinCached (rows := rows14) (bound := cap14) (i := 15) (k := 8) (a := 26734338373412670) (p := 53) (b := 1416919933790871510) rfl rfl (by decide +kernel)
                                    (joinCached (rows := rows14) (bound := cap14) (i := 16) (k := 7) (a := 1416919933790871510) (p := 59) (b := 83598276093661419090) rfl rfl (by decide +kernel)
                                      (joinCached (rows := rows14) (bound := cap14) (i := 17) (k := 6) (a := 83598276093661419090) (p := 61) (b := 5099494841713346564490) rfl rfl (by decide +kernel)
                                        (joinCached (rows := rows14) (bound := cap14) (i := 18) (k := 5) (a := 5099494841713346564490) (p := 67) (b := 341666154394794219820830) rfl rfl (by decide +kernel)
                                          check14_400
                                          check14_401)
                                        check14_402)
                                      check14_403)
                                    check14_404)
                                  check14_405)
                                check14_406)
                              check14_407)
                            check14_408)
                          check14_409)
                        check14_410))
                    (joinCached (rows := rows14) (bound := cap14) (i := 8) (k := 15) (a := 510510) (p := 23) (b := 11741730) rfl rfl (by decide +kernel)
                      (joinCached (rows := rows14) (bound := cap14) (i := 9) (k := 14) (a := 11741730) (p := 29) (b := 340510170) rfl rfl (by decide +kernel)
                        (joinCached (rows := rows14) (bound := cap14) (i := 10) (k := 13) (a := 340510170) (p := 31) (b := 10555815270) rfl rfl (by decide +kernel)
                          (joinCached (rows := rows14) (bound := cap14) (i := 11) (k := 12) (a := 10555815270) (p := 37) (b := 390565164990) rfl rfl (by decide +kernel)
                            (joinCached (rows := rows14) (bound := cap14) (i := 12) (k := 11) (a := 390565164990) (p := 41) (b := 16013171764590) rfl rfl (by decide +kernel)
                              (joinCached (rows := rows14) (bound := cap14) (i := 13) (k := 10) (a := 16013171764590) (p := 43) (b := 688566385877370) rfl rfl (by decide +kernel)
                                (joinCached (rows := rows14) (bound := cap14) (i := 14) (k := 9) (a := 688566385877370) (p := 47) (b := 32362620136236390) rfl rfl (by decide +kernel)
                                  (joinCached (rows := rows14) (bound := cap14) (i := 15) (k := 8) (a := 32362620136236390) (p := 53) (b := 1715218867220528670) rfl rfl (by decide +kernel)
                                    (joinCached (rows := rows14) (bound := cap14) (i := 16) (k := 7) (a := 1715218867220528670) (p := 59) (b := 101197913166011191530) rfl rfl (by decide +kernel)
                                      check14_411
                                      check14_412)
                                    check14_413)
                                  check14_414)
                                check14_415)
                              check14_416)
                            check14_417)
                          check14_418)
                        check14_419)
                      check14_420))
                  check14_421)
                check14_422)
              check14_423)
            check14_424)
          check14_425)
        check14_426)
      check14_427)

theorem OMA.solution : OMA.R_oeis_a059958_R1_H2_R1.H1 := checkedCases cert11 cert12 cert13 cert14
