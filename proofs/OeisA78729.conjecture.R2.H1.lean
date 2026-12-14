import OMAReductions.R_OeisA78729_conjecture_R2
import Mathlib

/-!
For every n ≤ 100 with n ≠ 4 an explicit k is given, and N = 1 + (k+1)(k+2)⋯(k+n) is proven
prime by the Lucas test (lucas_primality). Here N - 1 is the product itself, so every prime
divisor q of N - 1 is at most k + n. For a chosen base a, the kernel checks a^(N-1) ≡ 1 (mod N)
and a^((N-1)/q) ≢ 1 (mod N) for every prime q ≤ k + n dividing N - 1, using a binary modular
exponentiation pm proven equal to a^e % N. Primes q are recognised by trial division (isPrimeB),
which is only used in the direction q prime → isPrimeB q.
-/

namespace OMA.P_OeisA78729_conjecture_R2_H1

def pr (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => pr k n * (k + n + 1)

lemma prod_eq_pr (k n : ℕ) : ∏ i ∈ Finset.range n, (k + i + 1) = pr k n := by
  induction n with
  | zero => simp [pr]
  | succ n ih => rw [Finset.prod_range_succ, ih, pr]

lemma prime_dvd_pr {q : ℕ} (hq : q.Prime) (k : ℕ) : ∀ n, q ∣ pr k n → q ≤ k + n := by
  intro n
  induction n with
  | zero =>
    intro h
    simp only [pr, Nat.dvd_one] at h
    exact absurd h hq.ne_one
  | succ n ih =>
    intro h
    rw [pr] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · have := ih h1
      omega
    · have := Nat.le_of_dvd (by omega) h1
      omega

def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pm m f (b * b % m) (e / 2)
    else b * pm m f (b * b % m) (e / 2) % m

lemma pm_eq (m : ℕ) : ∀ f b e, e < 2 ^ f → pm m f b e = b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro b e h
    have he : e = 0 := by simpa using h
    subst he
    simp [pm]
  | succ f ih =>
    intro b e h
    have h2 : e / 2 < 2 ^ f := by
      rw [pow_succ] at h
      omega
    simp only [pm]
    split_ifs with h0 h1
    · subst h0
      simp
    · have he : e = 2 * (e / 2) := by omega
      have hb : (b * b) ^ (e / 2) = b ^ e := by
        conv_rhs => rw [he]
        ring
      rw [ih _ _ h2, ← Nat.pow_mod, hb]
    · have he : e = 2 * (e / 2) + 1 := by omega
      have hb : b * (b * b) ^ (e / 2) = b ^ e := by
        conv_rhs => rw [he]
        ring
      rw [ih _ _ h2, ← Nat.pow_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hb]

def isPrimeB (q : ℕ) : Bool := decide (2 ≤ q) && (List.range q).all (fun d => decide (d < 2) || q % d != 0)

lemma isPrimeB_of_prime {q : ℕ} (hq : q.Prime) : isPrimeB q = true := by
  obtain ⟨h2, hd⟩ := Nat.prime_def_lt'.mp hq
  unfold isPrimeB
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨decide_eq_true h2, fun d hd' => ?_⟩
  rw [List.mem_range] at hd'
  by_cases h : d < 2
  · simp [h]
  · have hn : ¬ d ∣ q := hd d (by omega) hd'
    have hm : q % d ≠ 0 := fun h0 => hn (Nat.dvd_of_mod_eq_zero h0)
    simp [h, hm]

def chkQ (N a P : ℕ) : ℕ → Bool
  | 0 => true
  | q + 1 => (!(isPrimeB (q + 1)) || P % (q + 1) != 0 || pm N 1000 a (P / (q + 1)) != 1) &&
      chkQ N a P q

lemma chkQ_spec {N a P : ℕ} : ∀ {B q : ℕ}, chkQ N a P B = true → 1 ≤ q → q ≤ B → q.Prime →
    q ∣ P → pm N 1000 a (P / q) ≠ 1
  | 0, q, _, h1, h2, _, _ => by omega
  | B + 1, q, h, h1, h2, hq, hdvd => by
    rw [chkQ, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le h2 with h3 | rfl
    · exact chkQ_spec h.2 h1 (by omega) hq hdvd
    · have hh := h.1
      rw [isPrimeB_of_prime hq, Nat.mod_eq_zero_of_dvd hdvd] at hh
      simpa using hh

lemma cert (k n P a : ℕ) (hP : pr k n = P) (hb : P < 2 ^ 1000)
    (h1 : pm (P + 1) 1000 a P = 1) (h2 : chkQ (P + 1) a P (k + n) = true) :
    (1 + pr k n).Prime := by
  rw [hP, add_comm]
  have hone : 1 % (P + 1) = 1 := by
    rcases Nat.eq_zero_or_pos P with h0 | h0
    · subst h0
      rw [pm_eq _ _ _ _ (by norm_num)] at h1
      simp at h1
    · exact Nat.mod_eq_of_lt (by omega)
  apply lucas_primality (P + 1) (a : ZMod (P + 1))
  · rw [Nat.add_sub_cancel, ← Nat.cast_pow, ← (Nat.cast_one (R := ZMod (P + 1))),
      ZMod.natCast_eq_natCast_iff', ← pm_eq _ _ _ _ hb, h1, hone]
  · intro q hq hdvd
    rw [Nat.add_sub_cancel] at hdvd ⊢
    have hqB : q ≤ k + n := prime_dvd_pr hq k n (by rw [hP]; exact hdvd)
    have hne := chkQ_spec h2 hq.one_lt.le hqB hq hdvd
    rw [← Nat.cast_pow, ← (Nat.cast_one (R := ZMod (P + 1))), Ne,
      ZMod.natCast_eq_natCast_iff', ← pm_eq _ _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hb), hone]
    exact hne

lemma c1 : (1 + pr 1 1).Prime :=
  cert 1 1 2 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c2 : (1 + pr 1 2).Prime :=
  cert 1 2 6 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c3 : (1 + pr 2 3).Prime :=
  cert 2 3 60 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c5 : (1 + pr 2 5).Prime :=
  cert 2 5 2520 17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c6 : (1 + pr 2 6).Prime :=
  cert 2 6 20160 13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c7 : (1 + pr 3 7).Prime :=
  cert 3 7 604800 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c8 : (1 + pr 3 8).Prime :=
  cert 3 8 6652800 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c9 : (1 + pr 5 9).Prime :=
  cert 5 9 726485760 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c10 : (1 + pr 1 10).Prime :=
  cert 1 10 39916800 26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c11 : (1 + pr 2 11).Prime :=
  cert 2 11 3113510400 41 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c12 : (1 + pr 9 12).Prime :=
  cert 9 12 140792940288000 23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c13 : (1 + pr 4 13).Prime :=
  cert 4 13 14820309504000 23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c14 : (1 + pr 2 14).Prime :=
  cert 2 14 10461394944000 46 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c15 : (1 + pr 8 15).Prime :=
  cert 8 15 641171050071552000 41 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c16 : (1 + pr 5 16).Prime :=
  cert 5 16 425757851430912000 23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c17 : (1 + pr 5 17).Prime :=
  cert 5 17 9366672731480064000 71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c18 : (1 + pr 3 18).Prime :=
  cert 3 18 8515157028618240000 23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c19 : (1 + pr 4 19).Prime :=
  cert 4 19 1077167364120207360000 37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c20 : (1 + pr 7 20).Prime :=
  cert 7 20 2160489970321101619200000 43 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c21 : (1 + pr 5 21).Prime :=
  cert 5 21 3360762176055046963200000 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c22 : (1 + pr 6 22).Prime :=
  cert 6 22 423456034182935917363200000 61 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c23 : (1 + pr 18 23).Prime :=
  cert 18 23 5225019367931443328379715584000000 73 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c24 : (1 + pr 24 24).Prime :=
  cert 24 24 20007974164906320568399715106816000000 137 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c25 : (1 + pr 10 25).Prime :=
  cert 10 25 2847538570983836235027185664000000 41 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c26 : (1 + pr 1 26).Prime :=
  cert 1 26 10888869450418352160768000000 37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c27 : (1 + pr 11 27).Prime :=
  cert 11 27 13102819300810714079285093597184000000 61 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c28 : (1 + pr 2 28).Prime :=
  cert 2 28 132626429906095529318154240000000 61 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c29 : (1 + pr 8 29).Prime :=
  cert 8 29 341362923889542287855059017400320000000 47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c30 : (1 + pr 22 30).Prime :=
  cert 22 30 71759895859162404648138410532134505676800000000 71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c31 : (1 + pr 6 31).Prime :=
  cert 6 31 19116323737814368119883304974417920000000 82 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c32 : (1 + pr 6 32).Prime :=
  cert 6 32 726420302036945988555565589027880960000000 73 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c33 : (1 + pr 38 33).Prime :=
  cert 38 33 1626083768016345311410958056316023971044083000934400000000 113 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c34 : (1 + pr 4 34).Prime :=
  cert 4 34 21792609061108379656666967670836428800000000 67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c35 : (1 + pr 6 35).Prime :=
  cert 6 35 46461842518283065428013975074223266201600000000 137 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c36 : (1 + pr 1 36).Prime :=
  cert 1 36 13763753091226345046315979581580902400000000 67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c37 : (1 + pr 13 37).Prime :=
  cert 13 37 4884212559834933913118229533786810033519984640000000000 53 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c38 : (1 + pr 4 38).Prime :=
  cert 4 38 58541921573036662439297608593521315414016000000000 71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c39 : (1 + pr 77 39).Prime :=
  cert 77 39 233712385998145182978823706321393409703184842286571004899020677054464000000000 61 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c40 : (1 + pr 1 40).Prime :=
  cert 1 40 33452526613163807108170062053440751665152000000000 43 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c41 : (1 + pr 2 41).Prime :=
  cert 2 41 30207631531686917818677566034256998753632256000000000 67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c42 : (1 + pr 14 42).Prime :=
  cert 14 42 8155683921054688576575880939769153788328647337390899200000000000 101 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c43 : (1 + pr 18 43).Prime :=
  cert 18 43 79280004137076368270050118243766081621526155753753359155200000000000 137 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c44 : (1 + pr 11 44).Prime :=
  cert 11 44 318071672921132854486459356650996997744817246158245068800000000000 97 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c45 : (1 + pr 16 45).Prime :=
  cert 16 45 24259681265945368690635336182592420976187003660648527901491200000000000 103 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c46 : (1 + pr 5 46).Prime :=
  cert 5 46 12925989610728185668535358470577526758860497666808217600000000000 53 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c47 : (1 + pr 2 47).Prime :=
  cert 2 47 304140932017133780436126081660647688443776415689605120000000000 53 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c48 : (1 + pr 13 48).Prime :=
  cert 13 48 81512529053576438800534729573510534479988332299779053749010432000000000000 97 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c49 : (1 + pr 7 49).Prime :=
  cert 7 49 141071148373980843621834453861850188439781345016104852914176000000000000 59 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c50 : (1 + pr 20 50).Prime :=
  cert 20 50 4923573423718507525892570413923319470803578288313732111773416409792512000000000000 71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c51 : (1 + pr 22 51).Prime :=
  cert 22 51 3976968476124627195849536486550321789689602015843647823686485805499416576000000000000 83 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c52 : (1 + pr 16 52).Prime :=
  cert 16 52 118532736585918851989811198287992461297109748108720656305799764002209792000000000000 71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c53 : (1 + pr 13 53).Prime :=
  cert 13 53 87416592389966493126814228763752122466700779992383978311564356243947520000000000000 71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c54 : (1 + pr 39 54).Prime :=
  cert 39 54 56710422311340965267351141952743783778089442829005784155173404345912769093965593968640000000000000 113 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c55 : (1 + pr 15 55).Prime :=
  cert 15 55 9160209883359808881772609403696057409040641333841932319312205762090772725760000000000000 113 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c56 : (1 + pr 5 56).Prime :=
  cert 5 56 4229835115643539990007140101471876893550037741566966692495049495674880000000000000 79 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c57 : (1 + pr 7 57).Prime :=
  cert 7 57 25175978608310350020522497883960611270409824637806585753730534598256885760000000000000 67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c58 : (1 + pr 12 58).Prime :=
  cert 12 58 25007372981572278247239223672090236726680950841388475231722321730507809541324800000000000000 179 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c59 : (1 + pr 14 59).Prime :=
  cert 14 59 51275557251490200588965629302505198795142255555966954027874775462109793040623206400000000000000 113 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c60 : (1 + pr 4 60).Prime :=
  cert 4 60 5286955507745173504309724555631728366786063173939383008283412265633946009600000000000000 127 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c61 : (1 + pr 14 61).Prime :=
  cert 14 61 284579342745770613268759242628903853313039518335616594854705003814709351375458795520000000000000000 107 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c62 : (1 + pr 81 62).Prime :=
  cert 81 62 6648761305836104000974920441549793371156875645080896737980332557165214686907123151513262849661660687741241786368000000000000000 158 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c63 : (1 + pr 45 63).Prime :=
  cert 45 63 11073543108194252963451468285653672422301640085394678608562980079594448195795603910524193376034418065408000000000000000 163 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c64 : (1 + pr 50 64).Prime :=
  cert 50 64 83630957418414700949003447002804793829737710910981190504197900479207702463386486153987805924748959896987238400000000000000 163 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c65 : (1 + pr 38 65).Prime :=
  cert 38 65 189339817930886217351626101625534887397016140165807619693054022820997296650559113592660626116589199032320000000000000000 113 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c66 : (1 + pr 42 66).Prime :=
  cert 42 66 942801460231658697308258009840553670034761636870502936733052123976671319390037716942029824035570354088837120000000000000000 109 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c67 : (1 + pr 5 67).Prime :=
  cert 5 67 510287153140717390512700586543955606173150764872477741531858458033153208226847410618368000000000000000 163 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c68 : (1 + pr 10 68).Prime :=
  cert 10 68 3120668314100060028510119366934536548922990955546806655106085434763237247915068553308279930880000000000000000 173 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c69 : (1 + pr 60 69).Prime :=
  cert 60 69 5978262140149394546171386218414282848124124984996934642011751855631810256392090704363086931267051856125988476170744627200000000000000000 163 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c70 : (1 + pr 56 70).Prime :=
  cert 56 70 33363965605106093315353002181565290430381428390621912472044962187797768201517088795803125523352051271081262481431068672000000000000000000 137 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c71 : (1 + pr 15 71).Prime :=
  cert 15 71 18526856514536142060226971737539830493400686242119094400448449026050009913280222891689702856438736486400000000000000000 163 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c72 : (1 + pr 1 72).Prime :=
  cert 1 72 4470115461512684340891257138125051110076800700282905015819080092370422104067183317016903680000000000000000 149 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c73 : (1 + pr 45 73).Prime :=
  cert 45 73 3916100048854820061443836500272111386040032782754150224085140830403872809413082676219777857594510035485952815706945041203200000000000000000 167 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c74 : (1 + pr 25 74).Prime :=
  cert 25 74 60166947119686238821716603907831056774864922445910797203372392432220340380873698250882245755059810060955712183336960000000000000000 131 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c75 : (1 + pr 53 75).Prime :=
  cert 53 75 90206084409476885876045816064053538080818172746353412257090022413627475267083893821668215206985852449355765522019218991863562240000000000000000000 131 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c76 : (1 + pr 1 76).Prime :=
  cert 1 76 145183092028285869634070784086308284983740379224208358846781574688061991349156420080065207861248000000000000000000 89 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c77 : (1 + pr 23 77).Prime :=
  cert 23 77 3610016827181174329302996234469863406491895346754647832202343545933220422852421895052934745303588603657342731000217600000000000000000000 109 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c78 : (1 + pr 12 78).Prime :=
  cert 12 78 3101693114348180668518691239488189053826897365864098923557284284029500930882205563710000407871046901817482936320000000000000000000 97 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c79 : (1 + pr 3 79).Prime :=
  cert 3 79 79227388950214029140356367831567491107302215677998888102860155679457332455816524768834521968079861186560000000000000000000 127 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c80 : (1 + pr 61 80).Prime :=
  cert 61 80 3739593678360560239828986230541369723803593461618416871750099881442544242350242208033452888086625137413649422075179046029786817871208670822400000000000000000000 271 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c81 : (1 + pr 30 81).Prime :=
  cert 30 81 6646309307799663230570502324238720864042780877698956404378440650540383293204523849025456375404721778336241272257867730122115645440000000000000000000 157 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c82 : (1 + pr 68 82).Prime :=
  cert 68 82 23037508369061533921605121868960646937104005103699748934319874607183878480534375213147424474928541884024943656252946073747362707863078490467205120000000000000000000000 163 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c83 : (1 + pr 26 83).Prime :=
  cert 26 83 358018882713021662572549614144004216764800805805090713045682881627634799312569977557823355219589976089050991776367302494342170542080000000000000000000 113 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c84 : (1 + pr 154 84).Prime :=
  cert 154 84 2295268334328177559477434215260488937371843872600555909034837299158262583077320235245729410538611101167225444791156434641365754809486238603843086031562195532524185109869363200000000000000000000 317 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c85 : (1 + pr 20 85).Prime :=
  cert 20 85 444488415318771222298318542508907601827205474930967710415227911721745216128481274347342971252993259849225982271911032164137828352000000000000000000000 181 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c86 : (1 + pr 15 86).Prime :=
  cert 15 86 7208176584706414786017755090297018614929609750294152564079232111565696452739694196180105796485114210720404278814731344174645248000000000000000000000 139 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c87 : (1 + pr 124 87).Prime :=
  cert 124 87 14825154410274173850226888049999010644582855963448705396313323695110215455612697118356044813883654489175064455455497913125372114123062110267364793085373301457785534703206400000000000000000000000 214 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c88 : (1 + pr 18 88).Prime :=
  cert 18 88 17903993369040104834176270892258798201599836530219379375525380284151897305655225730710974882070568506726822565912576375571471726018560000000000000000000000 131 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c89 : (1 + pr 2 89).Prime :=
  cert 2 89 67600076383920148127583284379747571073793433238453338895870867298576835385779997382842641977375224713875584168384004096000000000000000000000 101 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c90 : (1 + pr 77 90).Prime :=
  cert 77 90 10356691635772924651249729971127177777118056607031214650793574578168380765140537785462595727958015762255799562973685654838353424264106827247544876254561875246962442240000000000000000000000 229 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c91 : (1 + pr 205 91).Prime :=
  cert 205 91 141814864398387777570926276740661649422728748856844847654035730457789254868495367076534251992033981592251417114217216137162390674116902808842687596706049953292222144001351632531475290675319899422720000000000000000000000 193 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c92 : (1 + pr 13 92).Prime :=
  cert 13 92 173661979455776171568930893213064207159970640819909029233397877292015233337570536672526376742921469017700470654421457795354380847389081600000000000000000000000 197 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c93 : (1 + pr 105 93).Prime :=
  cert 105 93 18324009346849650805979297570843478023276237364176991739768705077269087913134424920549462682627433131303207155056337195231467982475490028257598688540405199678025887808738992985210880000000000000000000000 101 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c94 : (1 + pr 37 94).Prime :=
  cert 37 94 61549932164062134936770701368913761539470635923388241010466412939389990584716023509884954818121632461139185272856323490677071426115076502554782044587556864000000000000000000000000 137 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c95 : (1 + pr 5 95).Prime :=
  cert 5 95 777718462032867939014160323802222504089299735536513512238274699126813333276915963407845533134637652385447482673560197985426543424307200000000000000000000000 163 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c96 : (1 + pr 93 96).Prime :=
  cert 93 96 44044154230814458914442536273907101115376970896751166020123453451379431475123097600141060314585514982102755603473239045669304269775670120253860618682448021197863719197892660214890496000000000000000000000000 193 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c97 : (1 + pr 6 97).Prime :=
  cert 6 97 137540287728974727882593267424746852070696747529367951152851118815276064803355865044640890380393803462018772758301794573920669631132152627200000000000000000000000 109 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c98 : (1 + pr 23 98).Prime :=
  cert 23 98 31310124107642671043415200004668517988177653211712251668873645477822430035405078928276837564262795737666909487367365093787143370871097404033250419795820544000000000000000000000000 131 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c99 : (1 + pr 6 99).Prime :=
  cert 6 99 1501939942000404028477918480278235624612008483020698026589134217462814627652646046287478522953900333805244998520655596747213712371963106689024000000000000000000000000 107 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma c100 : (1 + pr 54 100).Prime :=
  cert 54 100 133846825772622793043699213904110392438430962408124747559584605252657270433910412881402760404081290153339457122075507858647474281012185816422054190272197661387785370810145832960000000000000000000000000 191 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem sol : OMA.R_OeisA78729_conjecture_R2.H1 := by
  intro n h0 h100 h4
  simp only [prod_eq_pr]
  interval_cases n
  · exact ⟨1, by norm_num, c1⟩
  · exact ⟨1, by norm_num, c2⟩
  · exact ⟨2, by norm_num, c3⟩
  · exact absurd rfl h4
  · exact ⟨2, by norm_num, c5⟩
  · exact ⟨2, by norm_num, c6⟩
  · exact ⟨3, by norm_num, c7⟩
  · exact ⟨3, by norm_num, c8⟩
  · exact ⟨5, by norm_num, c9⟩
  · exact ⟨1, by norm_num, c10⟩
  · exact ⟨2, by norm_num, c11⟩
  · exact ⟨9, by norm_num, c12⟩
  · exact ⟨4, by norm_num, c13⟩
  · exact ⟨2, by norm_num, c14⟩
  · exact ⟨8, by norm_num, c15⟩
  · exact ⟨5, by norm_num, c16⟩
  · exact ⟨5, by norm_num, c17⟩
  · exact ⟨3, by norm_num, c18⟩
  · exact ⟨4, by norm_num, c19⟩
  · exact ⟨7, by norm_num, c20⟩
  · exact ⟨5, by norm_num, c21⟩
  · exact ⟨6, by norm_num, c22⟩
  · exact ⟨18, by norm_num, c23⟩
  · exact ⟨24, by norm_num, c24⟩
  · exact ⟨10, by norm_num, c25⟩
  · exact ⟨1, by norm_num, c26⟩
  · exact ⟨11, by norm_num, c27⟩
  · exact ⟨2, by norm_num, c28⟩
  · exact ⟨8, by norm_num, c29⟩
  · exact ⟨22, by norm_num, c30⟩
  · exact ⟨6, by norm_num, c31⟩
  · exact ⟨6, by norm_num, c32⟩
  · exact ⟨38, by norm_num, c33⟩
  · exact ⟨4, by norm_num, c34⟩
  · exact ⟨6, by norm_num, c35⟩
  · exact ⟨1, by norm_num, c36⟩
  · exact ⟨13, by norm_num, c37⟩
  · exact ⟨4, by norm_num, c38⟩
  · exact ⟨77, by norm_num, c39⟩
  · exact ⟨1, by norm_num, c40⟩
  · exact ⟨2, by norm_num, c41⟩
  · exact ⟨14, by norm_num, c42⟩
  · exact ⟨18, by norm_num, c43⟩
  · exact ⟨11, by norm_num, c44⟩
  · exact ⟨16, by norm_num, c45⟩
  · exact ⟨5, by norm_num, c46⟩
  · exact ⟨2, by norm_num, c47⟩
  · exact ⟨13, by norm_num, c48⟩
  · exact ⟨7, by norm_num, c49⟩
  · exact ⟨20, by norm_num, c50⟩
  · exact ⟨22, by norm_num, c51⟩
  · exact ⟨16, by norm_num, c52⟩
  · exact ⟨13, by norm_num, c53⟩
  · exact ⟨39, by norm_num, c54⟩
  · exact ⟨15, by norm_num, c55⟩
  · exact ⟨5, by norm_num, c56⟩
  · exact ⟨7, by norm_num, c57⟩
  · exact ⟨12, by norm_num, c58⟩
  · exact ⟨14, by norm_num, c59⟩
  · exact ⟨4, by norm_num, c60⟩
  · exact ⟨14, by norm_num, c61⟩
  · exact ⟨81, by norm_num, c62⟩
  · exact ⟨45, by norm_num, c63⟩
  · exact ⟨50, by norm_num, c64⟩
  · exact ⟨38, by norm_num, c65⟩
  · exact ⟨42, by norm_num, c66⟩
  · exact ⟨5, by norm_num, c67⟩
  · exact ⟨10, by norm_num, c68⟩
  · exact ⟨60, by norm_num, c69⟩
  · exact ⟨56, by norm_num, c70⟩
  · exact ⟨15, by norm_num, c71⟩
  · exact ⟨1, by norm_num, c72⟩
  · exact ⟨45, by norm_num, c73⟩
  · exact ⟨25, by norm_num, c74⟩
  · exact ⟨53, by norm_num, c75⟩
  · exact ⟨1, by norm_num, c76⟩
  · exact ⟨23, by norm_num, c77⟩
  · exact ⟨12, by norm_num, c78⟩
  · exact ⟨3, by norm_num, c79⟩
  · exact ⟨61, by norm_num, c80⟩
  · exact ⟨30, by norm_num, c81⟩
  · exact ⟨68, by norm_num, c82⟩
  · exact ⟨26, by norm_num, c83⟩
  · exact ⟨154, by norm_num, c84⟩
  · exact ⟨20, by norm_num, c85⟩
  · exact ⟨15, by norm_num, c86⟩
  · exact ⟨124, by norm_num, c87⟩
  · exact ⟨18, by norm_num, c88⟩
  · exact ⟨2, by norm_num, c89⟩
  · exact ⟨77, by norm_num, c90⟩
  · exact ⟨205, by norm_num, c91⟩
  · exact ⟨13, by norm_num, c92⟩
  · exact ⟨105, by norm_num, c93⟩
  · exact ⟨37, by norm_num, c94⟩
  · exact ⟨5, by norm_num, c95⟩
  · exact ⟨93, by norm_num, c96⟩
  · exact ⟨6, by norm_num, c97⟩
  · exact ⟨23, by norm_num, c98⟩
  · exact ⟨6, by norm_num, c99⟩
  · exact ⟨54, by norm_num, c100⟩

end OMA.P_OeisA78729_conjecture_R2_H1

theorem OMA.solution : OMA.R_OeisA78729_conjecture_R2.H1 := OMA.P_OeisA78729_conjecture_R2_H1.sol
