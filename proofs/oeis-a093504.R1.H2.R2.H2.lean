import OMAReductions.R_oeis_a093504_R1_H2_R2
import Mathlib

/-! Finite bridge for A093504: a certificate for the least-prime recursion
through index 1000, and a prime witness in each gap at indices 501..1000. -/

namespace A093504Bridge

open OMA.S_oeis_a093504

-- Bucketed lookups avoid reducing the entire table for each certificate row.
private def t (k : ℕ) : ℕ :=
  let bucket : Array ℕ := match k / 32 with
    | 0 => #[2, 3, 5, 11, 17, 23, 29, 37, 47, 59, 71, 83, 97, 113, 127, 149, 167, 191, 211, 233, 257, 281, 307, 331, 359, 389, 419, 449, 479, 509, 541, 577]
    | 1 => #[613, 647, 683, 719, 757, 797, 839, 881, 929, 971, 1013, 1061, 1109, 1163, 1213, 1277, 1327, 1381, 1433, 1487, 1543, 1597, 1657, 1721, 1777, 1847, 1907, 1973, 2039, 2111, 2179, 2243]
    | 2 => #[2309, 2377, 2447, 2521, 2591, 2663, 2741, 2819, 2897, 2971, 3049, 3137, 3217, 3299, 3389, 3469, 3557, 3643, 3727, 3821, 3907, 4001, 4091, 4201, 4289, 4391, 4481, 4583, 4679, 4783, 4877, 4973]
    | 3 => #[5077, 5179, 5279, 5381, 5483, 5591, 5693, 5801, 5923, 6029, 6143, 6257, 6367, 6481, 6599, 6719, 6833, 6947, 7069, 7187, 7307, 7433, 7559, 7681, 7817, 7949, 8081, 8209, 8353, 8501, 8627, 8761]
    | 4 => #[8893, 9029, 9161, 9293, 9431, 9587, 9721, 9857, 10007, 10151, 10289, 10429, 10589, 10733, 10883, 11027, 11171, 11317, 11467, 11617, 11777, 11927, 12097, 12251, 12409, 12569, 12739, 12899, 13063, 13229, 13397, 13567]
    | 5 => #[13729, 13901, 14071, 14243, 14407, 14591, 14759, 14929, 15101, 15271, 15443, 15619, 15791, 15971, 16183, 16361, 16547, 16729, 16921, 17107, 17291, 17477, 17659, 17851, 18041, 18229, 18427, 18617, 18839, 19031, 19231, 19423]
    | 6 => #[19661, 19861, 20063, 20261, 20477, 20681, 20879, 21089, 21313, 21517, 21727, 21937, 22147, 22367, 22573, 22783, 22993, 23203, 23417, 23629, 23857, 24071, 24317, 24533, 24749, 24967, 25189, 25409, 25633, 25867, 26099, 26339]
    | 7 => #[26573, 26801, 27031, 27259, 27487, 27733, 27967, 28201, 28433, 28669, 28909, 29147, 29383, 29629, 29867, 30109, 30367, 30631, 30881, 31139, 31387, 31643, 31891, 32141, 32401, 32653, 32909, 33161, 33413, 33679, 33937, 34211]
    | 8 => #[34469, 34729, 35023, 35291, 35569, 35831, 36097, 36373, 36637, 36913, 37181, 37463, 37747, 38039, 38317, 38593, 38867, 39157, 39439, 39719, 40009, 40289, 40577, 40867, 41149, 41443, 41729, 42013, 42299, 42589, 42899, 43189]
    | 9 => #[43481, 43777, 44071, 44371, 44683, 44983, 45281, 45587, 45887, 46187, 46489, 46807, 47111, 47417, 47737, 48049, 48353, 48661, 48973, 49297, 49613, 49927, 50261, 50581, 50893, 51217, 51539, 51859, 52177, 52501, 52837, 53161]
    | 10 => #[53503, 53831, 54163, 54493, 54829, 55163, 55501, 55829, 56167, 56501, 56843, 57179, 57527, 57881, 58217, 58567, 58907, 59263, 59611, 59951, 60293, 60637, 61001, 61357, 61703, 62053, 62401, 62753, 63103, 63463, 63823, 64187]
    | 11 => #[64553, 64919, 65287, 65647, 66029, 66403, 66763, 67129, 67489, 67853, 68219, 68597, 68963, 69337, 69709, 70079, 70451, 70823, 71209, 71593, 71971, 72353, 72727, 73121, 73517, 73897, 74279, 74687, 75079, 75479, 75869, 76253]
    | 12 => #[76649, 77041, 77431, 77839, 78229, 78623, 79031, 79423, 79817, 80221, 80621, 81017, 81421, 81839, 82237, 82651, 83059, 83471, 83873, 84299, 84713, 85121, 85531, 85991, 86399, 86813, 87223, 87641, 88069, 88493, 88919, 89363]
    | 13 => #[89779, 90197, 90617, 91079, 91499, 91921, 92347, 92779, 93229, 93683, 94109, 94541, 94993, 95429, 95869, 96323, 96757, 97213, 97649, 98101, 98543, 98981, 99431, 99871, 100313, 100769, 101221, 101681, 102139, 102587, 103043, 103511]
    | 14 => #[103963, 104417, 104869, 105323, 105817, 106273, 106727, 107183, 107641, 108107, 108571, 109037, 109507, 109987, 110459, 110923, 111409, 111893, 112361, 112831, 113327, 113797, 114269, 114743, 115223, 115727, 116201, 116681, 117163, 117643, 118127, 118619]
    | 15 => #[119099, 119591, 120077, 120563, 121061, 121547, 122033, 122527, 123017, 123517, 124021, 124513, 125017, 125527, 126023, 126541, 127037, 127541, 128047, 128549, 129049, 129553, 130057, 130579, 131101, 131611, 132137, 132647, 133157, 133669, 134191, 134707]
    | 16 => #[135221, 135743, 136261, 136777, 137303, 137827, 138349, 138869, 139393, 139921, 140443, 140977, 141509, 142039, 142567, 143107, 143651, 144203, 144737, 145283, 145819, 146359, 146893, 147449, 147997, 148537, 149077, 149623, 150169, 150721, 151273, 151817]
    | 17 => #[152363, 152909, 153457, 154027, 154579, 155137, 155689, 156241, 156797, 157351, 157907, 158489, 159059, 159617, 160183, 160751, 161323, 161911, 162473, 163061, 163627, 164201, 164767, 165343, 165931, 166541, 167113, 167711, 168293, 168869, 169457, 170047]
    | 18 => #[170627, 171233, 171811, 172399, 172981, 173573, 174157, 174749, 175333, 175919, 176507, 177101, 177691, 178289, 178889, 179483, 180077, 180679, 181273, 181871, 182467, 183067, 183683, 184291, 184901, 185519, 186149, 186757, 187361, 187973, 188579, 189187]
    | 19 => #[189797, 190409, 191021, 191657, 192271, 192887, 193507, 194141, 194767, 195389, 196033, 196657, 197279, 197909, 198533, 199181, 199807, 200437, 201073, 201701, 202339, 202973, 203617, 204251, 204887, 205529, 206177, 206813, 207457, 208099, 208739, 209381]
    | 20 => #[210031, 210709, 211369, 212029, 212677, 213329, 213977, 214631, 215279, 215939, 216607, 217271, 217933, 218591, 219251, 219911, 220573, 221233, 221891, 222553, 223217, 223903, 224569, 225241, 225919, 226601, 227267, 227947, 228617, 229309, 229979, 230653]
    | 21 => #[231331, 232007, 232681, 233357, 234043, 234721, 235439, 236129, 236813, 237509, 238201, 238897, 239587, 240283, 240997, 241687, 242377, 243073, 243769, 244463, 245171, 245881, 246577, 247279, 247991, 248701, 249419, 250123, 250829, 251533, 252253, 252971]
    | 22 => #[253679, 254389, 255097, 255839, 256561, 257273, 257987, 258703, 259421, 260137, 260857, 261577, 262303, 263023, 263759, 264487, 265207, 265957, 266681, 267413, 268153, 268883, 269617, 270371, 271109, 271841, 272581, 273313, 274061, 274811, 275549, 276293]
    | 23 => #[277051, 277789, 278543, 279311, 280061, 280811, 281557, 282307, 283051, 283799, 284551, 285301, 286049, 286801, 287557, 288313, 289067, 289837, 290593, 291349, 292133, 292909, 293677, 294439, 295199, 295961, 296729, 297503, 298283, 299053, 299843, 300623]
    | 24 => #[301403, 302173, 302959, 303731, 304511, 305297, 306083, 306871, 307651, 308437, 309223, 310019, 310801, 311603, 312397, 313207, 313991, 314777, 315569, 316363, 317159, 317957, 318749, 319541, 320339, 321143, 321947, 322747, 323549, 324361, 325163, 325987]
    | 25 => #[326831, 327647, 328481, 329293, 330097, 330907, 331739, 332561, 333383, 334199, 335009, 335821, 336643, 337457, 338279, 339103, 339943, 340777, 341597, 342421, 343243, 344083, 344909, 345733, 346559, 347401, 348239, 349079, 349907, 350737, 351587, 352421]
    | 26 => #[353263, 354097, 354953, 355799, 356647, 357503, 358349, 359207, 360049, 360901, 361747, 362599, 363463, 364313, 365159, 366013, 366869, 367721, 368579, 369469, 370373, 371227, 372107, 372971, 373837, 374701, 375559, 376463, 377327, 378193, 379073, 379963]
    | 27 => #[380837, 381707, 382579, 383459, 384331, 385223, 386093, 386977, 387853, 388727, 389621, 390499, 391379, 392261, 393143, 394039, 394931, 395849, 396733, 397633, 398539, 399433, 400321, 401209, 402107, 403001, 403901, 404819, 405719, 406631, 407527, 408427]
    | 28 => #[409327, 410231, 411143, 412051, 412967, 413869, 414773, 415687, 416593, 417509, 418423, 419351, 420263, 421177, 422087, 423001, 423931, 424849, 425779, 426697, 427619, 428539, 429463, 430393, 431329, 432251, 433187, 434111, 435037, 435973, 436913, 437849]
    | 29 => #[438793, 439723, 440653, 441587, 442531, 443467, 444401, 445339, 446279, 447217, 448157, 449107, 450067, 451013, 451961, 452923, 453877, 454823, 455783, 456737, 457687, 458639, 459593, 460561, 461521, 462481, 463447, 464413, 465373, 466331, 467293, 468253]
    | 30 => #[469219, 470201, 471173, 472139, 473117, 474101, 475073, 476041, 477011, 477991, 478963, 479939, 480911, 481909, 482897, 483883, 484867, 485893, 486907, 487889, 488879, 489869, 490859, 491851, 492839, 493853, 494843, 495851, 496841, 497831, 498833, 499853]
    | 31 => #[500861, 501863, 502861, 503857, 504853, 505867, 506873, 507883, 508901, 509909]
    | _ => #[]
  (bucket[k % 32]?).getD 0

private def witnessAt (k : ℕ) : ℕ :=
  let bucket : Array ℕ := match k / 32 with
    | 0 => #[129581, 130069, 130589, 131111, 131617, 132151, 132661, 133169, 133673, 134207, 134731, 135241, 135757, 136273, 136811, 137321, 137831, 138371, 138883, 139397, 139939, 140449, 140983, 141511, 142049, 142573, 143111, 143653, 144223, 144751, 145289, 145823]
    | 1 => #[146369, 146917, 147451, 148013, 148549, 149087, 149627, 150193, 150743, 151279, 151841, 152377, 152939, 153469, 154043, 154589, 155153, 155693, 156253, 156799, 157363, 157931, 158507, 159073, 159623, 160201, 160753, 161333, 161921, 162493, 163063, 163633]
    | 2 => #[164209, 164771, 165349, 165941, 166561, 167117, 167729, 168323, 168887, 169471, 170057, 170633, 171251, 171823, 172411, 172987, 173599, 174169, 174761, 175349, 175937, 176509, 177109, 177739, 178301, 178897, 179497, 180097, 180701, 181277, 181873, 182471]
    | 3 => #[183089, 183691, 184309, 184903, 185527, 186157, 186761, 187367, 187987, 188603, 189199, 189799, 190471, 191027, 191669, 192307, 192889, 193513, 194149, 194771, 195401, 196039, 196661, 197293, 197921, 198553, 199193, 199811, 200443, 201101, 201709, 202343]
    | 4 => #[202981, 203627, 204299, 204913, 205537, 206179, 206819, 207463, 208111, 208759, 209393, 210037, 210713, 211373, 212039, 212683, 213337, 213989, 214639, 215297, 215953, 216617, 217307, 217937, 218599, 219277, 219917, 220579, 221239, 221909, 222557, 223219]
    | 5 => #[223919, 224579, 225257, 225931, 226609, 227281, 227951, 228619, 229321, 229981, 230663, 231347, 232013, 232699, 233371, 234067, 234727, 235441, 236143, 236867, 237547, 238207, 238919, 239597, 240287, 241013, 241691, 242393, 243077, 243781, 244471, 245173]
    | 6 => #[245897, 246599, 247301, 247993, 248707, 249421, 250147, 250837, 251539, 252277, 252979, 253681, 254407, 255107, 255841, 256567, 257281, 257989, 258707, 259429, 260171, 260861, 261581, 262313, 263047, 263761, 264527, 265231, 265961, 266683, 267419, 268171]
    | 7 => #[268897, 269623, 270379, 271127, 271849, 272603, 273323, 274069, 274817, 275573, 276319, 277063, 277793, 278549, 279317, 280069, 280817, 281563, 282311, 283079, 283807, 284561, 285317, 286061, 286813, 287579, 288317, 289099, 289841, 290597, 291359, 292141]
    | 8 => #[292921, 293681, 294461, 295201, 295973, 296731, 297509, 298303, 299059, 299857, 300631, 301409, 302189, 302969, 303749, 304517, 305329, 306091, 306877, 307669, 308447, 309241, 310021, 310819, 311609, 312401, 313211, 313993, 314779, 315589, 316373, 317171]
    | 9 => #[317959, 318751, 319547, 320377, 321163, 321949, 322757, 323567, 324391, 325181, 325993, 326863, 327661, 328511, 329297, 330103, 330917, 331753, 332567, 333397, 334231, 335021, 335833, 336649, 337487, 338287, 339107, 339959, 340787, 341603, 342449, 343253]
    | 10 => #[344111, 344917, 345739, 346561, 347411, 348241, 349081, 349913, 350741, 351599, 352423, 353293, 354121, 354961, 355811, 356663, 357509, 358373, 359209, 360053, 360907, 361763, 362629, 363481, 364321, 365173, 366019, 366881, 367733, 368593, 369487, 370387]
    | 11 => #[371233, 372121, 372973, 373859, 374713, 375563, 376469, 377329, 378223, 379081, 379979, 380839, 381713, 382583, 383483, 384343, 385249, 386117, 386987, 387857, 388757, 389629, 390503, 391387, 392263, 393157, 394049, 394943, 395851, 396833, 397643, 398543]
    | 12 => #[399439, 400331, 401231, 402131, 403003, 403933, 404827, 405731, 406633, 407567, 408431, 409333, 410233, 411157, 412067, 412987, 413879, 414779, 415691, 416621, 417511, 418427, 419383, 420269, 421181, 422089, 423013, 423949, 424861, 425783, 426707, 427621]
    | 13 => #[428551, 429467, 430411, 431339, 432277, 433193, 434113, 435041, 435983, 436957, 437861, 438827, 439729, 440669, 441607, 442537, 443489, 444403, 445363, 446293, 447221, 448159, 449117, 450071, 451039, 451967, 452953, 453889, 454843, 455789, 456763, 457697]
    | 14 => #[458651, 459607, 460571, 461561, 462491, 463451, 464419, 465379, 466339, 467297, 468271, 469229, 470207, 471179, 472151, 473141, 474119, 475081, 476059, 477013, 478001, 478967, 479951, 480919, 481939, 482899, 483907, 484927, 485899, 486923, 487891, 488893]
    | 15 => #[489871, 490877, 491857, 492853, 493859, 494849, 495877, 496849, 497839, 498857, 499879, 500873, 501889, 502883, 503869, 504857, 505871, 506887, 507901, 508903]
    | _ => #[]
  (bucket[k % 32]?).getD 0

private def q (k : ℕ) : ℕ := witnessAt (k - 501)

/-- Only prime trial divisors below 720 are needed for these certificate entries. -/
private def primeDivisors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem primeDivisors_complete :
    ∀ i : Fin 720, (i.val).Prime → i.val ∈ primeDivisors := by
  decide +kernel

private def primorial : ℕ := 9924106145725786023631372170109887991715323868829308786539119122200536936867758105993993158248693643601604928609447280859006275202556580844819910546254193525787110200140425852184294378209762748922036200375381502397619094168173925680272852113977043974462787326018446956329904251794928088824298784530

private theorem primorial_eq : primorial = primeDivisors.prod := by
  decide +kernel

private theorem prime_not_dvd_small_product {p : ℕ} (hp : p.Prime)
    (xs : List ℕ) (hxs : ∀ d ∈ xs, 0 < d ∧ d < p) : ¬ p ∣ xs.prod := by
  induction xs with
  | nil =>
      simpa only [List.prod_nil, Nat.dvd_one] using hp.ne_one
  | cons d ds ih =>
      have hd := hxs d List.mem_cons_self
      have hd' : ¬ p ∣ d := fun h => (not_le_of_gt hd.2) (Nat.le_of_dvd hd.1 h)
      have hs : ∀ d' ∈ ds, 0 < d' ∧ d' < p :=
        fun d' h => hxs d' (List.mem_cons_of_mem _ h)
      simpa only [List.prod_cons] using hp.not_dvd_mul hd' (ih hs)

private theorem factors_in_range :
    ∀ d ∈ primeDivisors, 0 < d ∧ d < 720 := by
  -- A closed Bool certificate over the list, not unbounded forall-decide.
  have h : primeDivisors.all (fun d => decide (0 < d ∧ d < 720)) = true := by
    decide +kernel
  intro d hd
  exact of_decide_eq_true (List.all_eq_true.mp h d hd)

private def quickPrime (p : ℕ) : Bool :=
  if p < 720 then decide p.Prime
  else decide (p < 720 * 720 ∧ Nat.gcd p primorial = 1)

private theorem quickPrime_sound {p : ℕ} (h : quickPrime p = true) : p.Prime := by
  by_cases hs : p < 720
  · simpa only [quickPrime, if_pos hs, decide_eq_true_eq] using h
  · obtain ⟨hb, hg⟩ : p < 720 * 720 ∧ Nat.gcd p primorial = 1 := by
      simpa only [quickPrime, if_neg hs, decide_eq_true_eq] using h
    by_contra hn
    have hm : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hn
    have hr : p.minFac < 720 := by
      by_contra! hbig
      have hh := Nat.mul_le_mul hbig hbig
      nlinarith
    have hpmin : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hmem := primeDivisors_complete ⟨p.minFac, hr⟩ hpmin
    have hd : p.minFac ∣ primorial := by
      rw [primorial_eq]
      exact List.dvd_prod hmem
    have hcommon : p.minFac ∣ Nat.gcd p primorial := Nat.dvd_gcd (Nat.minFac_dvd p) hd
    have hone : p.minFac ∣ 1 := by simpa only [hg] using hcommon
    exact hpmin.ne_one (Nat.dvd_one.mp hone)

private theorem quickPrime_complete {p : ℕ} (hp : p.Prime)
    (hb : p < 720 * 720) : quickPrime p = true := by
  by_cases hs : p < 720
  · simp only [quickPrime, if_pos hs, decide_eq_true_eq, hp]
  · have hd : ¬ p ∣ primorial := by
      rw [primorial_eq]
      exact prime_not_dvd_small_product hp primeDivisors (fun d hx =>
        ⟨(factors_in_range d hx).1, lt_of_lt_of_le (factors_in_range d hx).2 (le_of_not_gt hs)⟩)
    have hg : Nat.gcd p primorial = 1 := hp.coprime_iff_not_dvd.mpr hd
    rw [quickPrime, if_neg hs, decide_eq_true_eq]
    exact ⟨hb, hg⟩

private abbrev Step (k : ℕ) : Prop :=
  quickPrime (t (k + 1)) = true ∧ t k + (k + 1) ≤ t (k + 1) ∧
  t (k + 1) < 720 * 720 ∧
  ∀ d : Fin (t (k + 1) - (t k + (k + 1))), quickPrime (t k + (k + 1) + d.val) = false

private abbrev Witness (k : ℕ) : Prop :=
  quickPrime (q k) = true ∧ t k < q k ∧ q k ≤ t k + k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step0 : ∀ i : Fin 20, Step (0 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step20 : ∀ i : Fin 20, Step (20 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step40 : ∀ i : Fin 20, Step (40 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step60 : ∀ i : Fin 20, Step (60 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step80 : ∀ i : Fin 20, Step (80 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step100 : ∀ i : Fin 20, Step (100 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step120 : ∀ i : Fin 20, Step (120 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step140 : ∀ i : Fin 20, Step (140 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step160 : ∀ i : Fin 20, Step (160 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step180 : ∀ i : Fin 20, Step (180 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step200 : ∀ i : Fin 20, Step (200 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step220 : ∀ i : Fin 20, Step (220 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step240 : ∀ i : Fin 20, Step (240 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step260 : ∀ i : Fin 20, Step (260 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step280 : ∀ i : Fin 20, Step (280 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step300 : ∀ i : Fin 20, Step (300 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step320 : ∀ i : Fin 20, Step (320 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step340 : ∀ i : Fin 20, Step (340 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step360 : ∀ i : Fin 20, Step (360 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step380 : ∀ i : Fin 20, Step (380 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step400 : ∀ i : Fin 20, Step (400 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step420 : ∀ i : Fin 20, Step (420 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step440 : ∀ i : Fin 20, Step (440 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step460 : ∀ i : Fin 20, Step (460 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step480 : ∀ i : Fin 20, Step (480 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step500 : ∀ i : Fin 20, Step (500 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step520 : ∀ i : Fin 20, Step (520 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step540 : ∀ i : Fin 20, Step (540 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step560 : ∀ i : Fin 20, Step (560 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step580 : ∀ i : Fin 20, Step (580 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step600 : ∀ i : Fin 20, Step (600 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step620 : ∀ i : Fin 20, Step (620 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step640 : ∀ i : Fin 20, Step (640 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step660 : ∀ i : Fin 20, Step (660 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step680 : ∀ i : Fin 20, Step (680 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step700 : ∀ i : Fin 20, Step (700 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step720 : ∀ i : Fin 20, Step (720 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step740 : ∀ i : Fin 20, Step (740 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step760 : ∀ i : Fin 20, Step (760 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step780 : ∀ i : Fin 20, Step (780 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step800 : ∀ i : Fin 20, Step (800 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step820 : ∀ i : Fin 20, Step (820 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step840 : ∀ i : Fin 20, Step (840 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step860 : ∀ i : Fin 20, Step (860 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step880 : ∀ i : Fin 20, Step (880 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step900 : ∀ i : Fin 20, Step (900 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step920 : ∀ i : Fin 20, Step (920 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step940 : ∀ i : Fin 20, Step (940 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step960 : ∀ i : Fin 20, Step (960 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem step980 : ∀ i : Fin 20, Step (980 + i.val) := by
  decide +kernel

private theorem stepAll (k : ℕ) (hk1 : k < 1000) : Step k := by
  by_cases h25 : k < 500
  ·
    by_cases h12 : k < 240
    ·
      by_cases h6 : k < 120
      ·
        by_cases h3 : k < 60
        ·
          by_cases h1 : k < 20
          ·
            have h := step0 ⟨k - 0, by omega⟩
            have he : 0 + (k - 0) = k := by omega
            simpa only [he] using h
          ·
            by_cases h2 : k < 40
            ·
              have h := step20 ⟨k - 20, by omega⟩
              have he : 20 + (k - 20) = k := by omega
              simpa only [he] using h
            ·
              have h := step40 ⟨k - 40, by omega⟩
              have he : 40 + (k - 40) = k := by omega
              simpa only [he] using h
        ·
          by_cases h4 : k < 80
          ·
            have h := step60 ⟨k - 60, by omega⟩
            have he : 60 + (k - 60) = k := by omega
            simpa only [he] using h
          ·
            by_cases h5 : k < 100
            ·
              have h := step80 ⟨k - 80, by omega⟩
              have he : 80 + (k - 80) = k := by omega
              simpa only [he] using h
            ·
              have h := step100 ⟨k - 100, by omega⟩
              have he : 100 + (k - 100) = k := by omega
              simpa only [he] using h
      ·
        by_cases h9 : k < 180
        ·
          by_cases h7 : k < 140
          ·
            have h := step120 ⟨k - 120, by omega⟩
            have he : 120 + (k - 120) = k := by omega
            simpa only [he] using h
          ·
            by_cases h8 : k < 160
            ·
              have h := step140 ⟨k - 140, by omega⟩
              have he : 140 + (k - 140) = k := by omega
              simpa only [he] using h
            ·
              have h := step160 ⟨k - 160, by omega⟩
              have he : 160 + (k - 160) = k := by omega
              simpa only [he] using h
        ·
          by_cases h10 : k < 200
          ·
            have h := step180 ⟨k - 180, by omega⟩
            have he : 180 + (k - 180) = k := by omega
            simpa only [he] using h
          ·
            by_cases h11 : k < 220
            ·
              have h := step200 ⟨k - 200, by omega⟩
              have he : 200 + (k - 200) = k := by omega
              simpa only [he] using h
            ·
              have h := step220 ⟨k - 220, by omega⟩
              have he : 220 + (k - 220) = k := by omega
              simpa only [he] using h
    ·
      by_cases h18 : k < 360
      ·
        by_cases h15 : k < 300
        ·
          by_cases h13 : k < 260
          ·
            have h := step240 ⟨k - 240, by omega⟩
            have he : 240 + (k - 240) = k := by omega
            simpa only [he] using h
          ·
            by_cases h14 : k < 280
            ·
              have h := step260 ⟨k - 260, by omega⟩
              have he : 260 + (k - 260) = k := by omega
              simpa only [he] using h
            ·
              have h := step280 ⟨k - 280, by omega⟩
              have he : 280 + (k - 280) = k := by omega
              simpa only [he] using h
        ·
          by_cases h16 : k < 320
          ·
            have h := step300 ⟨k - 300, by omega⟩
            have he : 300 + (k - 300) = k := by omega
            simpa only [he] using h
          ·
            by_cases h17 : k < 340
            ·
              have h := step320 ⟨k - 320, by omega⟩
              have he : 320 + (k - 320) = k := by omega
              simpa only [he] using h
            ·
              have h := step340 ⟨k - 340, by omega⟩
              have he : 340 + (k - 340) = k := by omega
              simpa only [he] using h
      ·
        by_cases h21 : k < 420
        ·
          by_cases h19 : k < 380
          ·
            have h := step360 ⟨k - 360, by omega⟩
            have he : 360 + (k - 360) = k := by omega
            simpa only [he] using h
          ·
            by_cases h20 : k < 400
            ·
              have h := step380 ⟨k - 380, by omega⟩
              have he : 380 + (k - 380) = k := by omega
              simpa only [he] using h
            ·
              have h := step400 ⟨k - 400, by omega⟩
              have he : 400 + (k - 400) = k := by omega
              simpa only [he] using h
        ·
          by_cases h23 : k < 460
          ·
            by_cases h22 : k < 440
            ·
              have h := step420 ⟨k - 420, by omega⟩
              have he : 420 + (k - 420) = k := by omega
              simpa only [he] using h
            ·
              have h := step440 ⟨k - 440, by omega⟩
              have he : 440 + (k - 440) = k := by omega
              simpa only [he] using h
          ·
            by_cases h24 : k < 480
            ·
              have h := step460 ⟨k - 460, by omega⟩
              have he : 460 + (k - 460) = k := by omega
              simpa only [he] using h
            ·
              have h := step480 ⟨k - 480, by omega⟩
              have he : 480 + (k - 480) = k := by omega
              simpa only [he] using h
  ·
    by_cases h37 : k < 740
    ·
      by_cases h31 : k < 620
      ·
        by_cases h28 : k < 560
        ·
          by_cases h26 : k < 520
          ·
            have h := step500 ⟨k - 500, by omega⟩
            have he : 500 + (k - 500) = k := by omega
            simpa only [he] using h
          ·
            by_cases h27 : k < 540
            ·
              have h := step520 ⟨k - 520, by omega⟩
              have he : 520 + (k - 520) = k := by omega
              simpa only [he] using h
            ·
              have h := step540 ⟨k - 540, by omega⟩
              have he : 540 + (k - 540) = k := by omega
              simpa only [he] using h
        ·
          by_cases h29 : k < 580
          ·
            have h := step560 ⟨k - 560, by omega⟩
            have he : 560 + (k - 560) = k := by omega
            simpa only [he] using h
          ·
            by_cases h30 : k < 600
            ·
              have h := step580 ⟨k - 580, by omega⟩
              have he : 580 + (k - 580) = k := by omega
              simpa only [he] using h
            ·
              have h := step600 ⟨k - 600, by omega⟩
              have he : 600 + (k - 600) = k := by omega
              simpa only [he] using h
      ·
        by_cases h34 : k < 680
        ·
          by_cases h32 : k < 640
          ·
            have h := step620 ⟨k - 620, by omega⟩
            have he : 620 + (k - 620) = k := by omega
            simpa only [he] using h
          ·
            by_cases h33 : k < 660
            ·
              have h := step640 ⟨k - 640, by omega⟩
              have he : 640 + (k - 640) = k := by omega
              simpa only [he] using h
            ·
              have h := step660 ⟨k - 660, by omega⟩
              have he : 660 + (k - 660) = k := by omega
              simpa only [he] using h
        ·
          by_cases h35 : k < 700
          ·
            have h := step680 ⟨k - 680, by omega⟩
            have he : 680 + (k - 680) = k := by omega
            simpa only [he] using h
          ·
            by_cases h36 : k < 720
            ·
              have h := step700 ⟨k - 700, by omega⟩
              have he : 700 + (k - 700) = k := by omega
              simpa only [he] using h
            ·
              have h := step720 ⟨k - 720, by omega⟩
              have he : 720 + (k - 720) = k := by omega
              simpa only [he] using h
    ·
      by_cases h43 : k < 860
      ·
        by_cases h40 : k < 800
        ·
          by_cases h38 : k < 760
          ·
            have h := step740 ⟨k - 740, by omega⟩
            have he : 740 + (k - 740) = k := by omega
            simpa only [he] using h
          ·
            by_cases h39 : k < 780
            ·
              have h := step760 ⟨k - 760, by omega⟩
              have he : 760 + (k - 760) = k := by omega
              simpa only [he] using h
            ·
              have h := step780 ⟨k - 780, by omega⟩
              have he : 780 + (k - 780) = k := by omega
              simpa only [he] using h
        ·
          by_cases h41 : k < 820
          ·
            have h := step800 ⟨k - 800, by omega⟩
            have he : 800 + (k - 800) = k := by omega
            simpa only [he] using h
          ·
            by_cases h42 : k < 840
            ·
              have h := step820 ⟨k - 820, by omega⟩
              have he : 820 + (k - 820) = k := by omega
              simpa only [he] using h
            ·
              have h := step840 ⟨k - 840, by omega⟩
              have he : 840 + (k - 840) = k := by omega
              simpa only [he] using h
      ·
        by_cases h46 : k < 920
        ·
          by_cases h44 : k < 880
          ·
            have h := step860 ⟨k - 860, by omega⟩
            have he : 860 + (k - 860) = k := by omega
            simpa only [he] using h
          ·
            by_cases h45 : k < 900
            ·
              have h := step880 ⟨k - 880, by omega⟩
              have he : 880 + (k - 880) = k := by omega
              simpa only [he] using h
            ·
              have h := step900 ⟨k - 900, by omega⟩
              have he : 900 + (k - 900) = k := by omega
              simpa only [he] using h
        ·
          by_cases h48 : k < 960
          ·
            by_cases h47 : k < 940
            ·
              have h := step920 ⟨k - 920, by omega⟩
              have he : 920 + (k - 920) = k := by omega
              simpa only [he] using h
            ·
              have h := step940 ⟨k - 940, by omega⟩
              have he : 940 + (k - 940) = k := by omega
              simpa only [he] using h
          ·
            by_cases h49 : k < 980
            ·
              have h := step960 ⟨k - 960, by omega⟩
              have he : 960 + (k - 960) = k := by omega
              simpa only [he] using h
            ·
              have h := step980 ⟨k - 980, by omega⟩
              have he : 980 + (k - 980) = k := by omega
              simpa only [he] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem wit501 : ∀ i : Fin 25, Witness (501 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem wit526 : ∀ i : Fin 25, Witness (526 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem wit551 : ∀ i : Fin 25, Witness (551 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem wit576 : ∀ i : Fin 25, Witness (576 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem wit601 : ∀ i : Fin 25, Witness (601 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem wit626 : ∀ i : Fin 25, Witness (626 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem wit651 : ∀ i : Fin 25, Witness (651 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem wit676 : ∀ i : Fin 25, Witness (676 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem wit701 : ∀ i : Fin 25, Witness (701 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem wit726 : ∀ i : Fin 25, Witness (726 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem wit751 : ∀ i : Fin 25, Witness (751 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem wit776 : ∀ i : Fin 25, Witness (776 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem wit801 : ∀ i : Fin 25, Witness (801 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem wit826 : ∀ i : Fin 25, Witness (826 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem wit851 : ∀ i : Fin 25, Witness (851 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem wit876 : ∀ i : Fin 25, Witness (876 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem wit901 : ∀ i : Fin 25, Witness (901 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem wit926 : ∀ i : Fin 25, Witness (926 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem wit951 : ∀ i : Fin 25, Witness (951 + i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem wit976 : ∀ i : Fin 25, Witness (976 + i.val) := by
  decide +kernel

private theorem witAll (k : ℕ) (hk0 : 501 ≤ k) (hk1 : k < 1001) : Witness k := by
  by_cases h10 : k < 751
  ·
    by_cases h5 : k < 626
    ·
      by_cases h2 : k < 551
      ·
        by_cases h1 : k < 526
        ·
          have h := wit501 ⟨k - 501, by omega⟩
          have he : 501 + (k - 501) = k := by omega
          simpa only [he] using h
        ·
          have h := wit526 ⟨k - 526, by omega⟩
          have he : 526 + (k - 526) = k := by omega
          simpa only [he] using h
      ·
        by_cases h3 : k < 576
        ·
          have h := wit551 ⟨k - 551, by omega⟩
          have he : 551 + (k - 551) = k := by omega
          simpa only [he] using h
        ·
          by_cases h4 : k < 601
          ·
            have h := wit576 ⟨k - 576, by omega⟩
            have he : 576 + (k - 576) = k := by omega
            simpa only [he] using h
          ·
            have h := wit601 ⟨k - 601, by omega⟩
            have he : 601 + (k - 601) = k := by omega
            simpa only [he] using h
    ·
      by_cases h7 : k < 676
      ·
        by_cases h6 : k < 651
        ·
          have h := wit626 ⟨k - 626, by omega⟩
          have he : 626 + (k - 626) = k := by omega
          simpa only [he] using h
        ·
          have h := wit651 ⟨k - 651, by omega⟩
          have he : 651 + (k - 651) = k := by omega
          simpa only [he] using h
      ·
        by_cases h8 : k < 701
        ·
          have h := wit676 ⟨k - 676, by omega⟩
          have he : 676 + (k - 676) = k := by omega
          simpa only [he] using h
        ·
          by_cases h9 : k < 726
          ·
            have h := wit701 ⟨k - 701, by omega⟩
            have he : 701 + (k - 701) = k := by omega
            simpa only [he] using h
          ·
            have h := wit726 ⟨k - 726, by omega⟩
            have he : 726 + (k - 726) = k := by omega
            simpa only [he] using h
  ·
    by_cases h15 : k < 876
    ·
      by_cases h12 : k < 801
      ·
        by_cases h11 : k < 776
        ·
          have h := wit751 ⟨k - 751, by omega⟩
          have he : 751 + (k - 751) = k := by omega
          simpa only [he] using h
        ·
          have h := wit776 ⟨k - 776, by omega⟩
          have he : 776 + (k - 776) = k := by omega
          simpa only [he] using h
      ·
        by_cases h13 : k < 826
        ·
          have h := wit801 ⟨k - 801, by omega⟩
          have he : 801 + (k - 801) = k := by omega
          simpa only [he] using h
        ·
          by_cases h14 : k < 851
          ·
            have h := wit826 ⟨k - 826, by omega⟩
            have he : 826 + (k - 826) = k := by omega
            simpa only [he] using h
          ·
            have h := wit851 ⟨k - 851, by omega⟩
            have he : 851 + (k - 851) = k := by omega
            simpa only [he] using h
    ·
      by_cases h17 : k < 926
      ·
        by_cases h16 : k < 901
        ·
          have h := wit876 ⟨k - 876, by omega⟩
          have he : 876 + (k - 876) = k := by omega
          simpa only [he] using h
        ·
          have h := wit901 ⟨k - 901, by omega⟩
          have he : 901 + (k - 901) = k := by omega
          simpa only [he] using h
      ·
        by_cases h18 : k < 951
        ·
          have h := wit926 ⟨k - 926, by omega⟩
          have he : 926 + (k - 926) = k := by omega
          simpa only [he] using h
        ·
          by_cases h19 : k < 976
          ·
            have h := wit951 ⟨k - 951, by omega⟩
            have he : 951 + (k - 951) = k := by omega
            simpa only [he] using h
          ·
            have h := wit976 ⟨k - 976, by omega⟩
            have he : 976 + (k - 976) = k := by omega
            simpa only [he] using h

set_option maxRecDepth 8192 in
private theorem eq_t (k : ℕ) (hk : k ≤ 1000) : b k = t k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨hp, ht, hbound, hn⟩ := stepAll k (by omega)
    have hprev := ih (by omega)
    change sInf {p : ℕ | p.Prime ∧ b k + (k + 1) ≤ p} = t (k + 1)
    rw [hprev]
    let S : Set ℕ := {p : ℕ | p.Prime ∧ t k + (k + 1) ≤ p}
    change sInf S = t (k + 1)
    have hmem : t (k + 1) ∈ S := ⟨quickPrime_sound hp, ht⟩
    refine le_antisymm (Nat.sInf_le hmem) ?_
    have hmin : sInf S ∈ S := Nat.sInf_mem ⟨_, hmem⟩
    change (sInf S).Prime ∧ t k + (k + 1) ≤ sInf S at hmin
    by_contra! hlt
    let j : Fin (t (k + 1) - (t k + (k + 1))) :=
      ⟨sInf S - (t k + (k + 1)), by omega⟩
    have hj : t k + (k + 1) + j.val = sInf S := by
      change t k + (k + 1) + (sInf S - (t k + (k + 1))) = sInf S
      omega
    have hprime := quickPrime_complete hmin.1 (lt_trans hlt hbound)
    have hfalse : quickPrime (sInf S) = false := by
      simpa only [hj] using hn j
    have hbad : true = false := hprime.symm.trans hfalse
    cases hbad

theorem proof : OMA.R_oeis_a093504_R1_H2_R2.H2 := by
  intro k hk hk'
  obtain ⟨h1,h2,h3⟩ := witAll k (by omega) (by omega)
  rw [eq_t k hk']
  exact ⟨q k,quickPrime_sound h1,h2,h3⟩

end A093504Bridge

theorem OMA.solution : OMA.R_oeis_a093504_R1_H2_R2.H2 := A093504Bridge.proof
