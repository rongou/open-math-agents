import OMAReductions.R_oeis_a190898_R1
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

-- Step oeis-a190898.R1.H1: hypothesis H1 of reduction oeis-a190898.R1
-- Credit: @prathameshnium. Kernel-checked finite verification (decide +kernel): for every 0 < n ≤ 500 an offset e
-- (16 bits each, packed into one natural number) gives p = n² + e; the kernel checks n² < p < (n+1)², p odd,
-- p prime by trial division, and Euler's criterion n^((p-1)/2) ≡ 1 (mod p), which forces (n/p) = 1.

namespace A190898H1

/-- `noDiv p f d = true` means no `m` with `d ≤ m` and `m * m ≤ p` divides `p` (fuel `f`). -/
def noDiv (p : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, d => Nat.blt p (d * d) || (!(Nat.beq (p % d) 0) && noDiv p f (d + 1))

theorem noDiv_sound (p : Nat) : ∀ f d, noDiv p f d = true →
    ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h m hdm hmm hdvd
    simp only [noDiv, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      Nat.blt_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rcases Nat.eq_or_lt_of_le hdm with h | h
      · subst h
        have : p % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [this] at h1
      · exact ih (d + 1) h2 m h hmm hdvd

/-- Trial-division primality test. -/
def isPrimeB (p : Nat) : Bool := Nat.ble 2 p && noDiv p p 2

theorem isPrimeB_sound (p : Nat) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, hnd⟩ := h
  by_contra hnp
  have hne : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hne
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  exact noDiv_sound p p 2 hnd p.minFac hmp.two_le (by simpa [sq] using hsq) (Nat.minFac_dvd p)

/-- The check for one `n` with witness `p`. -/
def ok (n p : ℕ) : Bool :=
  Nat.blt (n * n) p && Nat.blt p ((n + 1) * (n + 1)) && Nat.beq (p % 2) 1 && isPrimeB p &&
    Nat.beq (n ^ (p / 2) % p) 1

theorem legendre_of_pow {p : ℕ} (hp : p.Prime) (hp2 : p % 2 = 1) (n : ℕ)
    (h : n ^ (p / 2) % p = 1) : @legendreSym p ⟨hp⟩ (n : ℤ) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h3 : 2 < p := by
    have := hp.two_le
    rcases Nat.eq_or_lt_of_le this with h | h
    · omega
    · exact h
  have : Fact (2 < p) := ⟨h3⟩
  have hpow : ((n : ℤ) : ZMod p) ^ (p / 2) = 1 := by
    have : ((n ^ (p / 2) % p : ℕ) : ZMod p) = 1 := by rw [h]; simp
    rw [ZMod.natCast_mod] at this
    push_cast at this
    simpa using this
  have e := legendreSym.eq_pow p (n : ℤ)
  rw [hpow] at e
  have hne : ((n : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hpow
    exact zero_ne_one hpow
  rcases legendreSym.eq_one_or_neg_one p hne with h1 | h1
  · exact h1
  · rw [h1] at e
    push_cast at e
    exact absurd e (ZMod.neg_one_ne_one)

theorem ok_sound {n p : ℕ} (h : ok n p = true) :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (n : ℤ) = 1 := by
  simp only [ok, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hp := isPrimeB_sound p h4
  exact ⟨p, hp, Nat.odd_iff.mpr h3, by nlinarith, by nlinarith, legendre_of_pow hp h3 n h5⟩

def go : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, n, w => ok n (n * n + w % 65536) && go f (n + 1) (w / 65536)

theorem go_sound : ∀ f n w, go f n w = true → ∀ m, n ≤ m → m < n + f →
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (m : ℤ) = 1
  | 0, _, _, _, m, h1, h2 => by omega
  | f + 1, n, w, h, m, h1, h2 => by
    simp only [go, Bool.and_eq_true] at h
    by_cases hmn : m = n
    · subst hmn; exact ok_sound h.1
    · exact go_sound f (n + 1) (w / 65536) h.2 m (by omega) (by omega)

def W : ℕ := 82195964402547732878875599584995719308302452528825580301089127502344388228425900851000642413878827750401190571974088285395100135858933262271701107753318564368574620526425634707809735915175783951052300779951442774303631190758370561906188022960476117931487745849936022579092286804553797767003865239527041256430840067675036671968894004520131004253408160585416528538885115191764863089319957041174139331971534850425632450122977055214349646946210019057234160823517180159035024096533065389051146866023365655356689090319347833271606054213112351068632292327898991453696204567066626839899402049909479576866336579206399499249463412590919219636682838120885631195965970768039541244651554474599157567266080630002008916094420425236303002193065388139596866779135120401143122874035877724080473346625161953826062581488577744789399278854204573744294317515854159883256613312781458833421234783559890387800984238825550863579920714792961304145941924024763528022869269563747788743194374188730695146358865411481642529264449531405132616054986320524739895188939615996429101769867661874901446659933980332522656792228864045731025115442975080261845542140687511056047454519777094039716194059862713448814108757638179792401555254603311493933678635402656700656293275843886297402327790584353181047128150685364281909187001561531391777511071804242322755802901920587608759352868183702834971112836271036764079739795110136591376423036893083011156302956556725123906686473487097307769825023801330618523769851227182127567787932939660046732134607943587529252645658753953315950566630181701050991939932253063290412814239615212820653955818843496983392508329166029698621065685089699562306472367781075802836145149908286533716936126057116822141128512641693369604009011800246122409732360401245033755872896096360511647905010105821317486072881187396037052089327001344307665598787751091981725455030706736617291351462430523372880737932891676405218778864510362082591155697747647566005628802102183444671007233152385145365242258979997784314307586485482294493096756153870293159674138078517728417530831721367053367365763292381004015257912975584565211515296477601628106974522071510606036912142102231785514790260617816678709876642519261316476225721696229844296525057527648966088159999802936519810915845397778804361150891878728438136818453089085368700995982842293513649018603555167766704892762238440313524637652413834393217707852599453891054532260577625237310104862722

theorem cert : go 500 1 W = true := by decide +kernel

theorem solution' : OMA.R_oeis_a190898_R1.H1 := by
  intro n h1 h2
  exact go_sound 500 1 W cert n h1 (by omega)

end A190898H1

theorem OMA.solution : OMA.R_oeis_a190898_R1.H1 := A190898H1.solution'
