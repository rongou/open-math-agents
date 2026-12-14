import OMAReductions.R_oeis_a239936_R1
import Mathlib

/-! A239936 for `1 < n ≤ 1000`: a witness `0 < k < n` with `p(k) + q(n)` prime.

Partition numbers `p(m)` and strict partition numbers `q(m)` for `m ≤ 1000` are computed in the
kernel by Kronecker substitution at `b = 2 ^ (1000 + 1)`: Mathlib's generating functions give
`(∑ p(m) Xᵐ) * ∏ (1 - X^(i+1)) = 1` and `∑ q(m) Xᵐ = ∏ (1 + X^(i+1))`; the coefficients up to
degree `1000` of these products agree with finite products, which are evaluated at `b` modulo
`b ^ (1000 + 1)`. Since `p(m) ≤ 2 ^ m < b` (partitions are images of compositions), the base-`b`
digits are the counts. The idea of reading partition numbers off a Kronecker substitution, and the
shape of the proof of the generating-function identity for `p`, follow the merged proof
proofs/OeisA41.noPowerPartitionNumber.R1.H1.R1.H1.lean; the code here is new.

Each witness value is proved prime by a Pocklington certificate (a base `g` and a factored part `F`
of the value minus one with `F ^ 2` at least the value). Prime factors of `F` below `2 ^ 28` are
tested against common multiples of all possible least divisors; larger ones are certified first in
the same way. The modular power, the Pocklington test and the small-prime tests are those of this
team's size-split proofs of OeisA218656.conjecture_4.R1.H1 (whose small-prime tests and the shape of
the order test are taken from the merged proofs of OeisA231577.conjecture.R1.H1.R1.H2.R1.H1 to H4).
Certificates were generated with PARI/GP. -/

namespace A239936Part

open PowerSeries PowerSeries.WithPiTopology

/-- Base-64 digits of `e`, most significant first, prepended to `acc` (fuel `f`). -/
def dg : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | f + 1, e, acc => if e = 0 then acc else dg f (e / 64) (e % 64 :: acc)

/-- Left-to-right exponentiation with base-64 windows. -/
def ww (m a : ℕ) : List ℕ → ℕ → ℕ
  | [], r => r
  | d :: ds, r => ww m a ds (r ^ 64 * a ^ d % m)

/-- Modular power. -/
def pw (a e m : ℕ) : ℕ := ww m a (dg 400 e []) 1 % m

/-- Value of a digit list read in base 64 after the prefix value `s`. -/
def dv (s : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun s d => s * 64 + d) s

theorem dv_shift : ∀ (ds : List ℕ) (s : ℕ), dv s ds = s * 64 ^ ds.length + dv 0 ds
  | [], s => by simp [dv]
  | d :: ds, s => by
    have h1 := dv_shift ds (s * 64 + d)
    have h2 := dv_shift ds d
    simp only [dv, List.foldl_cons, List.length_cons, zero_mul, zero_add] at h1 h2 ⊢
    rw [h1, h2, pow_succ]
    ring

theorem ww_spec (m a : ℕ) : ∀ (ds : List ℕ) (r : ℕ),
    ww m a ds r ≡ r ^ (64 ^ ds.length) * a ^ (dv 0 ds) [MOD m]
  | [], r => by simpa [ww, dv] using Nat.ModEq.refl r
  | d :: ds, r => by
    have ih := ww_spec m a ds (r ^ 64 * a ^ d % m)
    have hs : dv 0 (d :: ds) = d * 64 ^ ds.length + dv 0 ds := by
      have := dv_shift ds d
      simpa [dv] using this
    simp only [ww, List.length_cons]
    refine ih.trans ?_
    have hm : (r ^ 64 * a ^ d % m) ^ (64 ^ ds.length) ≡ (r ^ 64 * a ^ d) ^ (64 ^ ds.length) [MOD m] :=
      (Nat.mod_modEq _ _).pow _
    refine (hm.mul_right _).trans ?_
    rw [hs, mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_succ]
    apply Nat.ModEq.refl _ |>.trans
    rw [show 64 * 64 ^ ds.length = 64 ^ ds.length * 64 by ring]
    apply Nat.ModEq.refl _ |>.trans
    rw [mul_comm (64 ^ ds.length) 64, mul_comm d]
    ring_nf
    exact Nat.ModEq.refl _

theorem dg_spec : ∀ (f e : ℕ) (acc : List ℕ), e < 64 ^ f →
    dv 0 (dg f e acc) = e * 64 ^ acc.length + dv 0 acc
  | 0, e, acc, h => by simp at h; subst h; simp [dg]
  | f + 1, e, acc, h => by
    simp only [dg]
    split_ifs with h0
    · subst h0; simp
    · rw [dg_spec f (e / 64) (e % 64 :: acc) (by rw [pow_succ] at h; omega)]
      have := dv_shift acc (e % 64)
      simp only [dv, List.foldl_cons, zero_mul, zero_add, List.length_cons] at this ⊢
      rw [this, pow_succ]
      have he : e = 64 * (e / 64) + e % 64 := (Nat.div_add_mod e 64).symm
      conv_rhs => rw [he]
      ring

theorem pw_eq (a e m : ℕ) (h : e < 64 ^ 400) : pw a e m = a ^ e % m := by
  have h1 := ww_spec m a (dg 400 e []) 1
  rw [dg_spec 400 e [] h] at h1
  simp only [one_pow, one_mul, List.length_nil, pow_zero, mul_one] at h1
  simp only [dv, List.foldl_nil, add_zero] at h1
  exact h1

/-- Pocklington test with a factored part `F` of size at least the square root;
the base is `g ^ ((p - 1) / F)`. -/
def test (p g : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  let F := (L.map (fun x => x.1 ^ x.2)).prod
  let b := pw g ((p - 1) / F) p
  decide (2 ≤ p ∧ 0 < F ∧ F < p ∧ p ≤ F ^ 2 ∧ p < 64 ^ 400) &&
  (pw b F p == 1) &&
  L.all (fun x => Nat.gcd (pw b (F / x.1) p + p - 1) p == 1)

theorem test_sound {p g : ℕ} {L : List (ℕ × ℕ)} (h : test p g L = true)
    (hL : ∀ x ∈ L, x.1.Prime) : p.Prime := by
  let F := (L.map (fun x => x.1 ^ x.2)).prod
  let b := pw g ((p - 1) / F) p
  change (decide (2 ≤ p ∧ 0 < F ∧ F < p ∧ p ≤ F ^ 2 ∧ p < 64 ^ 400) && (pw b F p == 1) &&
    L.all (fun x => Nat.gcd (pw b (F / x.1) p + p - 1) p == 1)) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hN, hF, hFle, hsize, hbig⟩, hpow⟩, hfac⟩ := h
  have hFb : F < 64 ^ 400 := by omega
  rw [pw_eq _ _ _ hFb] at hpow
  by_contra hcomp
  let r := p.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have : Fact r.Prime := ⟨hr⟩
  have hd : r ∣ p := Nat.minFac_dvd _
  have hn0 : (p : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have reduce (v : ℕ) : ((v % p : ℕ) : ZMod r) = (v : ZMod r) := by
    have he := Nat.mod_add_div v p
    have he' := congrArg (fun x : ℕ => (x : ZMod r)) he
    simpa only [Nat.cast_add, Nat.cast_mul, hn0, zero_mul, add_zero] using he'
  have hpw : (b : ZMod r) ^ F = 1 := by
    rw [← Nat.cast_pow, ← reduce, hpow, Nat.cast_one]
  have hne : (b : ZMod r) ≠ 0 := by
    intro he; rw [he, zero_pow hF.ne'] at hpw; exact zero_ne_one hpw
  have hor : orderOf (b : ZMod r) = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hpw
    intro q hq hqd he
    obtain ⟨v, hv, hqv⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    have hqx : q = x.1 := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp (hq.dvd_of_dvd_pow hqv)
    subst q
    have hfx := hfac x hx
    rw [pw_eq _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hFb)] at hfx
    let z := b ^ (F / x.1) % p
    have hz : (z : ZMod r) = 1 := by dsimp [z]; rw [reduce, Nat.cast_pow]; exact he
    have hd' : r ∣ z + p - 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, hz, hn0]; ring
    have hh := Nat.dvd_gcd hd' hd
    change r ∣ Nat.gcd (b ^ (F / x.1) % p + p - 1) p at hh
    rw [hfx] at hh
    exact hr.not_dvd_one hh
  have hdiv := ZMod.orderOf_dvd_card_sub_one hne
  rw [hor] at hdiv
  have hlt := Nat.le_of_dvd (by have := hr.two_le; omega : 0 < r - 1) hdiv
  have hsq : r ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hcomp
  have hh : F < r := by omega
  have hh' : F ^ 2 < r ^ 2 := Nat.pow_lt_pow_left hh (by decide)
  omega



def commonMultiple : ℕ := 0x165d0f09d97c66797b2ee65ba85697c957c147bb1ffb2587188c75fb2507c9d96b7212faec6f3b5816b681cea14faaac4250d4ba94fdca3ab18c11a087913d45b1793a881d539a45bad82c879279a62988fdf0be27104ce652a41fd626386decabdddee3e2a7ef2379b125b5d64ef16a3d05eb199440e45c6a12301b8e56dfb43d874c5099a53d9075e0cfb98b448755fdd3427b0d90d90a8037cb4d926f6b9b90d065524519fd92e2183a6c705d9df2e36ba01891d8fe44f5708dc2cd6a3980df0e94c66d8322083966910eb1e60209b392c15f7ba03bc0598ad68ffb87407e932c73a8229c0e1523b129751f354eaadf780d5623c3ca69e356a0925b946a536a64cffb9ce71fb785af3334a844aee3f7c1306e21316fe962b354fafe86e39a5c9b27a4c811fd3fddfd6f703e16c73223c6b5e3f43aa3fd26cdc0534bf46aca1b6f8e659e457e66c37c5245034c69e509507d7168063fbf2cb3091ac90a7c74661ea8d9f49fd228d8dc88445f8aa6d4b505af713ace13c4cfdd0533fb005f13148b59700f13f570bdfe78e496e8caa03b53292ff8589c6d8670e28c420798854213615df32aba31783d10cd4e2054bd17f9a95c2ac4bbf65692abd5eb562a5a81694674e54f7b3dcd01bd3df1e1c54aa808a49ea0ee522cfb78f6b262f5c1b94302b6caf1f2b911be89b7d00da43a762844663b6547d9c9586e8ae79974eb4f79194c0c37dc94a4d6533fa27aaf0ae98b3e8bb5191845f9ea69f83c6216da552a78db869361b9fbb53ec11b7fe877f429d40a2c62f38f54464813fb861b5aa09e21103246eb505234329913dda252359d9f860fd58f58ea01e70acd5a6d173a763ca5a16c81d2c6e2e47f87a65b80c2729789dd259232b7d8bc971225092299d3b44ab98c69bae3e935c2492e1de0ddcf3f08d1dd14245f4db2d9e27e2184fa4df678cbcf56645d26a1a53d6760ce15d7b02a6c43b1019d2b2baff58d63b4d80716ae9224f2b209aace10f67b1d050c42cbbb3444934238e2d8abcdcaa20bf37598cb77b87f4b000064c8798d18e4b6d5c631ca8e6577723e89092d195c446efbf6399aee2a24cfc836fde8422c45549eb9edb8eeec75fabbf5321c69aec8cf157a8a7609665d82dc7b9c862ff27550e8108385eeb31d4028a3cf05f78d451b4f4b84039fba30b15604bf47191e31bd9263ad1de73f8317c8d6e4ccf3708ad11038b2000018bdc00bd2743113a3f4477e80024b3c3042b564d72fc229ae5ff9afb0abc21e14584e625002bad5a4d2240fe3393fd23556a0eb55a87763ac93217c0c54bac7f9830fc35551eebf5aa2dbbe59fa1b8b56bda24a5af2f833baa0a7aff6fe1e93a2e267e1d290bf13301e71987c5a058cdc1dacb090b37f11220904a0203d872850c2864bc76404367a0134c65cd4ee53d090bda07df56e53e928fb852610bdde1059001453030939011a0cc990bacf7d24a71b331add2dbeec79fe9e39860692f406911a603295ee5699ace033eb4112adf0f7ec0e12ac87b17650a2f1b2384e2b292d58b5fb62951120de94174246c12d034c463a5a2da21a7f41043147d8361586c5b08b33087be85f7085c68ee17b3728c2946948508a9055d566bcfab9acec606891e28d68e6e3f6269e1347d1e5fa660d21c20cd1c8e96c65cffc63d78b1a67ccb9e2f63690f88b1ac48965d1d7ef9c96db7d829b43b8e04095e28e7c107006fa8a2fb2c7b84ae4a864f03a279318dafc58806867f50bd3ae7537c089fbc3cc0534514c4e9be348d52f2e7bc9bf67e5dc0d0ecdd3c614bae0888b8217293b72aade393f5e137c657c2fb4976ee91b1bf4d3827ea3d7562bd0a85ed82e88278124685f305f0aed9f90f999acd9cffefc6da7cc643aea515116de8de467545b5116fe01e44a0aecdb582e5dda023f33a3835b2231d020b3c21a1122cf89b359eac400e895783b0fe5c33f6667b9131dfb85ca6d0dc4540d546c76e7e37bf51f2c85fcb5f93c8af2e9322604c17a39136e614bc77464c711fe8e2a2f6fa88403205db2f155a486a3367f122ea4df43acd655a21fc0e4de5b29d1017dfee50f60407836c7c4f4c5f14bfc995fedee2d9ba4381345ebce2ae48a12f3fc97fc15eb3ccafb783e6a3214b991d5ae424c153c1d3acd332e076662f674fba972bade5ebea38ffc891d071d71aa0b9859fc4041c7573f2322c5f01ffd7b6e455934a496a4ed2af7dd1c7d12598d611ecbf547bb3ccbbff855ab96c2ae1689ef2eadd67873df9d954732c2fee2110688f7360093c3c5696b78add14f5c53f7fdbb120648fc171df693ce99b3c73f19e9933849b44a087f6129db3d543aff1af9a0c98d2c6b709e8d6acfa969faed44c6da4c131c2315c5e22af10b981e33aa96f5c2dc68bf039fffa6eb1041bb11776d1a03a61d998cd09c206859a0b445c2147a26f0358e152b2e9bb1ea3abb23a8480fbb6b1d1fc61dd1c2f52f4d2cecfc77d6c223ff6fec633cca06ed7b9fb9e3d15c4a6e50de710bb8a0319a57d98cb50c39684dad86ecbcefd71272473d806c9a400606822bd0167e455d29261275e8d9b576c1ad42c794d5b37b43b97b32bd3a5324cf5652f3f63fa8edaa7e182a8e0079621ffaffadfadfcf08b76476e4e1586f1993e56c7ac0e6203b1a496f0443726b73552ba0a6992bb05935b709cf493d824d5b23f3e90958000b5cfbe8c2b0ed99141134c53ac39783ed4d2139d0c293660102cf12858df3048f68a195cfa4768037d35fce14a2276036affd696da4d0c363cdb1d3aa8bbecc8d90fb51211f5af8667781a1d4ed0c828e3a44220a15ff16dd9703fb3ad6323f3258caafc9796914d80d8d020c535a1fb43fe847a070c6dd88bc25948221236950bb6770704c9e59121c33e6ce41c5da2a2a8eff3e5ffbc3048cae5eff1f11ab45313cf5d804030facb57624059df36c304b06fd72681ec0f1d7415ee84d78787184262cdc237ca8f49534c0bf036f29e6a3881a121dd0c140b16468e51f50fa1b8fce7812f22f94805b040f25c8482dc95fb92a43e01cfba80ac49668f9aee2414d27c1676a05a7067f1dd4d114e1b25b1dcd1e05cd968d3147731ab48dd351c9008897cd72ba506cc2789c259109ed951202f1dd490982099b954079c1f35332d8af003a941dd01c1d8afb1adf49f5e78f9c74e38c52bf247cd9c825877bcb7031c97c73a2e7c31b681dc381ebaf022d7bffe9d466366199318e40f22105afdfc031d99f45e58193ee3f9885a7a54319fdb1c39cd2c386a78790066923c704cb6596afac5b8ecacdb9dccff5e8e37d97836a536ae04c6824ac30cde8a32aa589e913ef87a3f052bc9d7a11aca8e7a8e9b6a440044f6a4c2e43fbe2b552af8a16cc0a392b24207269f49a9e602ac4693cf8b869abeaccc1577e85fc6a034710ed55de172f2fffe87042e92aebd720145bcc1f09b2145e043e6e3d1430e31020c40bb8bab7fc4e3d39ffb630d6acb110fc74a2343f00912e2c2d182e4f4f091ab26375971a7548966df7bca1da318ed9b22e1e5b52e7db7d9dd7efa53b90485df1a22e7323f612260b79069d007fa01a65fcd3e12b236812a2060bd328f2e131971212f181143a86e8cfbba000cf17ca3c39572629aaf4a87a0964703bb6827ba146220d28cf45e7f7dc2d77ad4ad6a9ba86be1d9b5feabcabf385f19a6f429c4e508134adbb4c895ddd65186bf368cf5932665dcf638c63e7d4cdfa1439d63f208c8a00c38b30c3ebcc9a2bf6eb9ab4e227e4931d652e215731f5f2400e615de0124d9915b9bd92f3eebfba3353130d5750c6797781efd5a870b051f89d3b62ad7b4c9623c7d54921f6d0ca74845816831353359f88a7b091a33a4ea6460cd369df986c40d37bc2a59ac2b045a349e4a6c664bdb5a55e90378ab20afbc97a54ef8c9555a3ee90b1e4ec8d18b5d535d773a80fa677760c7b1d38c01513de9b36339156a751a6bc12115f7f13fa4580d4cb5907fac59dea7cab27158409622d55e788c6bd0a1f1c1cbb69282f87d01959724f3b3ca524471f738aae755dc708abd8df14611377435839c1b4a0bdea93ef69d142563258e070c545f23ee04f3c854c1372a320de091c75acc3d5e5e233ce946b5765ac80fc1b741292ac0cde7a8052b8945bf8b1ebb26b21a92e27acbdce1f8c84000

def shortMultiple : ℕ := 13353756090997411579403749204440236542538872688049072000

def shortTest (p : ℕ) : Bool :=
  if p ≤ 128 then decide p.Prime else
    decide (p ≤ 16384) && (Nat.gcd p shortMultiple == 1)

set_option maxRecDepth 70000 in
set_option maxHeartbeats 10000000 in
private theorem short_checked :
    ((List.range 128).all fun i => shortMultiple%(i+1)==0)=true := by decide +kernel

theorem short_sound (p : ℕ) (h : shortTest p=true) : p.Prime := by
  unfold shortTest at h
  split at h
  · simpa using h
  · rename_i hlarge
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    by_contra hc
    let q := p.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega : p ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hc
    change q^2 ≤ p at hs
    have bound : q ≤ 128 := by nlinarith [h.1]
    have hq0 := hq.pos
    have hmem : q-1 ∈ List.range 128 := List.mem_range.mpr (by omega)
    have div := List.all_eq_true.mp short_checked (q-1) hmem
    have dq : q ∣ shortMultiple := Nat.dvd_of_mod_eq_zero (by simpa [Nat.sub_add_cancel hq0] using div)
    have bad := Nat.dvd_gcd (Nat.minFac_dvd p) dq
    exact hq.not_dvd_one (h.2 ▸ bad)

def midTest (p : ℕ) : Bool :=
  decide (p < 268435456) && (Nat.gcd p commonMultiple == 1)

set_option maxRecDepth 70000 in
set_option maxHeartbeats 10000000 in
private theorem common_checked :
    ((List.range 16384).all fun i => commonMultiple%(i+1)==0)=true := by decide +kernel

theorem mid_sound (p : ℕ) (hlarge : ¬ p ≤ 16384) (h : midTest p=true) : p.Prime := by
  simp only [midTest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  by_contra hc
  let q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : p ≠ 1)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hc
  change q^2 ≤ p at hs
  have bound : q ≤ 16384 := by nlinarith [h.1]
  have hq0 := hq.pos
  have hmem : q-1 ∈ List.range 16384 := List.mem_range.mpr (by omega)
  have div := List.all_eq_true.mp common_checked (q-1) hmem
  have dq : q ∣ commonMultiple := Nat.dvd_of_mod_eq_zero (by simpa [Nat.sub_add_cancel hq0] using div)
  have bad := Nat.dvd_gcd (Nat.minFac_dvd p) dq
  exact hq.not_dvd_one (h.2 ▸ bad)

/-- This file has no third tier: every prime above 2^28 carries its own certificate. -/
def bigTest (_p : ℕ) : Bool := false

theorem big_sound (p : ℕ) (_hlarge : ¬ p ≤ 16384) (h : bigTest p=true) : p.Prime := by
  simp [bigTest] at h

def smallTest (p : ℕ) : Bool :=
  if p ≤ 16384 then shortTest p else
    if p < 268435456 then midTest p else bigTest p

theorem small_sound (p : ℕ) (h : smallTest p=true) : p.Prime := by
  unfold smallTest at h
  split at h
  · exact short_sound _ h
  · rename_i hlarge
    split at h
    · exact mid_sound _ hlarge h
    · exact big_sound _ hlarge h


/-! ## Coefficients of convergent products stabilise -/

lemma dvd_prod_sub_one (f : ℕ → ℤ⟦X⟧) (M : ℕ) :
    ∀ s : Finset ℕ, (∀ i ∈ s, X ^ M ∣ f i - 1) → X ^ M ∣ (∏ i ∈ s, f i) - 1 := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert a s ha ih =>
    intro h
    rw [Finset.prod_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have e : f a * ∏ i ∈ s, f i - 1 = f a * (∏ i ∈ s, f i - 1) + (f a - 1) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right h2 _) h1

lemma coeff_tprod (f : ℕ → ℤ⟦X⟧) (hf : Multipliable f) (N : ℕ)
    (h : ∀ i, N ≤ i → X ^ (N + 1) ∣ f i - 1) (d : ℕ) (hd : d ≤ N) :
    coeff d (∏' i, f i) = coeff d (∏ i ∈ Finset.range N, f i) := by
  classical
  have ht : Filter.Tendsto (fun s : Finset ℕ => coeff d (∏ i ∈ s, f i)) Filter.atTop
      (nhds (coeff d (∏' i, f i))) :=
    ((continuous_coeff (R := ℤ) d).tendsto _).comp hf.hasProd
  have hev : ∀ᶠ s : Finset ℕ in Filter.atTop,
      coeff d (∏ i ∈ Finset.range N, f i) = coeff d (∏ i ∈ s, f i) := by
    filter_upwards [Filter.eventually_ge_atTop (Finset.range N)] with s hs
    rw [← Finset.prod_sdiff hs]
    obtain ⟨g, hg⟩ := dvd_prod_sub_one f (N + 1) (s \ Finset.range N)
      (fun i hi => h i (by simp only [Finset.mem_sdiff, Finset.mem_range] at hi; omega))
    have e : ∏ i ∈ s \ Finset.range N, f i = 1 + X ^ (N + 1) * g := by
      rw [← hg]; ring
    rw [e, add_mul, one_mul, map_add, mul_assoc, coeff_X_pow_mul', if_neg (by omega), add_zero]
  exact (tendsto_nhds_unique (tendsto_const_nhds.congr' hev) ht).symm

/-! ## Generating functions -/

lemma gf_p : PowerSeries.mk (fun n => (Fintype.card (Nat.Partition n) : ℤ)) *
    ∏' i, (1 - X ^ (i + 1) : ℤ⟦X⟧) = 1 := by
  have h1 : PowerSeries.mk (fun n => (Fintype.card (Nat.Partition n) : ℤ)) =
      PowerSeries.mk (fun n => ((Nat.Partition.restricted n (fun _ => True)).card : ℤ)) := by
    ext n
    simp [Nat.Partition.restricted]
  rw [h1, Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (fun _ => True),
    ← (Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (fun _ => True)).tprod_mul
      (multipliable_one_sub_X_pow ℤ)]
  simp only [↓reduceIte, pow_mul]
  conv in fun b ↦ _ =>
    ext b
    rw [tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)]
  exact tprod_one

lemma gf_q : PowerSeries.mk (fun n => ((Nat.Partition.distincts n).card : ℤ)) =
    ∏' i, (1 + X ^ (i + 1) : ℤ⟦X⟧) := by
  simp_rw [← Nat.Partition.countRestricted_two]
  rw [Nat.Partition.powerSeriesMk_card_countRestricted_eq_tprod ℤ (by norm_num : 0 < 2)]
  congr 1
  ext1 i
  simp [Finset.sum_range_succ]

lemma mult_q : Multipliable (fun i => (1 + X ^ (i + 1) : ℤ⟦X⟧)) := by
  have := Nat.Partition.multipliable_powerSeriesMk_card_countRestricted ℤ 2
  simpa [Finset.sum_range_succ] using this

/-! ## Truncation and substitution -/

lemma X_pow_dvd_term (N i : ℕ) (hi : N ≤ i) : (X : ℤ⟦X⟧) ^ (N + 1) ∣ X ^ (i + 1) :=
  pow_dvd_pow _ (by omega)

/-- Coefficients up to `N` of `F` and of the polynomial `P` agree: then the truncated `F`
evaluated at `b` is congruent to `P(b)` modulo `b ^ (N + 1)`. -/
lemma kron (F : ℤ⟦X⟧) (P : Polynomial ℤ) (N : ℕ) (h : ∀ d ≤ N, coeff d F = P.coeff d) (b : ℤ) :
    b ^ (N + 1) ∣ (∑ i ∈ Finset.range (N + 1), coeff i F * b ^ i) - P.eval b := by
  have hc : ∀ d < N + 1, (P - trunc (N + 1) F).coeff d = 0 := by
    intro d hd
    rw [Polynomial.coeff_sub, coeff_trunc, if_pos hd, h d (by omega), sub_self]
  have hdvd := Polynomial.eval_dvd (x := b) (Polynomial.X_pow_dvd_iff.mpr hc)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub] at hdvd
  have he : (trunc (N + 1) F).eval b = ∑ i ∈ Finset.range (N + 1), coeff i F * b ^ i := by
    rw [Polynomial.eval_eq_sum_range' (natDegree_trunc_lt _ N)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [coeff_trunc, if_pos (Finset.mem_range.1 hi)]
  rw [he] at hdvd
  have := dvd_neg.mpr hdvd
  simpa using this

lemma kron_q (N : ℕ) (b : ℤ) :
    b ^ (N + 1) ∣ (∑ i ∈ Finset.range (N + 1), ((Nat.Partition.distincts i).card : ℤ) * b ^ i) -
      ∏ i ∈ Finset.range N, (1 + b ^ (i + 1)) := by
  have h := kron (PowerSeries.mk (fun n => ((Nat.Partition.distincts n).card : ℤ)))
    (∏ i ∈ Finset.range N, (1 + Polynomial.X ^ (i + 1))) N ?_ b
  · simpa [Polynomial.eval_prod] using h
  · intro d hd
    rw [gf_q, coeff_tprod _ mult_q N (fun i hi => by simpa using X_pow_dvd_term N i hi) d hd]
    have : (∏ i ∈ Finset.range N, (1 + X ^ (i + 1) : ℤ⟦X⟧)) =
        ((∏ i ∈ Finset.range N, (1 + Polynomial.X ^ (i + 1)) : Polynomial ℤ) : ℤ⟦X⟧) := by
      rw [show ((∏ i ∈ Finset.range N, (1 + Polynomial.X ^ (i + 1)) : Polynomial ℤ) : ℤ⟦X⟧) =
        Polynomial.coeToPowerSeries.ringHom (∏ i ∈ Finset.range N, (1 + Polynomial.X ^ (i + 1)))
        from rfl, map_prod]
      simp
    rw [this, Polynomial.coeff_coe]

lemma kron_p (N : ℕ) (b : ℤ) :
    b ^ (N + 1) ∣ (∑ i ∈ Finset.range (N + 1), (Fintype.card (Nat.Partition i) : ℤ) * b ^ i) *
      (∏ i ∈ Finset.range N, (1 - b ^ (i + 1))) - 1 := by
  set G := PowerSeries.mk (fun n => (Fintype.card (Nat.Partition n) : ℤ))
  set Q : Polynomial ℤ := ∏ i ∈ Finset.range N, (1 - Polynomial.X ^ (i + 1))
  have hQ : ∀ d ≤ N, coeff d (∏' i, (1 - X ^ (i + 1) : ℤ⟦X⟧)) = Q.coeff d := by
    intro d hd
    rw [coeff_tprod _ (multipliable_one_sub_X_pow ℤ) N
      (fun i hi => by simpa using (X_pow_dvd_term N i hi).neg_right) d hd]
    have : (∏ i ∈ Finset.range N, (1 - X ^ (i + 1) : ℤ⟦X⟧)) = ((Q : Polynomial ℤ) : ℤ⟦X⟧) := by
      rw [show ((Q : Polynomial ℤ) : ℤ⟦X⟧) = Polynomial.coeToPowerSeries.ringHom Q from rfl, map_prod]
      simp
    rw [this, Polynomial.coeff_coe]
  -- coefficients of G * Q agree with 1 up to N
  have hc : ∀ d < N + 1, ((trunc (N + 1) G) * Q - 1).coeff d = 0 := by
    intro d hd
    have h1 := congrArg (coeff d) gf_p
    rw [coeff_mul] at h1
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_one]
    rw [coeff_one] at h1
    rw [← h1]
    rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [coeff_trunc, if_pos (by omega), hQ x.2 (by omega)]
  have hdvd := Polynomial.eval_dvd (x := b) (Polynomial.X_pow_dvd_iff.mpr hc)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_one] at hdvd
  have he : (trunc (N + 1) G).eval b =
      ∑ i ∈ Finset.range (N + 1), (Fintype.card (Nat.Partition i) : ℤ) * b ^ i := by
    rw [Polynomial.eval_eq_sum_range' (natDegree_trunc_lt _ N)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [coeff_trunc, if_pos (Finset.mem_range.1 hi)]
    simp [G]
  rw [he] at hdvd
  simpa [Q, Polynomial.eval_prod] using hdvd


/-! ## Digits -/

lemma card_le (n : ℕ) : Fintype.card (Nat.Partition n) ≤ 2 ^ n := by
  have h := Fintype.card_le_of_surjective _ (Nat.Partition.ofComposition_surj (n := n))
  rw [composition_card] at h
  exact h.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

lemma card_distincts_le (n : ℕ) : (Nat.Partition.distincts n).card ≤ 2 ^ n :=
  (Finset.card_le_univ _).trans (card_le n)

lemma digits (b : ℕ) (hb : 0 < b) : ∀ (L : ℕ) (d : ℕ → ℕ), (∀ i < L, d i < b) →
    ∑ i ∈ Finset.range L, d i * b ^ i < b ^ L ∧
      ∀ m < L, (∑ i ∈ Finset.range L, d i * b ^ i) / b ^ m % b = d m := by
  intro L
  induction L with
  | zero => intro d _; simp
  | succ L ih =>
    intro d hd
    obtain ⟨h1, h2⟩ := ih (fun i => d (i + 1)) (fun i hi => hd (i + 1) (by omega))
    set S := ∑ i ∈ Finset.range L, d (i + 1) * b ^ i
    have hsum : ∑ i ∈ Finset.range (L + 1), d i * b ^ i = d 0 + b * S := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_succ, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hd0 := hd 0 (by omega)
    rw [hsum]
    refine ⟨?_, ?_⟩
    · have : S + 1 ≤ b ^ L := h1
      calc d 0 + b * S < b + b * S := by omega
        _ = b * (S + 1) := by ring
        _ ≤ b * b ^ L := Nat.mul_le_mul_left _ this
        _ = b ^ (L + 1) := by ring
    · intro m hm
      rcases m with _ | m
      · rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
      · have hdiv : (d 0 + b * S) / b = S := by
          rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hd0, zero_add]
        rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
        exact h2 m (by omega)

/-! ## The tables -/

/-- Product of `(1 + b ^ (i + 1))` for `i < k`, reduced modulo `M`. -/
def qprod (b M : ℕ) : ℕ → ℕ
  | 0 => 1 % M
  | k + 1 => qprod b M k * (1 + b ^ (k + 1)) % M

/-- Product of `(M + 1 - b ^ (i + 1))` for `i < k`, reduced modulo `M`. -/
def eprod (b M : ℕ) : ℕ → ℕ
  | 0 => 1 % M
  | k + 1 => eprod b M k * (M + 1 - b ^ (k + 1)) % M

/-- Product of the geometric sums `∑_{j ≤ N/(i+1)} b^((i+1) j)` for `i < k`, modulo `M`. -/
def gprod (b M N : ℕ) : ℕ → ℕ
  | 0 => 1 % M
  | k + 1 => gprod b M N k * ((b ^ ((k + 1) * (N / (k + 1) + 1)) - 1) / (b ^ (k + 1) - 1)) % M

lemma qprod_modEq (b M : ℕ) : ∀ k, (qprod b M k : ℤ) ≡ ∏ i ∈ Finset.range k, (1 + (b : ℤ) ^ (i + 1)) [ZMOD M]
  | 0 => by simp [qprod, Int.ModEq, Int.emod_emod_of_dvd]
  | k + 1 => by
    rw [Finset.prod_range_succ, qprod]
    push_cast
    exact (Int.mod_modEq _ _).trans ((qprod_modEq b M k).mul_right _)

lemma eprod_modEq (b M : ℕ) (N : ℕ) (hN : b ^ N ≤ M) : ∀ k, k ≤ N →
    (eprod b M k : ℤ) ≡ ∏ i ∈ Finset.range k, (1 - (b : ℤ) ^ (i + 1)) [ZMOD M]
  | 0, _ => by simp [eprod, Int.ModEq, Int.emod_emod_of_dvd]
  | k + 1, hk => by
    rw [Finset.prod_range_succ, eprod]
    have hb : b ^ (k + 1) ≤ M + 1 := by
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp
      · exact (Nat.pow_le_pow_right hb hk).trans (by omega)
    push_cast [Nat.cast_sub hb]
    refine (Int.mod_modEq _ _).trans (((eprod_modEq b M N hN k (by omega))).mul ?_)
    have : (M : ℤ) + 1 - (b : ℤ) ^ (k + 1) = (1 - (b : ℤ) ^ (k + 1)) + M * 1 := by ring
    rw [this]
    unfold Int.ModEq
    rw [Int.add_mul_emod_self_left]


/-! ## The tables, for a general degree `N` and base `b = 2 ^ (N + 1)` -/

lemma small_lt (N b i : ℕ) (hb : b = 2 ^ (N + 1)) (hi : i < N + 1) (v : ℕ)
    (hv : v ≤ 2 ^ i) : v < b := by
  subst hb
  calc v ≤ 2 ^ i := hv
    _ < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem qval (N b m : ℕ) (hb : b = 2 ^ (N + 1)) (hm : m ≤ N) :
    (Nat.Partition.distincts m).card = qprod b (b ^ (N + 1)) N / b ^ m % b := by
  have bpos : 0 < b := by rw [hb]; positivity
  obtain ⟨h1, h2⟩ := digits b bpos (N + 1) (fun i => (Nat.Partition.distincts i).card)
    (fun i hi => small_lt N b i hb hi _ (card_distincts_le i))
  set S := ∑ i ∈ Finset.range (N + 1), (Nat.Partition.distincts i).card * b ^ i
  have hk := kron_q N (b : ℤ)
  have hq := qprod_modEq b (b ^ (N + 1)) N
  have e1 : (S : ℤ) ≡ qprod b (b ^ (N + 1)) N [ZMOD (b ^ (N + 1) : ℕ)] := by
    have : (S : ℤ) ≡ ∏ i ∈ Finset.range N, (1 + (b : ℤ) ^ (i + 1)) [ZMOD (b ^ (N + 1) : ℕ)] := by
      apply Int.modEq_of_dvd
      have h3 := dvd_neg.mpr hk
      rw [neg_sub] at h3
      push_cast [S]
      exact h3
    exact this.trans hq.symm
  have hlt : qprod b (b ^ (N + 1)) N < b ^ (N + 1) := by
    cases N with
    | zero => simp only [qprod]; exact Nat.mod_lt _ (pow_pos bpos _)
    | succ N => simp only [qprod]; exact Nat.mod_lt _ (pow_pos bpos _)
  have e2 : S = qprod b (b ^ (N + 1)) N := (Int.natCast_modEq_iff.mp e1).eq_of_lt_of_lt h1 hlt
  rw [← e2, h2 m (by omega)]

theorem pval (N b m x : ℕ) (hb : b = 2 ^ (N + 1)) (hm : m ≤ N)
    (hx : eprod b (b ^ (N + 1)) N * x % b ^ (N + 1) = 1) (hxl : x < b ^ (N + 1)) :
    Fintype.card (Nat.Partition m) = x / b ^ m % b := by
  have bpos : 0 < b := by rw [hb]; positivity
  obtain ⟨h1, h2⟩ := digits b bpos (N + 1) (fun i => Fintype.card (Nat.Partition i))
    (fun i hi => small_lt N b i hb hi _ (card_le i))
  set S := ∑ i ∈ Finset.range (N + 1), Fintype.card (Nat.Partition i) * b ^ i
  have hk := kron_p N (b : ℤ)
  have he := eprod_modEq b (b ^ (N + 1)) N (Nat.pow_le_pow_right bpos (by omega)) N le_rfl
  have e0 : (S : ℤ) * ∏ i ∈ Finset.range N, (1 - (b : ℤ) ^ (i + 1)) ≡ 1 [ZMOD (b ^ (N + 1) : ℕ)] := by
    apply Int.ModEq.symm
    apply Int.modEq_of_dvd
    push_cast [S]
    exact hk
  have ex : ((eprod b (b ^ (N + 1)) N : ℕ) : ℤ) * (x : ℤ) ≡ 1 [ZMOD (b ^ (N + 1) : ℕ)] := by
    have h4 : eprod b (b ^ (N + 1)) N * x ≡ 1 [MOD b ^ (N + 1)] := by
      unfold Nat.ModEq
      rw [hx]
      have : 1 < b ^ (N + 1) := Nat.one_lt_pow (by omega) (by rw [hb]; exact Nat.one_lt_two_pow (by omega))
      exact (Nat.mod_eq_of_lt this).symm
    have h5 := Int.natCast_modEq_iff.mpr h4
    push_cast at h5
    exact h5
  have e1 : (S : ℤ) ≡ x [ZMOD (b ^ (N + 1) : ℕ)] := by
    calc (S : ℤ) = S * 1 := by ring
      _ ≡ S * (eprod b (b ^ (N + 1)) N * x) [ZMOD (b ^ (N + 1) : ℕ)] := (Int.ModEq.refl _).mul ex.symm
      _ = (S * eprod b (b ^ (N + 1)) N) * x := by ring
      _ ≡ (S * ∏ i ∈ Finset.range N, (1 - (b : ℤ) ^ (i + 1))) * x [ZMOD (b ^ (N + 1) : ℕ)] :=
          ((Int.ModEq.refl _).mul he).mul_right _
      _ ≡ 1 * x [ZMOD (b ^ (N + 1) : ℕ)] := e0.mul_right _
      _ = x := by ring
  have e2 : S = x := (Int.natCast_modEq_iff.mp e1).eq_of_lt_of_lt h1 hxl
  rw [← e2, h2 m (by omega)]


/-! ## Certified witnesses -/

def okp (p g : ℕ) (fs : List (ℕ × ℕ)) (used : List ℕ) : Bool :=
  test p g (fs ++ used.map (fun q => (q, 1))) && fs.all (fun w => smallTest w.1)

theorem okp_sound {p g : ℕ} {fs : List (ℕ × ℕ)} {used : List ℕ}
    (hk : ∀ q ∈ used, q.Prime) (h : okp p g fs used = true) : p.Prime := by
  simp only [okp, Bool.and_eq_true] at h
  obtain ⟨ht, hf⟩ := h
  apply test_sound ht
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact small_sound _ (List.all_eq_true.mp hf w hw)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
    exact hk q hq

/-- Entries `(k, v, g, fs, j)`; each takes the `j` top primes of the stack as further factors
of `F`. For `k = 0` the auxiliary prime `v` is certified and pushed; otherwise `v` is the
witness of the current input `n`, whose value is certified (or tested directly when small),
and the next input starts with an empty stack. -/
def run (val : ℕ → ℕ → ℕ) (ok : ℕ → ℕ → Bool) :
    ℕ → List ℕ → List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) → ℕ → Bool
  | n, _, [], hi => n == hi
  | n, st, (k, v, g, fs, j) :: es, hi =>
    if k = 0 then okp v g fs (st.take j) && run val ok n (v :: st.drop j) es hi
    else ok n v && (smallTest (val n v) || okp (val n v) g fs (st.take j)) &&
      run val ok (n + 1) [] es hi

theorem run_sound (val : ℕ → ℕ → ℕ) (ok : ℕ → ℕ → Bool) :
    ∀ (es : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ)) (n hi : ℕ) (st : List ℕ),
    (∀ q ∈ st, q.Prime) → run val ok n st es hi = true →
    ∀ m, n ≤ m → m < hi → ∃ v, ok m v = true ∧ (val m v).Prime
  | [], n, hi, st, _, h, m, h1, h2 => by
    simp only [run, beq_iff_eq] at h
    omega
  | (k, v, g, fs, j) :: es, n, hi, st, hk, h, m, h1, h2 => by
    simp only [run] at h
    have ht : ∀ q ∈ st.take j, q.Prime := fun q hq => hk q (List.mem_of_mem_take hq)
    split_ifs at h with hk0
    · simp only [Bool.and_eq_true] at h
      obtain ⟨hp, hr⟩ := h
      have hv := okp_sound ht hp
      refine run_sound val ok es n hi (v :: st.drop j) ?_ hr m h1 h2
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hv
      · exact hk q (List.mem_of_mem_drop hq)
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨hok, hp⟩, hr⟩ := h
      by_cases hm : m = n
      · subst hm
        refine ⟨v, hok, ?_⟩
        rcases hp with hp | hp
        · exact small_sound _ hp
        · exact okp_sound ht hp
      · exact run_sound val ok es (n + 1) hi [] (by simp) hr m (by omega) h2

/-! ## Reading the tables -/

def chkd (b : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | x, v :: vs => (x % b == v) && chkd b (x / b) vs

theorem chkd_sound (b : ℕ) : ∀ (L : List ℕ) (x m : ℕ), chkd b x L = true → m < L.length →
    x / b ^ m % b = L.getD m 0
  | [], _, _, _, hm => by simp at hm
  | v :: vs, x, m, h, hm => by
    simp only [chkd, Bool.and_eq_true, beq_iff_eq] at h
    rcases m with _ | m
    · simpa using h.1
    · rw [pow_succ', ← Nat.div_div_eq_div_mul]
      simp only [List.getD_cons_succ]
      exact chkd_sound b vs (x / b) m h.2 (by simpa using hm)

def BB : ℕ := 2 ^ (1000 + 1)

/-- `q(0), …, q(1000)`. -/
def qL : List ℕ := [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585, 668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590, 2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808, 9792, 10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130, 29927, 32992, 36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698, 111322, 121792, 133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874, 317788, 345856, 376256, 409174, 444793, 483330, 525016, 570078, 618784, 671418, 728260, 789640, 855906, 927406, 1004544, 1087744, 1177438, 1274118, 1378304, 1490528, 1611388, 1741521, 1881578, 2032290, 2194432, 2368800, 2556284, 2757826, 2974400, 3207086, 3457027, 3725410, 4013544, 4322816, 4654670, 5010688, 5392550, 5802008, 6240974, 6711480, 7215644, 7755776, 8334326, 8953856, 9617150, 10327156, 11086968, 11899934, 12769602, 13699699, 14694244, 15757502, 16893952, 18108418, 19406016, 20792120, 22272512, 23853318, 25540982, 27342421, 29264960, 31316314, 33504746, 35839008, 38328320, 40982540, 43812110, 46828032, 50042056, 53466624, 57114844, 61000704, 65139008, 69545358, 74236384, 79229676, 84543782, 90198446, 96214550, 102614114, 109420549, 116658616, 124354422, 132535702, 141231780, 150473568, 160293888, 170727424, 181810744, 193582642, 206084096, 219358315, 233451098, 248410816, 264288462, 281138048, 299016608, 317984256, 338104630, 359444904, 382075868, 406072422, 431513602, 458482688, 487067746, 517361670, 549462336, 583473184, 619503296, 657667584, 698087424, 740890786, 786212446, 834194700, 884987529, 938748852, 995645336, 1055852590, 1119555488, 1186949056, 1258238720, 1333640710, 1413383026, 1497705768, 1586861606, 1681116852, 1780751883, 1886061684, 1997357056, 2114965120, 2239229960, 2370513986, 2509198528, 2655684608, 2810394454, 2973772212, 3146284870, 3328423936, 3520706304, 3723675326, 3937902688, 4163989458, 4402567324, 4654300706, 4919887992, 5200062976, 5495597248, 5807301632, 6136027874, 6482671322, 6848172604, 7233519619, 7639750522, 8067955712, 8519280128, 8994926602, 9496158208, 10024300890, 10580747264, 11166959338, 11784471548, 12434895064, 13119920928, 13841323582, 14600965705, 15400801856, 16242882560, 17129359744, 18062490974, 19044644146, 20078303620, 21166075136, 22310691192, 23515017984, 24782061070, 26114971540, 27517053882, 28991772486, 30542758738, 32173819904, 33888946600, 35692320960, 37588326642, 39581557440, 41676826624, 43879178240, 46193897032, 48626519094, 51182844672, 53868949522, 56691197084, 59656252987, 62771098024, 66043042088, 69479740554, 73089209120, 76879839744, 80860419136, 85040145750, 89428647940, 94036004868, 98872765938, 103949971456, 109279176298, 114872472064, 120742510607, 126902530816, 133366383848, 140148559930, 147264218618, 154729217536, 162560142890, 170774343642, 179389964242, 188425979304, 197902232212, 207839472390, 218259394656, 229184682870, 240639052286, 252647294208, 265235325352, 278430235904, 292260340224, 306755232574, 321945841664, 337864488192, 354544947722, 372022512608, 390334057172, 409518108690, 429614917632, 450666531450, 472716874732, 495811828759, 519999315040, 545329385792, 571854313990, 599628687918, 628709513216, 659156314788, 691031243770, 724399192576, 759327910200, 795888123110, 834153664940, 874201606890, 916112394270, 959969992704, 1005862035461, 1053879977632, 1104119260918, 1156679479970, 1211664556454, 1269182924648, 1329347719190, 1392276971520, 1458093818816, 1526926715868, 1598909656578, 1674182409148, 1752890755072, 1835186738752, 1921228932216, 2011182704478, 2105220502772, 2203522150410, 2306275150210, 2413675001278, 2525925533946, 2643239251488, 2765837686784, 2893951778822, 3027822257408, 3167700044480, 3313846677248, 3466534741118, 3626048321048, 3792683476992, 3966748730794, 4148565573659, 4338469000206, 4536808055808, 4743946406976, 4960262940968, 5186152380864, 5422025926436, 5668311927092, 5925456572864, 6193924614094, 6474200116480, 6766787237064, 7072211032064, 7391018303854, 7723778471936, 8071084479444, 8433553742947, 8811829129614, 9206579974150, 9618503143424, 10048324132444, 10496798204736, 10964711585280, 11452882689344, 11962163400706, 12493440408000, 13047636581998, 13625712407808, 14228667481438, 14857542052794, 15513418629884, 16197423654282, 16910729229128, 17654554915430, 18430169607104, 19238893465516, 20082099930208, 20961217816576, 21877733480960, 22833193070488, 23829204869148, 24867441720078, 25949643542056, 27077619952640, 28253252977152, 29478499862528, 30755396009352, 32086058000384, 33472686745954, 34917570760097, 36423089545254, 37991717107136, 39626025614146, 41328689179000, 43102487785006, 44950311372460, 46875164062334, 48880168540672, 50968570620480, 53143743957460, 55409194944512, 57768567802880, 60225649845546, 62784376939520, 65448839185792, 68223286792200, 71112136167457, 74119976256080, 77251575089318, 80511886581728, 83906057594564, 87439435240798, 91117574462854, 94946245905984, 98931444061528, 103079395713070, 107396568710144, 111889681043072, 116565710254336, 121431903212544, 126495786222432, 131765175508648, 137248188100782, 142953253093376, 148889123320640, 155064887475476, 161489982646592, 168174207315550, 175127734845952, 182361127438194, 189885350594524, 197711788129024, 205852257695744, 214319026883034, 223124829910884, 232282884904960, 241806911798586, 251711150901902, 262010382112696, 272719944823232, 283855758565430, 295434344369603, 307472846894368, 319989057373738, 333001437357056, 346529143303468, 360592052080640, 375210787343946, 390406746862530, 406202130845496, 422619971245764, 439684162112802, 457419491051264, 475851671764998, 495007377762304, 514914277284172, 535601069436938, 557097521610170, 579434508247040, 602644050950309, 626759360010788, 651814877431176, 677846321430326, 704890732521792, 732986521245024, 762173517537344, 792493021847638, 823987858076150, 856702428332358, 890682769618944, 925976612533600, 962633441984512, 1000704560035328, 1040243150979584, 1081304348644370, 1123945306048160, 1168225267521350, 1214205643293832, 1261950086684682, 1311524574011392, 1362997487228740, 1416439699443142, 1471924663429482, 1529528503167446, 1589330108554312, 1651411233432320, 1715856596955136, 1782753988462274, 1852194376012286, 1924272018606886, 1999084582288680, 2076733260276736, 2157322897180672, 2240962117491470, 2327763458527114, 2417843507884236, 2511323045610351, 2608327191289920, 2708985556107624, 2813432400120490, 2921806794949600, 3034252791967794, 3150919596233664, 3271961746402048, 3397539300701248, 3527818029248524, 3662969612954798, 3803171849124234, 3948608864043776, 4099471332835560, 4255956706695932, 4418269447841280, 4586621272457656, 4761231401798354, 4942326821776384, 5130142551375961, 5324921920049402, 5526916854475456, 5736388175033294, 5953605902182496, 6178849573157632, 6412408569364172, 6654582454692416, 6905681325194186, 7166026170543674, 7435949247529300, 7715794466060288, 8005917788147074, 8306687640136410, 8618485338726400, 8941705531262976, 9276756650635608, 9624061385342750, 9984057165275480, 10357196663576906, 10743948315198452, 11144796852752066, 11560243860059904, 11990808344078336, 12437027325849664, 12899456450932840, 13378670620050080, 13875264640662318, 14389853899979968, 14923075060210662, 15475586776823052, 16048070440393280, 16641230942906536, 17255797469365504, 17892524315337728, 18552191731392520, 19235606795358220, 19943604313103648, 20677047748880384, 21436830186242063, 22223875320324628, 23039138482617536, 23883607699335168, 24758304784261244, 25664286467296970, 26602645559925188, 27574512158560256, 28581054887124232, 29623482180174912, 30703043607660730, 31821031242764410, 32978781074283858, 34177674464740864, 35419139655812608, 36704653322667584, 38035742178524764, 39413984631175424, 40841012493194682, 42318512747302912, 43848229368772905, 45431965206770144, 47071583926240448, 48769012012411666, 50526240839972434, 52345328808710100, 54228403547862276, 56177664191435968, 58195383726460416, 60283911416633536, 62445675303823360, 64683184789593504, 66999033299436018, 69395901032399360, 71876557798503424, 74443865946867656, 77100783387488398, 79850366709300780, 82695774397715674, 85640270154839880, 88687226325279894, 91840127431009792, 95102573818807520, 98478285423449690, 101971105650462730, 105585005382256254, 109324087111147520, 113192589203419858, 117194890298591726, 121335513847754770, 125619132795498490, 130050574409982720, 134634825265397248, 139377036381734912, 144282528526859520, 149356797685522944, 154605520700705120, 160034561092715412, 165649975061163336, 171458017675660736, 177465149261191114, 183678041983751325, 190103586642659098, 196748899676004248, 203621330385392608, 210728468386953976, 218078151295684608, 225678472649866304, 233537790083162880, 241664733752111550, 250068215026397200, 258757435450198016, 267741895983024278, 277031406528143070, 286636095757627718, 296566421243219584, 306833179901865984, 317447518765789464, 328420946087110306, 339765342786728358, 351492974258206912, 363616502537591540, 376148998849787577, 389103956543205484, 402495304424600520, 416337420505729280, 430645146174587072, 445433800804233382, 460719196811917166, 476517655182415360, 492846021469767168, 509721682291305440, 527162582329148598, 545187241854615562, 563814774790762406, 583064907329563392, 602957997120594432, 623515053047830240, 644757755612557334, 666708477940781056, 689390307433275250, 712827068077888960, 737043343444141824, 762064500379931334, 787916713431721746, 814626990010044184, 842223196321956864, 870734084093744242, 900189318107640608, 930619504576216576, 962056220379782044, 994532043192721630, 1028080582524565920, 1062736511703408640, 1098535600829904960, 1135514750730008498, 1173712027936514172, 1213166700730163200, 1253919276271030014, 1296011538852931584, 1339486589314355090, 1384388885639414580, 1430764284784482304, 1478660085766970048, 1528125074052808586, 1579209567281427499, 1631965462367952768, 1686446284022472878, 1742707234728607232, 1800805246224619946, 1860799032530519872, 1922749144567113036, 1986718026414081536, 2052770073254433792, 2120971691055349926, 2191391358036657966, 2264099687978533120, 2339169495422851818, 2416675862823958500, 2496696209705056142, 2579310363879439352, 2664600634797244428, 2752651889078946330, 2843551628300021780, 2937390069092795784, 3034260225632153600, 3134257994575189124, 3237482242526609435, 3344034896102501494, 3454021034668672126, 3567548985831680614, 3684730423761609196, 3805680470429448896, 3930517799844061184, 4059364745374757400, 4192347410249609126, 4329595781321881860, 4471243846198231222, 4617429713826630848, 4768295738644494630, 4923988648388880384, 5084659675675275560, 5250464693454186558, 5421564354456374560, 5598124234742500050, 5780314981475902398, 5968312465039083520, 6162297935619707410, 6362458184395157504, 6568985709446779998, 6782078886540527872, 7001942144914244608, 7228786148214174518, 7462827980729244054, 7704291339075503680, 7953406729485749760, 8210411670865707652, 8475550903782345984, 8749076605552831010, 9031248611609428978, 9322334643320220726, 9622610542448775692, 9932360512443196568, 10251877366749901978, 10581462784351175488, 10921427572733267968, 11272091938497237400, 11633785765828776960, 12006848903051575296, 12391631457494629928, 12788494098908438540, 13197808371673868288, 13619957016053893959, 14055334298743378466, 14504346352981572616, 14967411528498953760, 15444960751575533888, 15937437895497941056, 16445300161710121118, 16969018471958594188, 17509077871744090112, 18065977945399587372, 18640233243121488514, 19232373720292328568, 19842945189442326528, 20472509785204469270, 21121646442630320388, 21790951389243426816, 22481038651215306112, 23192540574062407000, 23926108358272941056, 24682412610281394566, 25462143909222909774, 26266013389911124610, 27094753342492844032, 27949117829248335651, 28829883319018418200, 29737849339750236888, 30673839149670160384, 31638700427605669254, 32633305982989846610, 33658554486099838720, 34715371219095227290, 35804708848435100160, 36927548219271677272, 38084899172434148232, 39277801384630429508, 40507325232515026318, 41774572681288312388, 43080678198507903008, 44426809693814783642, 45814169485295430240, 47243995293217932480, 48717561261903748022, 50236179010516854718, 51801198713570368742, 53414010211976077760, 55076044155484162048, 56788773177380333568, 58553713102334907284, 60372424188321958720, 62246512403548480780, 64177630739362781184, 66167480560136966222, 68217812991142070080, 70330430345465913382, 72507187591051510980, 74749993858959671642, 77060813993993324886, 79441670148851154112, 81894643423006213370, 84421875547541659360, 87025570617208259448, 89707996870998899650, 92471488522574534656, 95318447641911228416, 98251346089571174528, 101272727505042773236, 104385209350632943302, 107591485012430987264, 110894325959908708352, 114296583965762716160, 117801193387644125199, 121411173513469673536, 125129630972052918072, 128959762210836804066, 132904856042561450240, 136968296262749272064, 141153564339935858166, 145464242180631569964, 149904014971051051906, 154476674097698088756, 159186120148954115072, 164036365999875151520, 169031539982456470528, 174175889143689803072, 179473782593798967772, 184929714947098946238, 190548309857993940320, 196334323654695984198, 202292649073309805056, 208428319095005537792, 214746510889072288890, 221252549864715044864, 227951913834539154112, 234850237292743767414, 241953315811120943689, 249267110556045123600, 256797752929721054144, 264551549339039858718, 272534986095487680226, 280754734449641432204, 289217655763874584718, 297930806826997905474, 306901445314657443886, 316137035399407747392, 325645253514488126844, 335433994275434973760, 345511376563766727650, 355885749777096359936, 366565700250139849984, 377560057851201255424, 388877902758842327112, 400528572423567315090, 412521668719474946048, 424867065290966672074, 437574915099732795392, 450655658177369330930, 464120029589126114344, 477979067614429745662, 492244122149966911170, 506926863341272619400, 522039290448922361710, 537593740955580698210, 553602899920329986496, 570079809586869714240, 587037879252342841892, 604490895403729929376, 622453032128931789312, 640938861809840788774, 659963366104899437838, 679541947228839136972, 699690439537485806528, 720425121425732873728, 741762727546991701362, 763720461362638982518, 786316008030210794556, 809567547639319166144, 833493768804493257344, 858113882624395098112, 883447637017103810560, 909515331441406613044, 936337832014301763250, 963936587035181776118, 992333642927429160960, 1021551660608444235569, 1051613932299408446200, 1082544398786371565568, 1114367667144560473278, 1147109028938113381600, 1180794478907750962944, 1215450734159228878080, 1251105253865746348958, 1287786259497817415734, 1325522755594470078524, 1364344551089994484950, 1404282281210819616484, 1445367429957483933184, 1487632353187049193472, 1531110302311693280552, 1575835448629633392352, 1621842908304944646196, 1669168768013256249344, 1717850111270754672832, 1767925045464369189888, 1819432729601465049152, 1872413402797851023360, 1926908413523388672000, 1982960249624975888832, 2040612569147195553350, 2099910231971438004433, 2160899332294829327200, 2223627231970855235620, 2288142594734128375808, 2354495421332311095576, 2422737085588806034050, 2492920371420428137984, 2565099510834879982920, 2639330222933498316202, 2715669753945387483554, 2794176918319711061374, 2874912140903608250624, 2957937500233899330304, 3043316772971451122764, 3131115479507821559040, 3221400930774553942016, 3314242276286253036964, 3409710553449380120290, 3507878738169513461128, 3608821796790641279424, 3712616739400920349720, 3819342674540204977856, 3929080865345535132928, 4041914787171704356882, 4157930186724966539284, 4277215142748892965176, 4399860128302393541590, 4525958074670926499072, 4655604436952946600398, 4788897261364720340170, 4925937254307724324352, 5066827853243947716352, 5211675299425579704384, 5360588712526733770910, 5513680167226050146304, 5671064771790265593856, 5832860748710099869700, 5999189517441089061374, 6170175779303338018816, 6345947604595520352920, 6526636521979833420402, 6712377610196059013120, 6903309592164339957404, 7099574931537767204250, 7301319931767424124434, 7508694837744105125888, 7721853940082523419680, 7940955682115491800174, 8166162769667249899264, 8397642283676830881826, 8635565795744155161506]

/-- `p(0), …, p(1000)`. -/
def pL : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078600, 4835271870, 5371315400, 5964539504, 6620830889, 7346629512, 8149040695, 9035836076, 10015581680, 11097645016, 12292341831, 13610949895, 15065878135, 16670689208, 18440293320, 20390982757, 22540654445, 24908858009, 27517052599, 30388671978, 33549419497, 37027355200, 40853235313, 45060624582, 49686288421, 54770336324, 60356673280, 66493182097, 73232243759, 80630964769, 88751778802, 97662728555, 107438159466, 118159068427, 129913904637, 142798995930, 156919475295, 172389800255, 189334822579, 207890420102, 228204732751, 250438925115, 274768617130, 301384802048, 330495499613, 362326859895, 397125074750, 435157697830, 476715857290, 522115831195, 571701605655, 625846753120, 684957390936, 749474411781, 819876908323, 896684817527, 980462880430, 1071823774337, 1171432692373, 1280011042268, 1398341745571, 1527273599625, 1667727404093, 1820701100652, 1987276856363, 2168627105469, 2366022741845, 2580840212973, 2814570987591, 3068829878530, 3345365983698, 3646072432125, 3972999029388, 4328363658647, 4714566886083, 5134205287973, 5590088317495, 6085253859260, 6622987708040, 7206841706490, 7840656226137, 8528581302375, 9275102575355, 10085065885767, 10963707205259, 11916681236278, 12950095925895, 14070545699287, 15285151248481, 16601598107914, 18028182516671, 19573856161145, 21248279009367, 23061871173849, 25025873760111, 27152408925615, 29454549941750, 31946390696157, 34643126322519, 37561133582570, 40718063627362, 44132934884255, 47826239745920, 51820051838712, 56138148670947, 60806135438329, 65851585970275, 71304185514919, 77195892663512, 83561103925871, 90436839668817, 97862933703585, 105882246722733, 114540884553038, 123888443077259, 133978259344888, 144867692496445, 156618412527946, 169296722391554, 182973889854026, 197726516681672, 213636919820625, 230793554364681, 249291451168559, 269232701252579, 290726957916112, 313891991306665, 338854264248680, 365749566870782, 394723676655357, 425933084409356, 459545750448675, 495741934760846, 534715062908609, 576672674947168, 621837416509615, 670448123060170, 722760953690372, 779050629562167, 839611730366814, 904760108316360, 974834369944625, 1050197489931117, 1131238503938606, 1218374349844333, 1312051800816215, 1412749565173450, 1520980492851175, 1637293969337171, 1762278433057269, 1896564103591584, 2040825852575075, 2195786311682516, 2362219145337711, 2540952590045698, 2732873183547535, 2938929793929555, 3160137867148997, 3397584011986773, 3652430836071053, 3925922161489422, 4219388528587095, 4534253126900886, 4872038056472084, 5234371069753672, 5622992691950605, 6039763882095515, 6486674127079088, 6965850144195831, 7479565078510584, 8030248384943040, 8620496275465025, 9253082936723602, 9930972392403501, 10657331232548839, 11435542077822104, 12269218019229465, 13162217895057704, 14118662665280005, 15142952738857194, 16239786535829663, 17414180133147295, 18671488299600364, 20017426762576945, 21458096037352891, 23000006655487337, 24650106150830490, 26415807633566326, 28305020340996003, 30326181989842964, 32488293351466654, 34800954869440830, 37274405776748077, 39919565526999991, 42748078035954696, 45772358543578028, 49005643635237875, 52462044228828641, 56156602112874289, 60105349839666544, 64325374609114550, 68834885946073850, 73653287861850339, 78801255302666615, 84300815636225119, 90175434980549623, 96450110192202760, 103151466321735325, 110307860425292772, 117949491546113972, 126108517833796355, 134819180623301520, 144117936527873832, 154043597379576030, 164637479165761044, 175943559810422753, 188008647052292980, 200882556287683159, 214618299743286299, 229272286871217150, 244904537455382406, 261578907351144125, 279363328483702152, 298330063062758076, 318555973788329084, 340122810048577428, 363117512048110005, 387632532919029223, 413766180933342362, 441622981929358437, 471314064268398780, 502957566506000020, 536679070310691121, 572612058898037559, 610898403751884101, 651688879997206959, 695143713458946040, 741433159884081684, 790738119649411319, 843250788562528427, 899175348396088349, 958728697912338045, 1022141228367345362, 1089657644424399782, 1161537834849962850, 1238057794119125085, 1319510599727473500, 1406207446561484054, 1498478743590581081, 1596675274490756791, 1701169427975813525, 1812356499739472950, 1930656072350465812, 2056513475336633805, 2190401332423765131, 2332821198543892336, 2484305294265418180, 2645418340688763701, 2816759503217942792, 2998964447736452194, 3192707518433532826, 3398704041358160275, 3617712763867604423, 3850538434667429186, 4098034535626594791, 4361106170762284114, 4640713124699623515, 4937873096788191655, 5253665124416975163, 5589233202595404488, 5945790114707874597, 6324621482504294325, 6727090051741041926, 7154640222653942321, 7608802843339879269, 8091200276484465581, 8603551759348655060, 9147679068859117602, 9725512513742021729, 10339097267123947241, 10990600063775926994, 11682316277192317780, 12416677403151190382, 13196258966925435702, 14023788883518847344, 14902156290309948968, 15834420884488187770, 16823822787139235544, 17873792969689876004, 18987964267331664557, 20170183018805933659, 21424521360255636320, 22755290216580025259, 24167053021441363961, 25664640213837714846, 27253164546230421739, 28938037257084798150, 30724985147095051099, 32620068617410232189, 34629700713903575934, 36760667241831527309, 39020148000237259665, 41415739207102358378, 43955477170518116534, 46647863284229267991, 49501890409405150715, 52527070729108240605, 55733465144636286656, 59131714309169618645, 62733071376043079215, 66549436566966297367, 70593393646562135510, 74878248419470886233, 79418069346443402240, 84227730407729499781, 89322956321353645667, 94720370257893471820, 100437544171752847604, 106493051905239118581, 112906525199196103354, 119698712782720205954, 126891542690981418000, 134508188001572923840, 142573136155347404229, 151112262071917313678, 160152905244553715585, 169723951046458040965, 179855916453958267598, 190581040442651931034, 201933379285114688629, 213948907032733069132, 226665621435831345565, 240123655613925192081, 254365395758574199975, 269435605212954994471, 285381555241961986287, 302253162872576636605, 320103136152993290544, 338987127249525432549, 358963893768162876613, 380095468763120598477, 402447339861711475160, 426088638015652413417, 451092336355096099864, 477535459708164115593, 505499305314204629558, 535069675351607262125, 566337121865805599675, 599397204782301852926, 634350763653787028583, 671304203896731807232, 710369798236628238005, 751666004194993125591, 795317798414758232180, 841457028742823649455, 890222784951928088294, 941761789114997698055, 996228806608573411012, 1053787078862455346513, 1114608778936426484248, 1178875491155735802646, 1246778716001272919665, 1318520401612270233223, 1394313503224447816939, 1474382572040363953132, 1558964374994977806173, 1648308547066172438760, 1742678277747760981187, 1842351033503159891466, 1947619317987658064007, 2058791472042884901563, 2176192515439287461625, 2300165032574323995027, 2431070104309287327876, 2569288288377098289281, 2715220650772245313220, 2869289850802400662045, 3031941282464413132742, 3203644275096202070012, 3384893356244349844341, 3576209579998154653671, 3778141924035171537110, 3991268758958164118300, 4216199393504640098482, 4453575699570940947378, 4704073821002175842062, 4968405970488126319775, 5247322318923878793976, 5541612982013113936133, 5852110108921301661040, 6179690078238084808000, 6525275806549652788115, 6889839175409542385648, 7274403582551733377346, 7680046623716094332553, 8107902911527474124146, 8559167038437716736150, 9035096690829005915201, 9537015921990240021538, 10066318591787500106586, 10624471981512075020731, 11213020592521695111580, 11833590138006300416410, 12487891737367521803652, 13177726323474524612308, 13904989273245567335012, 14671675272840783232475, 15479883428970761068959, 16331822638729701493803, 17229817230617210720599, 18176312890390861435034, 19173882885687454484110, 20225234604409151266221, 21333216422211708570598, 22500824915577356165493, 23731212437346370138355, 25027695072821279146420, 26393760995005382968154, 27833079238879849385687, 29349508915133986374841, 30947108885217475101876, 32630147920163234060900, 34403115367205050943160, 36270732348871285128752, 38237963520943177237554, 40310029416409244587122, 42492419404397720872600, 44790905293907018009131, 47211555614160398040338, 49760750604354432757376, 52445197947746313627407, 55271949286085137715955, 58248417552751868050007, 61382395164161775318496, 64682073111542943380454, 68156060996536236172174, 71813408056839596203570, 75663625229609055443637, 79716708303343130521599, 83983162210640880002321, 88474026517495817981253, 93200902166643654187580, 98175979536033971312388, 103412067875563710992446, 108922626189067392956037, 114721795630860408658491, 120824433490320564237125, 127246148840551966562301, 134003339931725153597473, 141113233412529912746558, 148593925468119890197615, 156464424966082817448060, 164744698707340387584240, 173455718882380096095248, 182619512839056823919887, 192259215272078129526277, 202399122950629095580175, 213064752104884207160129, 224282898599046831034631, 236081701023305130945921, 248490706844586261413858, 261540941761240642265710, 275264982414934173206642, 289697032618827122974972, 304873003269975366031783, 320830596120295386610807, 337609391590065169560935, 355250940815002702558187, 373798862128436852709430, 393298942187883251157044, 413799241966727832978027, 435350207840317348270000, 458004788008144308553622, 481818554503286362923739, 506849831053734861481872, 533159827070679866278987, 560812778053476538349420, 589876092712502332463864, 620420507127059714307352, 652520246268116112057164, 686253193233019826880477, 721701066553229757379480, 758949605954969709105721, 798088766967999186006767, 839212924798226411060795, 882421087896683264554175, 927817121679723721849795, 975509982873756796925504, 1025613964982134990453294, 1078248955392080004474789, 1133540704665979618906662, 1191621108583631746910145, 1252628503530795506440909, 1316707975853817969920561, 1384011685831426958558879, 1454699206941558115141676, 1528937881135168275063375, 1606903190858354689128371, 1688779148601189609516729, 1774758704783877366657989, 1865044174831202682776536, 1959847686321528964669495, 2059391647140527228529479, 2163909235608484556362424, 2273644913597837330081136, 2388854963699932382735982, 2509808051552031608082535, 2636785814481962651219075, 2770083477684418110395121, 2910010499193691843303014, 3056891244979232231862474, 3211065695545980277248740, 3372890185488482409685019, 3542738177508596708707874, 3721001072479541451508397, 3908089057205582486668934, 4104431991606013700457110, 4310480337124871462076948, 4526706128254173781044298, 4753603989138067267826945, 4991692197319220372390544, 5241513796775816319683700, 5503637762499727151307095, 5778660218961559003723580, 6067205714919484306343541, 6369928557132709817142929, 6687514205661440172553650, 7020680733548749464953877, 7370180353811425547662139, 7736801016790889035132284, 8121368081058512888507057, 8524746061205131302394950, 8947840456000332817673697, 9391599660555044587641517, 9857016966290401433259592, 10345132652677367520056676, 10857036174895938656583295, 11393868451739000294452939, 11956824258286445517629485, 12547154728067493595502055, 13166169969647255482980383, 13815241802783448943206160, 14495806619536377005379418, 15209368375944215483241988, 15957501720133631304230773, 16741855262985451980947171, 17564154997755650263621500, 18426207875324210441995136, 19329905542049511423199336, 20277228247502764885900784, 21270248929688765106878025, 22311137485682880566295780, 23402165235974892374954302, 24545709591163085124246501, 25744258930034131533263392, 27000417698448800353553865, 28316911738879831363625420, 29696593860867277871605321, 31142449663120060247020395, 32657603618448918933404658, 34245325433219728719773420, 35909036693513349075724695, 37652317810725762600765183, 39478915279883795756623331, 41392749264546866860893416, 43397921522754943172592795, 45498723689129703063649450, 47699645928878027716139269, 50005385980149860746062163, 52420858601901549459658530, 54951205445179608281719072, 57601805366500810491219000, 60378285202834474611028659, 63286531028521032840985510, 66332699915362724119980694, 69523232218023552371152320, 72864864407855341219969825, 76364642479247406973532354, 80029935953661656574123574, 83868452507581852374822598, 87888253251761884175130183, 92097768690318501305952845, 96505815389469697877049934, 101121613386982294887579670, 105954804374756131323439197, 111015470688345108146850290, 116314155138696524440183805, 121861881722882938654960142, 127670177252209281782740521, 133751093937700984130081285, 140117232974725477106760252, 146781769170263852819573505, 153758476658245881594406593, 161061755750279477635534762, 168706660971164630122439117, 176708930330666271859881567, 185085015885255746880625875, 193852115645795752984189381, 203028206889569986197651315, 212632080937520072186590492, 222683379460186024851577401, 233202632378520643600875145, 244211297428606706709925517, 255731801462210865865001525, 267787583558210323920375877, 280403140023083872114273884, 293604071362025285843562670, 307417131305664218954016427, 321870277981032622582593573, 336992727319136467572139095, 352815008795455957133215652, 369369023603738655757458075, 386688105367749941220651375, 404807083500032850651734059, 423762349321394151918928481, 443591925059596733749014862, 464335535850798483634138280, 486034684872448271784326296, 508732731741838107613602755, 532474974320122372524707631, 557308734067567635805394638, 583283445101886813536239875, 610450747117966916191771809, 638864582333908382360557376, 668581296635294279311393900, 699659745096778286894322787, 732161402067670820574405230, 766150476015982127183457373, 801694029333610862568750951, 838862103313805798709299373, 877727848520950325159242658, 918367660781873199488134935, 960861323037560814483873080, 1005292153304074193879898920, 1051747159001957690209588887, 1100317197924192833923669753, 1151097146124113726578727360, 1204186073016375022219516992, 1259687423996378387111229150, 1317709210896221493178043552, 1378364210608578997366598385, 1441770172223648126550509165, 1508050033038752490738311726, 1577332143815074048889599022, 1649750503671651735806603894, 1725445005022910006140645612, 1804561688982956164492944650, 1887253011677361609828822380, 1973678121921532286407950000, 2064003150743712843868729636, 2158401513250589964731360493, 2257054223353982965849642005, 2360150221898687182164777966, 2467886718753771981901721670, 2580469549453004933593920862, 2698113546994164480174756373, 2821042929432312216467202070, 2949491703928193388274450292, 3083704087940340693022764503, 3223934948277725160271634798, 3370450258759473520427114109, 3523527577258789108163787100, 3683456542940343404363084600, 3850539394533563994343413787, 4025091510519029370421431033, 4207441972141088280734057870, 4397934150197476827913759850, 4596926316595586652827474186, 4804792281705797515062559743, 5021922058584382849328869242, 5248722555182613689484387822, 5485618295704258477069984050, 5733052172321422504456911979, 5991486228508002426815719537, 6261402475301701333080509487, 6543303741858946450905285538, 6837714561722963378455094385, 7145182096283051986707103605, 7466277096963606051213804496, 7801594907743960700949000443, 8151756509675604512522473567, 8517409609130970421571757565, 8899229771588828461969917962, 9297921602834531195851268718, 9714219979529959777862768265, 10148891331187245215547993864, 10602734975663191221223594155, 11076584510377034355391142064, 11571309261543787320061392679, 12087815793808125625662163707, 12627049482760689878061744701, 13189996152918959195978870030, 13777683783859651786576215682, 14391184287298069419105856949, 15031615358023124634594092724, 15700142401714084441377203063, 16397980542787591098996821750, 17126396715550358417594267021, 17886711842065410771034749979, 18680303100276877491522988120, 19508606286081561360311437674, 20373118273183778133458320225, 21275399574724765449983360003, 22217077010838260632179411313, 23199846486451169343993151122, 24225475883821531494697782922, 25295808074486832813101046425, 26412764055483014097178757689, 27578346214889968804237171486, 28794641731961759722351371983, 30063826117310982372086476080, 31388166898835484452139885750, 32770027459303858556350798600, 34211871031752548278772284453, 35716264859093977687647313415, 37285884524590579748861394570, 38923518460115987806848673270, 40632072639400673752129300324, 42414575463747094337180792099, 44274182847997609942310578598, 46214183514849300594196193732, 48238004505931946889525421000, 50349216918401212177548479675, 52551541876147039010384562987, 54848856745079917639394818823, 57245201602333536237114022805, 59744785969613964515539259105, 62351995821331449988466091712, 65071400878573831543609957267, 67907762200418949875852866531, 70866040084540107092698343096, 73951402289532005957331751320, 77169232591877674590168543277, 80525139690988018278755885205, 84024966476277979232856334449, 87674799670795146675673859587, 91480979866491345649258758095, 95450111966823518214883921610, 99589076052990565170686659417, 103905038690755971019484297576, 108405464695475636367939373595, 113098129373644577851404473535, 117991131259998859170817958839, 123092905369958432777075796052, 128412236987976529870072690275, 133958276013169939669531019316, 139740551884446204479331411000, 145768989108216487062234772851, 152053923412691097170490155923, 158606118553696417431847045996, 165436783797931931934295220337, 172557592110602218633091543840, 179980699075416049556058362840, 187718762576041099642814429720, 195784963269243383580949581161, 204193025881123335512830178821, 212957241359090878236182734445, 222092489913497780851227603386, 231614264984172822820073009257, 241538698168481624527315178361, 251882585148964518765460484674, 262663412660090356154504995095, 273899386535208029575034561337, 285609460876378579895067651923, 297813368391435715163322531331, 310531651944349233813920512829, 323785697366761254448562966675, 337597767580427105501057917306, 351991038082228660789452118410, 366989633845435601723754690835, 382618667692977386826261193199, 398904280200653395819254517900, 415873681190459054784114365430, 433555192876539531087229255477, 451978294728708525214023001725, 471173670120985588372050797999, 491173254835220446432862090800, 512010287492584845146484412308, 533719361988531136324395159455, 556336482009740068071399064008, 579899117714618242279047917300, 604446264662056374189988834755, 630018505076433611630379753807, 656658071540248718776792346785, 684408913209287275550344075013, 713316764648893234122621625751, 743429217393715213042975617565, 774795794337240928934816284899, 807468027061529837515792402675, 841499536221802614337232047468, 876946115104959930393838357571, 913865816485680423486405066750, 952319042908502961911588247808, 992368640529229737341624411924, 1034079996654109332431762911842, 1077521141120571341397403386532, 1122762851668802145076610697775, 1169878763459173895733432737528, 1218945482896482311379736998403, 1270042705928112564209840426896, 1323253340989653981276400185806, 1378663636778122744608506419570, 1436363315039845896899358328033, 1496445708567209282036578487803, 1559007904605896258842021462474, 1624150893881942976244820893255, 1691979725465930503404211099660, 1762603667699924360130192603237, 1836136375421380008668856717532, 1912696063727159213943851080855, 1992405688530070149968413761596, 2075393134169954709485716047155, 2161791408351324312330912522447, 2251738844689892053427982289844, 2345379313161090374436414551558, 2442862438754801545567295092897, 2544343828652090726779455860435, 2649985308251720770267133439311, 2759955166386673475403099789409, 2874428410083806869907819978392, 2993587029233173241168779714732, 3117620271547411926979127053250, 3246724928206047105940972859506, 3381105630594468612010288127863, 3520975158562887897616477410546, 3666554760646647127956344306190, 3818074486705953843294627812035, 3975773533460423034845675035419, 4139900603411771887815710365915, 4310714277666637214536144927329, 4488483403190813123215639907302, 4673487495046245204241629451110, 4866017154182911354694265206413, 5066374501379277964399166419563, 5274873627947390097986152243705, 5491841063841846500452896053582, 5717616263835974099255567733750, 5952552112453464578853008309794, 6197015448369619941842104648894, 6451387609023188709970129910797, 6716064996207615136996693074302, 6991459663439386169435859778910, 7277999925931103886207676505429, 7576130994027952290703815097177, 7886315630998429231248733036419, 8209034836103596418058528755338, 8544788553903729460741526714750, 8894096410797147287955714755082, 9257498479823236816318777820416, 9635556074800288403768986034253, 10028852574908795418824727341746, 10437994280872373856676062879735, 10863611303931504965592652844878, 11306358488849924787366667765407, 11766916372239763961801564990016, 12245992177539511607834487453052, 12744320848028628464246059627690, 13262666119314202551196742822008, 13801821632778520931079437719552, 14362612091531863067120268402228, 14945894460472306341153073892017, 15552559212113915719970799358900, 16183531619906475296861224625027, 16839773100833956878604913215477, 17522282609145324707635966077022, 18232098083140097717852712346115, 18970297947002453464660671155990, 19738002669751617842096992232436, 20536376383452971700767593594021, 21366628562913781584556907794729, 22230015769169865076825741905555, 23127843459154899464880444632250, 24061467864032622473692149727991]

set_option maxRecDepth 100000 in
theorem tabs_ok : (eprod BB (BB ^ (1000 + 1)) 1000 * gprod BB (BB ^ (1000 + 1)) 1000 1000 % BB ^ (1000 + 1) = 1 ∧ gprod BB (BB ^ (1000 + 1)) 1000 1000 < BB ^ (1000 + 1)) ∧
    chkd BB (gprod BB (BB ^ (1000 + 1)) 1000 1000) pL = true ∧ chkd BB (qprod BB (BB ^ (1000 + 1)) 1000) qL = true ∧
    pL.length = 1000 + 1 ∧ qL.length = 1000 + 1 := by
  decide +kernel

theorem ptab (m : ℕ) (hm : m ≤ 1000) : Fintype.card (Nat.Partition m) = pL.getD m 0 := by
  rw [pval 1000 BB m (gprod BB (BB ^ (1000 + 1)) 1000 1000) rfl hm tabs_ok.1.1 tabs_ok.1.2]
  exact chkd_sound BB pL _ m tabs_ok.2.1 (by rw [tabs_ok.2.2.2.1]; omega)

theorem qtab (m : ℕ) (hm : m ≤ 1000) : (Nat.Partition.distincts m).card = qL.getD m 0 := by
  rw [qval 1000 BB m rfl hm]
  exact chkd_sound BB qL _ m tabs_ok.2.2.1 (by rw [tabs_ok.2.2.2.2]; omega)

def valF (n k : ℕ) : ℕ := pL.getD k 0 + qL.getD n 0

def okF (n k : ℕ) : Bool := decide (0 < k ∧ k < n)

def E2 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(1, 1, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 10, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 12, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 15, 0, [], 0),
   (1, 13, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 12, 0, [], 0),
   (1, 49, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 14, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 16, 0, [], 0),
   (1, 13, 0, [], 0),
   (1, 16, 0, [], 0),
   (1, 11, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 12, 0, [], 0),
   (1, 25, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 53, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 18, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 16, 0, [], 0),
   (1, 45, 0, [], 0),
   (1, 16, 0, [], 0),
   (1, 13, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 36, 0, [], 0),
   (1, 24, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 19, 0, [], 0),
   (1, 5, 0, [], 0)]

def E102 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(1, 1, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 13, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 35, 0, [], 0),
   (1, 12, 0, [], 0),
   (1, 14, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 14, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 15, 0, [], 0),
   (1, 24, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 14, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 53, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 12, 0, [], 0),
   (1, 14, 0, [], 0),
   (1, 12, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 12, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 32, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 14, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 41, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 24, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 19, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 12, 0, [], 0),
   (1, 12, 0, [], 0),
   (1, 23, 0, [], 0),
   (1, 20, 0, [], 0),
   (1, 21, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 14, 0, [], 0),
   (1, 13, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 33, 0, [], 0),
   (1, 13, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 23, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 18, 0, [], 0),
   (1, 48, 0, [], 0),
   (1, 29, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 37, 0, [], 0),
   (1, 53, 0, [], 0),
   (1, 12, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 20, 0, [], 0),
   (1, 9, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 51, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 36, 0, [], 0),
   (1, 12, 0, [], 0),
   (1, 55, 0, [], 0),
   (1, 16, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 23, 0, [], 0),
   (1, 13, 2, [(173, 1), (367, 1)], 0),
   (1, 48, 2, [(0x2c891, 1)], 0),
   (1, 5, 2, [(0x675b, 1)], 0),
   (1, 43, 2, [(0x3047f, 1)], 0),
   (1, 38, 2, [(229, 1), (409, 1)], 0),
   (1, 4, 2, [(0x3cbab5, 1)], 0),
   (1, 1, 2, [(0x312d0d, 1)], 0),
   (1, 17, 2, [(3557, 1), (0x4efb, 1)], 0),
   (1, 14, 2, [(0x1f3b4e5, 1)], 0),
   (1, 7, 2, [(0x5b1f, 1)], 0),
   (1, 13, 2, [(0x2252b7, 1)], 0)]

def E202 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(1, 13, 2, [(0x8300869, 1)], 0),
   (1, 7, 2, [(0x134551, 1)], 0),
   (1, 3, 2, [(0xbdeb, 1)], 0),
   (1, 44, 2, [(0x688b9f1, 1)], 0),
   (1, 18, 7, [(2, 7), (0x17e9, 1)], 0),
   (1, 16, 2, [(73, 1), (2473, 1)], 0),
   (1, 7, 2, [(107, 1), (1237, 1)], 0),
   (1, 5, 2, [(0x8497783, 1)], 0),
   (1, 64, 2, [(733, 1), (0x2581, 1)], 0),
   (1, 49, 2, [(137, 1), (313, 1)], 0),
   (1, 6, 2, [(0x206fb, 1)], 0),
   (1, 35, 2, [(67, 1), (0x26dd, 1)], 0),
   (1, 6, 2, [(23, 2), (0x2f83, 1)], 0),
   (1, 44, 2, [(743, 1), (787, 1)], 0),
   (1, 35, 2, [(0xb5206d, 1)], 0),
   (1, 3, 2, [(79, 1), (0x26b3, 1)], 0),
   (1, 5, 2, [(0xa87d06f, 1)], 0),
   (0, 0x16514b4b, 2, [(0x8237b, 1)], 0),
   (1, 4, 2, [], 1),
   (1, 13, 2, [(0x1885f, 1)], 0),
   (1, 13, 2, [(0x6278b, 1)], 0),
   (1, 11, 2, [(317, 1), (0x5c33, 1)], 0),
   (1, 4, 2, [(0x201e939, 1)], 0),
   (1, 1, 2, [(0x1dc35, 1)], 0),
   (1, 36, 2, [(0x16eb, 1), (0xb005, 1)], 0),
   (1, 3, 2, [(0x1b9b9, 1)], 0),
   (1, 7, 3, [(5, 3), (617, 1)], 0),
   (1, 7, 2, [(0x2bfd, 1), (0x305b, 1)], 0),
   (1, 7, 2, [(0x87cb, 1), (0x9535, 1)], 0),
   (1, 51, 2, [(0xe48f, 1)], 0),
   (1, 18, 2, [(0xec558ef, 1)], 0),
   (1, 3, 2, [(2801, 1), (0x3cf1, 1)], 0),
   (1, 1, 2, [(0x18cc77, 1)], 0),
   (1, 18, 7, [(2, 7), (0xd171, 1)], 0),
   (1, 6, 2, [(0x3152651, 1)], 0),
   (1, 24, 2, [(0x514bb, 1)], 0),
   (1, 13, 2, [(0x7b9d1b, 1)], 0),
   (1, 7, 2, [(0x17015, 1)], 0),
   (1, 3, 2, [(0x3de07, 1)], 0),
   (1, 18, 2, [(0x1abc21, 1)], 0),
   (0, 0x9af95503, 2, [(0x1085, 1), (0x224f, 1)], 0),
   (1, 5, 2, [], 1),
   (1, 3, 2, [(5, 3), (0xc829, 1)], 0),
   (1, 63, 2, [(0x58783, 1)], 0),
   (0, 0x3cf4b9d1, 2, [(29, 1), (0x26f5, 1)], 0),
   (1, 4, 2, [], 1),
   (1, 6, 2, [(1193, 1), (0x5d19, 1)], 0),
   (1, 14, 2, [(0x110635, 1)], 0),
   (1, 9, 2, [(0x27a567, 1)], 0),
   (1, 5, 2, [(0x189d43, 1)], 0),
   (1, 4, 2, [(863, 1), (0x20b9, 1)], 0),
   (1, 6, 2, [(0x10b7a27, 1)], 0),
   (1, 7, 2, [(2789, 1), (0x2861, 1)], 0),
   (1, 3, 2, [(0x14e8b9, 1)], 0),
   (1, 12, 2, [(0x19155b, 1)], 0),
   (1, 7, 2, [(0xdc255, 1)], 0),
   (1, 32, 2, [(443, 1), (0x16c3, 1)], 0),
   (1, 13, 2, [(0x148d, 1), (0x5b25, 1)], 0),
   (1, 5, 2, [(0x2ca6d, 1)], 0),
   (1, 6, 2, [(0x17edf3, 1)], 0),
   (1, 5, 2, [(0xd523, 1), (0xf7bb, 1)], 0),
   (1, 28, 2, [(263, 1), (0x8d5f, 1)], 0),
   (0, 0x234e5e65, 2, [(0x8d39799, 1)], 0),
   (1, 3, 2, [], 1),
   (1, 3, 2, [(0x4742e3, 1)], 0),
   (1, 3, 2, [(0x28729f, 1)], 0),
   (0, 0x1877e81d, 2, [(0x5d6d, 1)], 0),
   (1, 33, 2, [], 1),
   (1, 23, 2, [(59, 1), (0x127d, 1)], 0),
   (1, 37, 2, [(0x7ee35, 1)], 0),
   (0, 0x3085e0cb, 2, [(0x1ddc3b9, 1)], 0),
   (1, 33, 2, [], 1),
   (1, 23, 2, [(0x210d, 1), (0x2309, 1)], 0),
   (1, 23, 2, [(0x5abf0b, 1)], 0),
   (1, 1, 2, [(0x644db3, 1)], 0),
   (1, 1, 2, [(79, 1), (0x13e0d, 1)], 0),
   (1, 4, 3, [(19, 2), (0x8ebd, 1)], 0),
   (1, 54, 2, [(0x2c159, 1)], 0),
   (1, 23, 2, [(0x54ac895, 1)], 0),
   (1, 12, 2, [(281, 1), (0x661d, 1)], 0),
   (1, 1, 2, [(1663, 1), (0x18e03, 1)], 0),
   (1, 76, 2, [(0x15d7, 1), (0x1f2df, 1)], 0),
   (1, 23, 2, [(0x1c2d, 1), (0x792b, 1)], 0),
   (1, 87, 2, [(0x500d8f5, 1)], 0),
   (1, 14, 2, [(0x66437, 1)], 0),
   (0, 0x51bb39001, 2, [(0x1058a5, 1)], 0),
   (1, 3, 2, [], 1),
   (1, 1, 2, [(0x6fbf, 1), (0x31477, 1)], 0),
   (0, 0x16a4bb987, 2, [(0x7896b, 1)], 0),
   (0, 0x5a92ee61d, 2, [], 1),
   (1, 4, 2, [], 1),
   (0, 0x2faaf0ec1, 2, [(0x25939, 1)], 0),
   (1, 4, 2, [], 1),
   (1, 23, 2, [(0x11f40d, 1)], 0),
   (1, 20, 2, [(0xc32f9, 1)], 0),
   (0, 0x14340ecf, 2, [(0xa1a0767, 1)], 0),
   (1, 8, 2, [], 1),
   (1, 32, 2, [(0x39fb, 1), (0x69e5, 1)], 0),
   (1, 53, 2, [(0x127df5f, 1)], 0),
   (1, 36, 2, [(677, 1), (0x1051, 1)], 0),
   (0, 0x1372d2d75, 2, [(0x121f, 1), (0x63e9, 1)], 0),
   (1, 51, 2, [], 1),
   (0, 0x24f4736b, 2, [(227, 1), (1427, 1)], 0),
   (1, 49, 2, [], 1),
   (1, 23, 2, [(0x73327, 1)], 0),
   (1, 6, 2, [(0xdd0ed, 1)], 0),
   (1, 3, 2, [(3119, 1), (0x2b35d, 1)], 0),
   (0, 0x2bc9f743b, 2, [(0x518f, 1), (0x9d15, 1)], 0),
   (1, 29, 2, [], 1),
   (1, 6, 2, [(0x2a6d, 1), (0x32831, 1)], 0),
   (0, 0x560ddee3, 2, [(0x321c5, 1)], 0),
   (0, 0xac1bbdc7, 2, [], 1),
   (0, 0x408a672ab, 2, [], 1),
   (1, 3, 2, [], 1),
   (1, 88, 2, [(0x650bf, 1)], 0),
   (1, 3, 2, [(0x945e1b, 1)], 0),
   (1, 15, 2, [(0x44cd5b, 1)], 0)]

def E302 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(0, 0x1d8bfaf3, 2, [(0x136513, 1)], 0),
   (1, 1, 2, [], 1),
   (0, 0x32f4eecd, 2, [(0x2b169, 1)], 0),
   (1, 4, 2, [], 1),
   (0, 0x34359bb39, 2, [(0x45f7, 1), (0x7f5b, 1)], 0),
   (1, 1, 2, [], 1),
   (0, 0x1533b6d1, 2, [(0x25b145, 1)], 0),
   (1, 4, 2, [], 1),
   (1, 16, 2, [(0x6329b, 1)], 0),
   (0, 0x15a0c3f5d, 2, [(311, 1), (0x2027, 1)], 0),
   (1, 3, 2, [], 1),
   (0, 0x13e178d81f, 2, [(977, 1), (0x221b, 1)], 0),
   (1, 13, 2, [], 1),
   (0, 0x1b46d747, 2, [(0x138151, 1)], 0),
   (1, 23, 2, [], 1),
   (1, 5, 2, [(0x2117e75, 1)], 0),
   (0, 0x1523bc4b, 2, [(0x4280f, 1)], 0),
   (1, 16, 2, [], 1),
   (1, 1, 2, [(3253, 1), (0x16eb, 1)], 0),
   (1, 12, 2, [(0x1d99, 1), (0x4a39, 1)], 0),
   (1, 5, 2, [(131, 1), (0x27283, 1)], 0),
   (1, 33, 2, [(0x519c859, 1)], 0),
   (1, 56, 2, [(0xdf39a9, 1)], 0),
   (1, 18, 2, [(0x1da613, 1)], 0),
   (0, 0x29b2a4d5, 2, [(0x1f6561, 1)], 0),
   (1, 24, 2, [], 1),
   (1, 38, 2, [(0x8eecbf, 1)], 0),
   (1, 3, 2, [(0x753492b, 1)], 0),
   (1, 12, 2, [(3109, 1), (0x1db3, 1)], 0),
   (1, 91, 2, [(0x5d69a6f, 1)], 0),
   (0, 0x379ca61d, 2, [(449, 1), (587, 1)], 0),
   (0, 0x22c1e7d23, 2, [], 1),
   (1, 17, 2, [], 1),
   (1, 13, 2, [(1861, 1), (0x34d1b, 1)], 0),
   (1, 38, 2, [(0x452bbd, 1)], 0),
   (0, 0x32da3ae67, 2, [(0x28db87, 1)], 0),
   (1, 1, 2, [], 1),
   (1, 4, 2, [(0x132a39, 1)], 0),
   (0, 0x3476ecca3, 2, [(257, 1), (0x62a5, 1)], 0),
   (1, 56, 2, [], 1),
   (0, 0x39f9be33, 2, [(223, 1), (1049, 1)], 0),
   (1, 16, 2, [], 1),
   (1, 21, 2, [(0x119471, 1)], 0),
   (0, 0x20492aa1, 2, [(163, 1), (919, 1)], 0),
   (0, 0xc1b6ffc7, 2, [], 1),
   (1, 1, 2, [], 1),
   (1, 6, 2, [(1699, 1), (0x1ab55, 1)], 0),
   (1, 17, 2, [(0x25d33bf, 1)], 0),
   (1, 1, 2, [(719, 1), (0x7bef, 1)], 0),
   (0, 0xa74b6fd35, 2, [(11, 2), (137, 1), (883, 1)], 0),
   (1, 16, 2, [], 1),
   (0, 0x372e4d5d, 2, [(0x15674b, 1)], 0),
   (1, 4, 2, [], 1),
   (1, 221, 2, [(0x1a87, 1), (0x3de7f, 1)], 0),
   (0, 0x10a87335, 2, [(0x44f9, 1)], 0),
   (0, 0x42a1ccd5, 2, [], 1),
   (1, 17, 2, [], 1),
   (0, 0x4e93521b7, 2, [(0x2aa0e5, 1)], 0),
   (1, 37, 2, [], 1),
   (1, 52, 2, [(0x2638e85, 1)], 0),
   (1, 6, 2, [(0x4cdc67d, 1)], 0),
   (1, 5, 2, [(0x3a0771, 1)], 0),
   (0, 0xef7e6051, 2, [(2029, 2)], 0),
   (1, 5, 2, [], 1),
   (1, 12, 2, [(0x12770f9, 1)], 0),
   (1, 46, 2, [(461, 1), (0x110e1, 1)], 0),
   (0, 0x2ebcfae73, 2, [(0xf2c05, 1)], 0),
   (1, 43, 2, [], 1),
   (0, 0x51daa167, 2, [(0x5ca7, 1), (0x7115, 1)], 0),
   (1, 14, 2, [], 1),
   (0, 0x1dec62b09, 2, [(0xb5b6d, 1)], 0),
   (0, 0x4353de0d45, 2, [], 1),
   (1, 20, 2, [], 1),
   (0, 0x5e099ca09, 2, [(0x98e0f, 1)], 0),
   (0, 0x468735786d, 2, [], 1),
   (1, 7, 2, [], 1),
   (0, 0x214bda6d1, 2, [(0xbd6b41, 1)], 0),
   (1, 14, 2, [], 1),
   (1, 17, 2, [(0x13729, 1), (0x463f3, 1)], 0),
   (1, 1, 2, [(0x1335b3, 1)], 0),
   (1, 41, 2, [(0x4add7f5, 1)], 0),
   (0, 0x58e0fb2af9, 2, [(0x3127, 1), (0x1ddd7, 1)], 0),
   (0, 0xb1c1f655f3, 2, [], 1),
   (1, 6, 2, [], 1),
   (1, 18, 2, [(0x4c923ad, 1)], 0),
   (1, 18, 2, [(349, 1), (0x137d5, 1)], 0),
   (1, 7, 2, [(0x1583, 1), (0x9fe5f, 1)], 0),
   (1, 1, 2, [(0x1b679, 1), (0x3e5e1, 1)], 0),
   (1, 4, 2, [(0x14e93af, 1)], 0),
   (0, 0x21728f3087, 2, [(4073, 1), (0x1d87, 1)], 0),
   (1, 4, 2, [], 1),
   (0, 0x28d8be4c7, 2, [(0xc1a4b59, 1)], 0),
   (1, 12, 2, [], 1),
   (0, 0x2ac11a337, 2, [(0x27ed6b, 1)], 0),
   (0, 0xab0468cdd, 2, [], 1),
   (1, 81, 2, [], 1),
   (1, 16, 2, [(0x4bcbff, 1)], 0),
   (0, 0x798236db3, 2, [(0x1225f81, 1)], 0),
   (1, 1, 2, [], 1),
   (1, 4, 2, [(571, 1), (3067, 1)], 0),
   (0, 0xbd5cb80e5, 2, [(479, 1), (0x8bdb, 1)], 0),
   (1, 13, 2, [], 1),
   (1, 12, 2, [(691, 1), (0xbb349, 1)], 0),
   (1, 4, 2, [(0x1d3ab, 1), (0x39db5, 1)], 0),
   (0, 0x1607c2292c3, 2, [(0x3899, 1), (0x6863, 1)], 0),
   (1, 14, 2, [], 1),
   (0, 0x9f77b4fb, 2, [(0x96925, 1)], 0),
   (0, 0x27dded3ed, 2, [], 1),
   (1, 48, 2, [], 1),
   (0, 0x40cda94f, 2, [(0xfb5bc7, 1)], 0),
   (0, 0x80981bf8c5, 2, [], 1),
   (1, 38, 2, [], 1),
   (0, 0x20a6e687, 2, [(1249, 1), (0x1727, 1)], 0),
   (0, 0x414dcd0f, 2, [], 1),
   (1, 16, 2, [], 1),
   (1, 48, 2, [(0x19b2f77, 1)], 0),
   (1, 5, 2, [(0x1c0d911, 1)], 0),
   (0, 0x5b37c49ad, 2, [(3623, 1), (0x4159, 1)], 0),
   (1, 39, 2, [], 1),
   (0, 0x45d9f20b, 2, [(0x59053, 1)], 0),
   (1, 2, 2, [], 1),
   (1, 1, 2, [(2711, 1), (0x1bcad, 1)], 0),
   (1, 44, 2, [(257, 1), (389, 1), (2207, 1)], 0),
   (1, 1, 5, [(2, 6), (3, 1), (7, 1), (2221, 1)], 0),
   (0, 0x4da3f26a1, 2, [(241, 1), (0x2db3, 1)], 0),
   (1, 14, 2, [], 1),
   (1, 87, 2, [(0xa823f9, 1)], 0),
   (1, 3, 2, [(0x3cdd, 1), (0x4531, 1)], 0),
   (0, 0x36fd67ab11, 2, [(0x154351, 1)], 0),
   (1, 13, 2, [], 1),
   (1, 4, 2, [(0x161b, 1), (0x1693, 1)], 0),
   (0, 0x301238f8d5, 2, [(0x87655d, 1)], 0),
   (1, 17, 2, [], 1),
   (0, 0x12d7a7ac9, 2, [(0x7897645, 1)], 0),
   (1, 1, 2, [], 1),
   (1, 4, 2, [(0x1d591, 1), (0x53ccb, 1)], 0),
   (1, 12, 2, [(307, 1), (347, 1), (659, 1)], 0),
   (0, 0x8f6795c575, 2, [(0x36a44b, 1)], 0),
   (1, 7, 2, [], 1),
   (0, 0xb3d54ea5a7, 2, [(0x123ff07, 1)], 0),
   (1, 14, 2, [], 1),
   (1, 105, 2, [(0xde85dd5, 1)], 0),
   (0, 0x26ed1a01, 3, [(2, 9), (3877, 1)], 0),
   (1, 124, 2, [], 1),
   (1, 23, 2, [(353, 1), (0x16abf, 1)], 0),
   (1, 16, 2, [(0x368a9af, 1)], 0),
   (0, 0x18ce3d11, 2, [(0x16ecd, 1)], 0),
   (0, 0x94d56e67, 2, [], 1),
   (1, 49, 2, [], 1),
   (1, 14, 2, [(0x2a65, 1), (0x6366d, 1)], 0),
   (1, 6, 2, [(0x233d391, 1)], 0),
   (0, 0x68336b97, 2, [(7, 3), (0xa331, 1)], 0),
   (0, 0x5b2cfe243, 2, [], 1),
   (0, 0x4fc75e5faa1, 2, [], 1),
   (1, 60, 2, [], 1),
   (1, 24, 2, [(0x1c66399, 1)], 0),
   (1, 16, 2, [(3929, 1), (0x5f47, 1)], 0),
   (1, 6, 2, [(2, 1), (5, 1), (31, 1), (0x406d, 1)], 0)]

def E402 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(1, 35, 7, [(2, 4), (3, 1), (5, 1), (0x5f57, 1)], 0),
   (1, 23, 2, [(0xcd6ba7f, 1)], 0),
   (0, 0x9e1bceed, 2, [(0x25e611, 1)], 0),
   (1, 14, 2, [], 1),
   (0, 0x376afdad, 2, [(0xddabf6b, 1)], 0),
   (1, 60, 2, [], 1),
   (0, 0xb499972035, 2, [(0x264bef1, 1)], 0),
   (1, 17, 2, [], 1),
   (1, 4, 2, [(0x175d, 1), (0x7f4b7, 1)], 0),
   (1, 3, 2, [(0x2681, 1), (0x3e6bf, 1)], 0),
   (0, 0x201d0af2e4d, 2, [(0x800c21f, 1)], 0),
   (1, 3, 2, [], 1),
   (1, 12, 2, [(2777, 1), (0x61c7, 1)], 0),
   (1, 119, 2, [(0x260f, 1), (0x5381, 1)], 0),
   (0, 0x499b39a1, 2, [(0x178dd5, 1)], 0),
   (1, 23, 2, [], 1),
   (1, 20, 2, [(0x91c1, 1), (0x8741b, 1)], 0),
   (1, 85, 2, [(0x119397d, 1)], 0),
   (1, 3, 2, [(0x9ac895, 1)], 0),
   (1, 1, 2, [(1777, 1), (0x3145d, 1)], 0),
   (0, 0x246b0603, 2, [(0xcaaca7, 1)], 0),
   (1, 56, 2, [], 1),
   (0, 0x3eefa8c2d2d, 2, [(0x2bde85b, 1)], 0),
   (1, 16, 2, [], 1),
   (1, 13, 2, [(0xe99ccb, 1)], 0),
   (0, 0x58e51897e3, 2, [(0xb74c3, 1)], 0),
   (1, 38, 2, [], 1),
   (1, 67, 30, [(2, 3), (3, 1), (7, 1), (13, 1), (3911, 1)], 0),
   (1, 4, 2, [(1303, 1), (0x6727, 1)], 0),
   (1, 67, 2, [(0x10b1, 1), (0x493c9, 1)], 0),
   (1, 39, 2, [(0xdcd1eb, 1)], 0),
   (0, 0x249eff4f5, 2, [(0x266c101, 1)], 0),
   (0, 0x493dfe9eb, 2, [], 1),
   (1, 15, 2, [], 1),
   (1, 4, 2, [(0x7e5d8f, 1)], 0),
   (1, 17, 2, [(587, 1), (0x199e5, 1)], 0),
   (0, 0x1806c4c97d7, 2, [(1291, 1), (0x39601, 1)], 0),
   (1, 16, 2, [], 1),
   (0, 0x6aeae8c84b, 2, [(0xd4923, 1)], 0),
   (1, 16, 2, [], 1),
   (0, 0x123483a51, 2, [(2003, 1), (0x422f, 1)], 0),
   (1, 14, 2, [], 1),
   (0, 0x11250f95, 2, [(0x44943e5, 1)], 0),
   (1, 37, 2, [], 1),
   (1, 12, 2, [(0x27f0175, 1)], 0),
   (1, 23, 2, [(0xe0e3, 1), (0x67553, 1)], 0),
   (1, 1, 7, [(2, 6), (3, 1), (5, 1), (0x20a1, 1)], 0),
   (1, 17, 2, [(0x3b11, 1), (0x14d73, 1)], 0),
   (1, 16, 2, [(101, 1), (0x12641, 1)], 0),
   (1, 48, 2, [(419, 1), (1699, 1), (3209, 1)], 0),
   (0, 0x13ac3a37, 2, [(3181, 1), (0x438d, 1)], 0),
   (0, 0x4eb0e8dd, 2, [], 1),
   (1, 1, 2, [], 1),
   (1, 3, 2, [(0xe5fbcb, 1)], 0),
   (1, 24, 2, [(0x25759b5, 1)], 0),
   (1, 36, 2, [(0xa58b48d, 1)], 0),
   (1, 100, 2, [(0x86c4155, 1)], 0),
   (1, 17, 3, [(2, 3), (41, 1), (173, 1), (281, 1)], 0),
   (1, 7, 2, [(0xcd3943f, 1)], 0),
   (1, 56, 2, [(5, 2), (47, 1), (0x26b3, 1)], 0),
   (0, 0x1512642d, 2, [(0x3fa69, 1)], 0),
   (1, 17, 2, [], 1),
   (1, 35, 2, [(0xfe4b, 1), (0xaacb3, 1)], 0),
   (0, 0x1e7700bf9, 2, [(0x41f89, 1)], 0),
   (1, 39, 2, [], 1),
   (1, 5, 2, [(0x1748047, 1)], 0),
   (0, 0x233da575b, 2, [(0x9182ab3, 1)], 0),
   (1, 24, 2, [], 1),
   (0, 0x6b249e97075, 2, [(641, 1), (0xb51c3, 1)], 0),
   (1, 36, 2, [], 1),
   (0, 0x72b3eb3f65, 2, [(0x20a2b97, 1)], 0),
   (1, 3, 2, [], 1),
   (0, 0x165a8dc7, 2, [(0x12f8f, 1)], 0),
   (1, 16, 2, [], 1),
   (0, 0xf25271b87, 2, [(0x128299, 1)], 0),
   (1, 1, 2, [], 1),
   (1, 5, 3, [(2, 1), (3, 1), (5, 2), (7, 1), (17, 1), (659, 1)], 0),
   (0, 0x1be3e6e2bc3, 2, [(0xa86d, 1), (0xbab5, 1)], 0),
   (1, 23, 2, [], 1),
   (0, 0xcc86c6cadf, 2, [(0xe307a93, 1)], 0),
   (1, 3, 2, [], 1),
   (0, 0x147470d25, 2, [(0x16fd9, 1)], 0),
   (1, 5, 2, [], 1),
   (0, 0x332aa8c85, 2, [(0xff31d, 1)], 0),
   (1, 48, 2, [], 1),
   (1, 3, 2, [(2473, 1), (0x276b, 1)], 0),
   (1, 69, 6, [(2, 2), (5, 1), (53, 1), (0xabc1, 1)], 0),
   (1, 13, 2, [(0xec0e103, 1)], 0),
   (0, 0x1025615b, 2, [(2297, 1), (3931, 1)], 0),
   (1, 3, 2, [], 1),
   (1, 17, 7, [(2, 3), (17, 1), (0x37d1d, 1)], 0),
   (1, 36, 2, [(2, 1), (3, 3), (5, 1), (13, 1), (0x1df5, 1)], 0),
   (0, 0x2660b1f8a57, 2, [(0x1dbf459, 1)], 0),
   (1, 32, 2, [], 1),
   (0, 0x68d46a55b, 2, [(0x1f67, 1), (0x80ff, 1)], 0),
   (1, 14, 2, [], 1),
   (1, 90, 2, [(2, 2), (3, 1), (563, 1), (2383, 1)], 0),
   (0, 0x17678d3b, 2, [(227, 1), (0x107b, 1)], 0),
   (1, 12, 2, [], 1),
   (1, 89, 7, [(2, 3), (3, 1), (11, 1), (0x1cf91, 1)], 0),
   (0, 0x4697a50f, 2, [(0x70f2a1b, 1)], 0),
   (0, 0x9ed53361d, 2, [], 1),
   (1, 17, 2, [], 1),
   (1, 18, 2, [(0x435f97f, 1)], 0),
   (1, 32, 2, [(0x476f, 1), (0xbe7f, 1)], 0),
   (1, 72, 2, [(0x4025, 1), (0x1e149, 1)], 0),
   (1, 4, 2, [(0x27a8673, 1)], 0),
   (1, 3, 3, [(2, 3), (43, 1), (0x43195, 1)], 0),
   (1, 46, 2, [(0x166d, 1), (0x25b1, 1)], 0),
   (1, 7, 2, [(0xd195, 1), (0xdc99, 1)], 0),
   (0, 0x7924bd05d, 2, [(2029, 1), (0x32a7, 1)], 0),
   (0, 0x1e492f4175, 2, [], 1),
   (1, 35, 2, [], 1),
   (1, 12, 2, [(3527, 1), (0x594d, 1)], 0),
   (1, 43, 2, [(0x24e89b5, 1)], 0),
   (0, 0xa3fa70963bcf, 2, [(0x258aa33, 1)], 0),
   (1, 33, 2, [], 1),
   (1, 1, 7, [(2, 1), (3, 1), (17, 1), (223, 1), (947, 1)], 0),
   (0, 0x2605e121, 2, [(373, 1), (509, 1)], 0),
   (0, 0x8e960c3bd, 2, [], 1),
   (0, 0x10b5956f027, 2, [], 1),
   (1, 6, 2, [], 1),
   (1, 6, 2, [(1031, 1), (0xe0933, 1)], 0),
   (0, 0x33099f8b, 2, [(0x31fcf, 1)], 0),
   (0, 0x13239bd43, 2, [], 1),
   (1, 36, 2, [], 1),
   (0, 0x2c51bae75, 2, [(0x2d05d23, 1)], 0),
   (1, 29, 2, [], 1),
   (0, 0xbde257e01, 5, [(2, 9), (0x103f, 1)], 0),
   (1, 7, 2, [], 1),
   (1, 6, 2, [(0x3455, 1), (0xd829, 1)], 0),
   (1, 5, 7, [(2, 1), (5, 1), (7, 1), (149, 1), (2819, 1)], 0),
   (0, 0x39081f5e9, 2, [(0x374db1d, 1)], 0),
   (1, 23, 2, [], 1),
   (1, 49, 2, [(0xc99579d, 1)], 0),
   (1, 17, 2, [(2, 1), (31, 1), (0xae66d, 1)], 0),
   (0, 0x705ec6ef, 2, [(139, 1), (677, 1)], 0),
   (1, 6, 2, [], 1),
   (0, 0x1f5519cbf, 2, [(1471, 1), (0x3703, 1)], 0),
   (1, 120, 2, [], 1),
   (0, 0x2addfcdb, 2, [(0x5b5ad, 1)], 0),
   (1, 7, 2, [], 1),
   (0, 0x1da41fb62047, 2, [(0x53b9, 1), (0xfd6d, 1)], 0),
   (1, 4, 2, [], 1),
   (1, 16, 2, [(0x41ac52f, 1)], 0),
   (0, 0x32482b6dc7, 2, [(0x90449, 1)], 0),
   (1, 1, 2, [], 1),
   (1, 67, 2, [(0x461d11b, 1)], 0),
   (1, 33, 2, [(11, 1), (19, 2), (89, 2)], 0)]

def E502 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(0, 0x403526ddf, 2, [(0x2239, 1), (0x5563, 1)], 0),
   (0, 0x2fa772d8b83, 2, [], 1),
   (1, 18, 2, [], 1),
   (0, 0xc03bed6d77, 2, [(0x2308f9, 1)], 0),
   (1, 52, 2, [], 1),
   (0, 0xf553d605, 2, [(1013, 1), (0x783d, 1)], 0),
   (1, 6, 2, [], 1),
   (0, 0x8178446b7, 2, [(0x11ef, 1), (0x10cd3, 1)], 0),
   (1, 4, 2, [], 1),
   (0, 0x2f4c994d3, 2, [(0x56fff, 1)], 0),
   (1, 16, 2, [], 1),
   (1, 18, 3, [(2, 7), (11, 1), (41, 1), (0x1223, 1)], 0),
   (0, 0x1be5997f201, 3, [(2, 9), (131, 1), (271, 1)], 0),
   (1, 6, 2, [], 1),
   (0, 0x2d8c15d7, 2, [(0x13bdf, 1)], 0),
   (1, 38, 2, [], 1),
   (0, 0xf6509e81, 5, [(2, 7), (0x4aef, 1)], 0),
   (1, 6, 2, [], 1),
   (0, 0x16ab3813ab, 2, [(0x5b2f1, 1)], 0),
   (0, 0x13a87aa10e4b, 2, [], 1),
   (1, 32, 2, [], 1),
   (0, 0x1bc145477, 2, [(0xd0368b, 1)], 0),
   (0, 0xad77f0fe7c1, 2, [], 1),
   (1, 32, 2, [], 1),
   (1, 44, 2, [(0x3d2e2fd, 1)], 0),
   (1, 49, 2, [(0x156b, 1), (0xbd5f, 1)], 0),
   (0, 0x189cc3f1, 2, [(0x8eff, 1)], 0),
   (1, 14, 2, [], 1),
   (1, 3, 2, [(3, 2), (1129, 1), (0x20c5, 1)], 0),
   (1, 88, 3, [(5, 4), (11, 1), (0x5a01, 1)], 0),
   (1, 1, 2, [(2063, 1), (0x3b5a5, 1)], 0),
   (0, 0x15bc646c6c45d, 2, [(0xa96de3d, 1)], 0),
   (1, 33, 2, [], 1),
   (1, 1, 3, [(2, 3), (79, 1), (0x63cc1, 1)], 0),
   (0, 0x11b8dcf2ac3, 2, [(347, 1), (0x324d7, 1)], 0),
   (1, 83, 2, [], 1),
   (1, 18, 3, [(2, 7), (67, 1), (0x4e5f, 1)], 0),
   (1, 17, 2, [(2, 1), (5, 1), (443, 1), (0x38d5, 1)], 0),
   (1, 3, 2, [(0x9e33, 1), (0x10a8f, 1)], 0),
   (0, 0x3cf138bf, 2, [(0x2c5257d, 1)], 0),
   (0, 0x79e2717f, 2, [], 1),
   (1, 1, 2, [], 1),
   (1, 118, 2, [(743, 1), (0x1df99, 1)], 0),
   (1, 17, 10, [(2, 3), (3, 1), (7, 1), (17, 1), (43, 1), (691, 1)], 0),
   (0, 0x1170ceccb1, 2, [(0x70ff, 1), (0x7e71, 1)], 0),
   (0, 0x14703257df6c1, 2, [], 1),
   (1, 14, 2, [], 1),
   (0, 0xfd6825ab3, 2, [(0x70771, 1)], 0),
   (1, 3, 2, [], 1),
   (0, 0x2704e0be39, 2, [(0x16ba529, 1)], 0),
   (1, 17, 2, [], 1),
   (1, 54, 2, [(0x3445, 1), (0x25613, 1)], 0),
   (0, 0x1b30de5b94c9, 2, [(0x1537, 1), (0x36aaf, 1)], 0),
   (1, 28, 2, [], 1),
   (1, 1, 11, [(2, 6), (3, 1), (5, 1), (113, 1), (809, 1)], 0),
   (0, 0xf758d5027, 2, [(0x1214d25, 1)], 0),
   (1, 36, 2, [], 1),
   (0, 0x2db39fccb, 2, [(0x3b16c97, 1)], 0),
   (1, 20, 2, [], 1),
   (1, 37, 2, [(0x919d, 1), (0xb00e9, 1)], 0),
   (1, 56, 5, [(2, 3), (11, 1), (31, 1), (0x19499, 1)], 0),
   (1, 56, 5, [(2, 1), (2789, 1), (0x39bf, 1)], 0),
   (1, 63, 2, [(1153, 1), (0x91277, 1)], 0),
   (1, 16, 2, [(1907, 1), (0x8b45d, 1)], 0),
   (0, 0x216c15b6d06d, 6, [(2, 2), (3, 2), (5, 1), (0xa331, 1)], 0),
   (0, 0x216c15b6d06d1, 2, [], 1),
   (1, 63, 2, [], 1),
   (0, 0x24b7f00c1, 2, [(0x48725, 1)], 0),
   (0, 0x22b3dedc46773, 2, [], 1),
   (1, 4, 2, [], 1),
   (0, 0x19b210b53, 2, [(0x197f129, 1)], 0),
   (1, 23, 2, [], 1),
   (0, 0x121716df, 2, [(0xbdfe5, 1)], 0),
   (1, 93, 2, [], 1),
   (1, 67, 3, [(2, 4), (7, 1), (11, 2), (79, 1), (211, 1)], 0),
   (0, 0x85149953e9, 2, [(0x11a7, 1), (0x8ef61, 1)], 0),
   (1, 6, 2, [], 1),
   (0, 0x2896fec1d71, 2, [(479, 1), (0x11645, 1)], 0),
   (0, 0xf389f88b0a7, 2, [], 1),
   (1, 36, 2, [], 1),
   (1, 24, 2, [(5, 1), (89, 1), (331, 1), (547, 1)], 0),
   (0, 0x4b5f0b4039, 2, [(181, 1), (0x3ecef, 1)], 0),
   (1, 3, 2, [], 1),
   (1, 18, 2, [(0x17f3, 1), (0x20b6f, 1)], 0),
   (1, 160, 2, [(0x8c39, 1), (0x9cc67, 1)], 0),
   (0, 0x127629426d, 2, [(43, 1), (0xe375, 1)], 0),
   (1, 53, 2, [], 1),
   (1, 89, 2, [(0x1ddb, 1), (0xe17af, 1)], 0),
   (1, 20, 3, [(2, 6), (37, 1), (0x10189, 1)], 0),
   (1, 51, 3, [(13, 1), (23, 1), (1063, 1), (1549, 1)], 0),
   (1, 23, 2, [(13, 1), (1831, 1), (0x25f7, 1)], 0),
   (1, 12, 2, [(0x11e84d, 1), (0x694505, 1)], 0),
   (0, 0x295f4bb1e7, 2, [(0x25859, 1), (0x2f0b9, 1)], 0),
   (1, 14, 2, [], 1),
   (0, 0x869ca12b, 2, [(0x4df719, 1)], 0),
   (0, 0x10d394257, 2, [], 1),
   (1, 14, 2, [], 1),
   (0, 0x10a04d60e119, 2, [(0x5f22379, 1)], 0),
   (1, 7, 2, [], 1),
   (1, 36, 2, [(0x1e5f9f, 1), (0x15b90f5, 1)], 0),
   (0, 0x6115ef049d, 2, [(0xd98a36f, 1)], 0),
   (1, 69, 2, [], 1),
   (0, 0x6b2b9b9f, 2, [(0x13c93, 1)], 0),
   (1, 17, 2, [], 1),
   (0, 0x1eb6d6ad, 2, [(79, 1), (1283, 1)], 0),
   (0, 0xc6d0173c37df, 2, [], 1),
   (1, 93, 2, [], 1),
   (1, 16, 2, [(0x3a8bb, 1), (0x98e3f, 1)], 0),
   (0, 0x14346e11183, 2, [(29, 2), (1747, 1)], 0),
   (0, 0x3a16bc71258b, 2, [], 1),
   (1, 4, 2, [], 1),
   (0, 0x1832dc5b3, 2, [(2239, 1), (0x11a7, 1)], 0),
   (0, 0x36726fcd2d, 2, [], 1),
   (1, 56, 2, [], 1),
   (1, 48, 2, [(0x2867, 1), (0x25763, 1)], 0),
   (0, 0x47c83da269, 2, [(0x2ad693, 1)], 0),
   (1, 17, 2, [], 1),
   (0, 0x1856fcc9, 2, [(0x8617, 1)], 0),
   (1, 14, 2, [], 1),
   (1, 6, 2, [(3, 1), (7, 1), (13, 1), (811, 1), (919, 1)], 0),
   (0, 0x6e53532aec9, 2, [(2677, 1), (0x526d, 1)], 0),
   (1, 144, 2, [], 1),
   (0, 0x6d85480cc9f51, 2, [(499, 1), (0x8481b, 1)], 0),
   (1, 23, 2, [], 1),
   (0, 0x10aac5fb, 2, [(0xd6ae3, 1)], 0),
   (0, 0x245a1792b43f, 2, [], 1),
   (1, 29, 2, [], 1),
   (0, 0x50d17ea5f9, 2, [(0x438b, 1), (0x70ab, 1)], 0),
   (1, 5, 2, [], 1),
   (0, 0x317c74843, 2, [(0x3ffb6ab, 1)], 0),
   (0, 0x3d1aa67700acf, 2, [], 1),
   (1, 107, 2, [], 1),
   (0, 0x41e04f8d, 2, [(0x42977, 1)], 0),
   (1, 16, 2, [], 1),
   (1, 95, 2, [(0x75b9, 1), (0x11333, 1)], 0),
   (0, 0x82491275, 2, [(0x453bb, 1)], 0),
   (1, 7, 2, [], 1),
   (0, 0x15d21787c983, 2, [(0xba85967, 1)], 0),
   (1, 13, 2, [], 1),
   (1, 60, 2, [(107, 1), (479, 1), (0x1de1, 1)], 0),
   (1, 33, 2, [(47, 1), (479, 1), (0xa2d1, 1)], 0),
   (1, 3, 2, [(0x1573e49, 1), (0x7595c8f, 1)], 0),
   (0, 0x6c0edac37, 2, [(0x1c66bad, 1)], 0),
   (0, 0x1ea707378e286b, 2, [], 1),
   (1, 77, 2, [], 1),
   (1, 49, 2, [(0x10db8d, 1), (0x4556cb, 1)], 0),
   (1, 35, 2, [(0x21b0b9, 1), (0x1c6a771, 1)], 0),
   (0, 0x59ea0a8cf, 2, [(0xb1647, 1)], 0),
   (1, 20, 2, [], 1),
   (0, 0x80ef7b5935, 2, [(0x2ced21, 1)], 0),
   (1, 16, 2, [], 1),
   (0, 0x24bad52b09b401, 3, [(2, 10), (0x41ab3, 1)], 0),
   (1, 3, 2, [], 1),
   (1, 47, 2, [(0x3c5b, 1), (0x76e25, 1)], 0),
   (0, 0x2efff4ce5b, 2, [(0x821bb1, 1)], 0),
   (1, 16, 2, [], 1),
   (0, 0x1e1d372ab, 2, [(1009, 1), (0x28db, 1)], 0),
   (1, 33, 2, [], 1),
   (0, 0x47b0cdd1, 2, [(23, 1), (37, 1), (151, 1)], 0),
   (0, 0x87c33934a5e97, 2, [], 1),
   (1, 56, 2, [], 1),
   (0, 0x9a0a49fa1, 2, [(373, 1), (0x615b, 1)], 0),
   (0, 0x27b6a712783, 2, [], 1),
   (1, 29, 2, [], 1),
   (0, 0xf021f947, 2, [(0x2734913, 1)], 0),
   (0, 0x32a72a94fb, 2, [], 1),
   (0, 0x2d96c42b2607f9, 2, [], 1),
   (1, 17, 2, [], 1),
   (1, 6, 2, [(3, 1), (29, 1), (241, 1), (0x58f9, 1)], 0),
   (1, 3, 2, [(0x150f89, 1), (0x21c619, 1)], 0),
   (0, 0x2e2662e727, 2, [(0x12b9, 1), (0x21e5, 1)], 0),
   (1, 5, 2, [], 1),
   (0, 0x368a0db16ac3, 2, [(0x76acb1b, 1)], 0),
   (1, 6, 2, [], 1),
   (1, 37, 2, [(0xa7ab, 1), (0x173d5, 1)], 0),
   (0, 0x10b017e2b, 2, [(0x1fe19c7, 1)], 0),
   (1, 16, 2, [], 1)]

def E602 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(1, 1, 2, [(0x3d6fbd, 1), (0x277393f, 1)], 0),
   (0, 0x4553452f, 2, [(4057, 1), (0x14bd, 1)], 0),
   (0, 0x33fe73e35, 2, [], 1),
   (0, 0x143cbc52f40bab, 2, [], 1),
   (1, 3, 2, [], 1),
   (0, 0x1ce4cc6d9, 2, [(0x366362b, 1)], 0),
   (1, 23, 2, [], 1),
   (1, 3, 2, [(131, 1), (223, 1), (0x8911, 1)], 0),
   (0, 0xed627e7d, 2, [(0x2169d, 1)], 0),
   (1, 18, 2, [], 1),
   (1, 87, 2, [(31, 1), (71, 1), (0x30d97, 1)], 0),
   (1, 12, 2, [(1777, 1), (0x20cc5, 1)], 0),
   (1, 20, 2, [(229, 1), (3041, 1), (3643, 1)], 0),
   (0, 0x1662bbb2ab, 2, [(0x396b63, 1)], 0),
   (1, 112, 2, [], 1),
   (0, 0xf17d3f9d, 2, [(97, 1), (0xd12d, 1)], 0),
   (0, 0x2d477bed71, 2, [], 1),
   (0, 0xb51defb5c5, 2, [], 1),
   (1, 29, 2, [], 1),
   (0, 0xd58669e7f, 2, [(1451, 1), (0xe917, 1)], 0),
   (1, 48, 2, [], 1),
   (1, 16, 5, [(2, 3), (1151, 1), (0x6ca1, 1)], 0),
   (0, 0x134abb21015, 2, [(0xa74109, 1)], 0),
   (1, 7, 2, [], 1),
   (1, 36, 5, [(2, 2), (11, 1), (521, 1), (0x4ee9, 1)], 0),
   (0, 0x3b478591e8e8f, 2, [(0x7655191, 1)], 0),
   (0, 0x6054390d1a7a87, 2, [], 1),
   (1, 6, 2, [], 1),
   (0, 0x1c935ebdea69, 3, [(2, 3), (7, 1), (0x1fd77, 1)], 0),
   (1, 32, 2, [], 1),
   (0, 0x3c07561f, 2, [(193, 1), (0x4555, 1)], 0),
   (0, 0x2275661bc38d, 2, [], 1),
   (1, 1, 2, [], 1),
   (0, 0x99ffc667, 2, [(0x1b7dff, 1)], 0),
   (0, 0x1e0f24c1eac9, 2, [], 1),
   (0, 0x783c9307ab25, 2, [], 1),
   (1, 17, 2, [], 1),
   (0, 0x4838f94b2ff, 2, [(0x237301, 1)], 0),
   (1, 63, 2, [], 1),
   (1, 54, 5, [(3, 2), (7, 1), (41, 1), (0x54f37, 1)], 0),
   (0, 0x24efb89673, 2, [(0x613d27, 1)], 0),
   (1, 76, 2, [], 1),
   (0, 0xf9c4faed, 2, [(0x5e57d, 1)], 0),
   (0, 0x12c80fde525, 2, [], 1),
   (1, 17, 2, [], 1),
   (0, 0xdbeffa457, 2, [(257, 1), (0x253db, 1)], 0),
   (1, 7, 2, [], 1),
   (0, 0x8f88b7997, 2, [(0x1dcac1, 1)], 0),
   (0, 0x1782568243963, 2, [], 1),
   (1, 29, 2, [], 1),
   (0, 0x1a49b55d9, 2, [(0xac249, 1)], 0),
   (1, 24, 2, [], 1),
   (0, 0x2afcc2cb, 2, [(0xff2ed, 1)], 0),
   (1, 5, 2, [], 1),
   (1, 20, 2, [(0x2a6757, 1), (0x5e98e8f, 1)], 0),
   (1, 72, 2, [(0x426731, 1), (0x86e5d3, 1)], 0),
   (0, 0x24849e5d, 2, [(0x265063, 1)], 0),
   (1, 4, 2, [], 1),
   (1, 7, 5, [(3, 2), (31, 1), (167, 1), (0x8425, 1)], 0),
   (0, 0xa2a786767b, 2, [(0xabf9aed, 1)], 0),
   (1, 60, 2, [], 1),
   (0, 0x1cd36431, 2, [(0x18d8b, 1)], 0),
   (0, 0x734d90c5, 2, [], 1),
   (1, 90, 2, [], 1),
   (0, 0x14bed925, 2, [(0x3431f, 1)], 0),
   (1, 95, 2, [], 1),
   (0, 0x3db48ccb, 2, [(0xa13075, 1)], 0),
   (1, 29, 2, [], 1),
   (0, 0x1444bca7, 2, [(0x989c23, 1)], 0),
   (0, 0xc232d6c8d3b001, 2, [], 1),
   (1, 3, 2, [], 1),
   (0, 0x63b3f9e7, 2, [(0x16d47d, 1)], 0),
   (1, 53, 2, [], 1),
   (0, 0x5ffe2f9b6b3, 2, [(7, 4), (0x94121, 1)], 0),
   (1, 13, 2, [], 1),
   (0, 0x259fc541, 2, [(2237, 1), (0x1139, 1)], 0),
   (1, 37, 2, [], 1),
   (0, 0x105bec931, 2, [(0x34595b7, 1)], 0),
   (1, 20, 2, [], 1),
   (0, 0x790bc99bb, 2, [(0x5a9b897, 1)], 0),
   (1, 83, 2, [], 1),
   (0, 0x5bad68db, 2, [(101, 1), (0x8911, 1)], 0),
   (1, 7, 2, [], 1),
   (0, 0x1252586f, 2, [(1699, 1), (0x327b, 1)], 0),
   (0, 0xf9a1f4e861, 2, [], 1),
   (1, 12, 2, [], 1),
   (1, 36, 3, [(3, 2), (7, 2), (97, 1), (131, 1), (601, 1)], 0),
   (0, 0x6316190cb, 2, [(0xf272a1, 1)], 0),
   (0, 0x1328c5d7f409, 2, [], 1),
   (1, 60, 2, [], 1),
   (1, 83, 2, [(2, 2), (251, 1), (0x630b3, 1)], 0),
   (0, 0x19b988a2c83b, 2, [(0x4c38b6f, 1)], 0),
   (1, 54, 2, [], 1),
   (0, 0xf5fadb07, 2, [(0x833074d, 1)], 0),
   (1, 23, 2, [], 1),
   (0, 0x889888f9, 2, [(1873, 1), (0x1c73, 1)], 0),
   (1, 93, 2, [], 1),
   (0, 0x322eecdfc5, 2, [(0x78588d3, 1)], 0),
   (1, 33, 2, [], 1),
   (0, 0x5af9a165, 2, [(0x1842917, 1)], 0),
   (0, 0x221d9c85f, 2, [], 1),
   (0, 0xccb1ab23b, 2, [], 1),
   (1, 65, 2, [], 1),
   (1, 53, 2, [(3, 4), (73, 1), (439, 1), (3467, 1)], 0),
   (0, 0x18f44d8e63, 2, [(103, 1), (0x92cb, 1)], 0),
   (1, 14, 2, [], 1),
   (1, 24, 2, [(0x223351, 1), (0x1d87789, 1)], 0),
   (0, 0xf7196e56f9b, 2, [(0x1d0b675, 1)], 0),
   (1, 23, 2, [], 1),
   (0, 0xc1b13b15503401, 2, [(0x6947, 1), (0xec131, 1)], 0),
   (1, 4, 2, [], 1),
   (0, 0x6ae71ddf6eddb, 13, [(2, 1), (3, 1), (5, 1), (89, 1), (0x728f, 1)], 0),
   (0, 0x502d5667932645, 2, [], 1),
   (1, 20, 2, [], 1),
   (1, 56, 2, [(37, 1), (379, 1), (0x13a2d, 1)], 0),
   (0, 0xc712a893, 2, [(1277, 1), (0x2ba9, 1)], 0),
   (0, 0xdff4fda57, 2, [], 1),
   (0, 0x37fd3f695d, 2, [], 1),
   (0, 0x9c1a538c030ad, 2, [], 1),
   (0, 0x13834a7180615b, 2, [], 1),
   (1, 56, 2, [], 1),
   (1, 95, 2, [(0x5ddd, 1), (0x6cf5, 1)], 0),
   (0, 0x153473cb49, 2, [(409, 1), (0x8b93, 1)], 0),
   (0, 0x2a68e79693, 2, [], 1),
   (0, 0x15de1769a3cd, 2, [], 1),
   (1, 3, 2, [], 1),
   (0, 0xf3f030eb, 2, [(0x2b897, 1)], 0),
   (0, 0xedcd757e63b25f, 2, [], 1),
   (1, 16, 2, [], 1),
   (0, 0x8afd4719, 2, [(47, 1), (0x58bd, 1)], 0),
   (1, 118, 2, [], 1),
   (0, 0x3834348aaf, 2, [(0x1e81fa3, 1)], 0),
   (1, 33, 2, [], 1),
   (0, 0x3ba35e0f, 2, [(0x12e47, 1)], 0),
   (1, 89, 2, [], 1),
   (0, 0x6be3bbc299, 2, [(0x22f087f, 1)], 0),
   (0, 0x3292c00337b9, 2, [], 1),
   (1, 38, 2, [], 1),
   (0, 0x284750ca3ec1c1, 2, [(0x1763, 1), (0x18af7, 1)], 0),
   (1, 4, 2, [], 1),
   (1, 53, 5, [(2, 2), (3, 3), (61, 1), (71, 1), (1907, 1)], 0),
   (0, 0x9fa91a73, 2, [(0x2fa33d, 1)], 0),
   (0, 0xdf467afcd3, 2, [], 1),
   (1, 1, 2, [], 1),
   (0, 0xb3bb5e61, 2, [(0xe3c77, 1)], 0),
   (0, 0x19465945a5, 2, [], 1),
   (1, 7, 2, [], 1),
   (1, 51, 2, [(2, 1), (17, 1), (3547, 1), (0x1da5, 1)], 0),
   (1, 31, 2, [(0x282623, 1), (0x11f3f27, 1)], 0),
   (0, 0x32605c70bff, 2, [(0x299473, 1)], 0),
   (1, 14, 2, [], 1),
   (1, 67, 2, [(0x4679, 1), (0x38c65, 1)], 0),
   (0, 0x3420ba8ef0db3, 2, [(73, 2), (0x2f35d, 1)], 0),
   (1, 20, 2, [], 1),
   (0, 0x4fbc6aba75, 2, [(0x378233, 1)], 0),
   (1, 13, 2, [], 1),
   (0, 0x128d1e2125d, 2, [(1213, 1), (0x81113, 1)], 0),
   (1, 1, 2, [], 1),
   (0, 0x7860a7081, 3, [(2, 7), (0x6947, 1)], 0),
   (1, 16, 2, [], 1),
   (0, 0x2cad48c7, 2, [(0x17ba93, 1)], 0),
   (0, 0x10c0fb4ab, 2, [], 1),
   (1, 1, 2, [], 1),
   (0, 0x701dc3d5e8eb, 2, [(0xebe7c9, 1)], 0),
   (1, 6, 2, [], 1),
   (0, 0x12998d05, 2, [(0x4a66341, 1)], 0),
   (0, 0x230fdc48f0e5, 2, [], 1),
   (1, 33, 2, [], 1),
   (0, 0xe8785d6ee5, 2, [(0x3023, 1), (0xe16d, 1)], 0),
   (1, 56, 2, [], 1),
   (1, 32, 2, [(0x8bf7, 1), (0x2bf81, 1)], 0),
   (0, 0x8493a2f1, 2, [(0x2c31365, 1)], 0),
   (1, 49, 2, [], 1),
   (1, 67, 2, [(29, 1), (0x1e71, 1), (0x7efb, 1)], 0),
   (0, 0x5a8ea3fe7, 2, [(2503, 1), (0x27ef, 1)], 0),
   (0, 0x43eafafed5, 2, [], 1),
   (1, 89, 2, [], 1),
   (0, 0x1cc771a755, 2, [(0x642c67, 1)], 0),
   (1, 36, 2, [], 1),
   (0, 0x2088a613f, 2, [(0x59027, 1)], 0),
   (1, 33, 2, [], 1),
   (1, 1, 3, [(2, 12), (11, 1), (151, 1), (271, 1)], 0),
   (0, 0x2644d3542194e83, 2, [(1409, 1), (2971, 1), (0x26dd, 1)], 0),
   (1, 95, 2, [], 1),
   (1, 1, 2, [(3571, 1), (0x46e8f, 1)], 0),
   (0, 0xbd66edf19, 2, [(3833, 1), (0xefe1, 1)], 0),
   (1, 4, 2, [], 1),
   (1, 90, 2, [(2, 1), (19, 1), (59, 2), (0x31c3, 1)], 0),
   (0, 0x4fb3630c7, 2, [(0x2b57d, 1)], 0),
   (0, 0x12189add32ef, 2, [], 1),
   (0, 0x954afda0e433d, 2, [], 1),
   (1, 54, 2, [], 1),
   (0, 0x43da6e03, 2, [(0x101d13, 1)], 0),
   (1, 119, 2, [], 1),
   (0, 0x67835fc9f9d1, 5, [(2, 4), (3, 2), (0x7b00b, 1)], 0),
   (0, 0x40b21bde3c22b, 2, [], 1),
   (1, 12, 2, [], 1),
   (1, 1, 2, [(0x1697cdd, 1), (0x61e913f, 1)], 0),
   (1, 6, 2, [(0xa63cc9, 1), (0xcfd8b5, 1)], 0),
   (0, 0x6638b02d7d6d, 2, [(0x4170e8d, 1)], 0),
   (0, 0x17f5494aa9658d, 2, [], 1),
   (1, 3, 2, [], 1),
   (0, 0xc6829d71, 2, [(607, 1), (757, 1)], 0),
   (0, 0x24167ab32ceb, 2, [], 1),
   (1, 68, 2, [], 1),
   (1, 3, 2, [(0x1a9ee1, 1), (0x239dd93, 1)], 0)]

def E702 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(1, 36, 2, [(0x3b02f, 1), (0xdd7cb, 1)], 0),
   (1, 73, 2, [(0x16afc3, 1), (0x25da59, 1)], 0),
   (0, 0x15e539c25fb, 2, [(0x1ef3631, 1)], 0),
   (1, 5, 2, [], 1),
   (0, 0x64da9dc1dcadbf, 3, [(3, 2), (19, 1), (409, 1), (0x13df, 1)], 0),
   (1, 41, 2, [], 1),
   (0, 0x2453dee3, 2, [(0x110861, 1)], 0),
   (0, 0x2134a9bb7f, 2, [], 1),
   (0, 0x3d3918f1b229, 2, [], 1),
   (1, 1, 2, [], 1),
   (0, 0xfc96f989, 2, [(0x16e2b, 1)], 0),
   (1, 3, 2, [], 1),
   (0, 0xa0b0a37f, 2, [(1291, 1), (0x20a1, 1)], 0),
   (0, 0xf9d29e2f73, 2, [], 1),
   (1, 54, 2, [], 1),
   (0, 0x20679d1fa5, 2, [(0x801e1a3, 1)], 0),
   (1, 99, 2, [], 1),
   (0, 0xbba7ab0339d, 2, [(0x9c8969f, 1)], 0),
   (1, 92, 2, [], 1),
   (1, 85, 2, [(0xb69f, 1), (0xd1e3, 1)], 0),
   (0, 0xbf0bfd1b, 2, [(0xf42b, 1)], 0),
   (1, 5, 2, [], 1),
   (0, 0x4a70f479, 2, [(317, 1), (0x4cf3, 1)], 0),
   (0, 0x94e1e8f3, 2, [], 1),
   (1, 67, 2, [], 1),
   (0, 0x156f8503, 2, [(0x2b8d3f, 1)], 0),
   (0, 0x55be140d, 2, [], 1),
   (1, 24, 2, [], 1),
   (0, 0x2ca9c7547, 2, [(193, 1), (0x1565, 1)], 0),
   (1, 22, 2, [], 1),
   (0, 0x1b3a85b39, 2, [(0x3a16729, 1)], 0),
   (1, 67, 2, [], 1),
   (0, 0x1a1cd4107d, 2, [(0x6513d, 1)], 0),
   (1, 3, 2, [], 1),
   (0, 0xf2d4743635, 2, [(0x4392d1, 1)], 0),
   (1, 6, 2, [], 1),
   (1, 7, 2, [(0x12547, 1), (0xb38e5, 1)], 0),
   (0, 0x142c95445f3, 2, [(0x3d97, 1), (0x1321f, 1)], 0),
   (1, 161, 2, [], 1),
   (0, 0x1f0cc60110aa0b, 2, [(0xce2f12d, 1)], 0),
   (1, 69, 2, [], 1),
   (1, 20, 2, [(227, 1), (2713, 1), (0x2eb1, 1)], 0),
   (0, 0x793438c7, 2, [(0xfe93, 1)], 0),
   (1, 6, 2, [], 1),
   (0, 0x10e61d45, 2, [(193, 1), (2029, 1)], 0),
   (1, 37, 2, [(3, 2)], 1),
   (1, 4, 2, [(5, 1), (41, 1), (137, 1), (0xec7b, 1)], 0),
   (0, 0x267b18482207, 3, [(3, 1), (29, 1), (0x1370b, 1)], 0),
   (1, 36, 2, [], 1),
   (0, 0x686ce80f71, 2, [(1979, 1), (2087, 1)], 0),
   (1, 38, 2, [], 1),
   (0, 0x2f778217, 2, [(0x88b9d, 1)], 0),
   (0, 0x2168598b19c83, 2, [], 1),
   (1, 12, 2, [], 1),
   (0, 0x2ead767c3, 2, [(3739, 1), (0x18103, 1)], 0),
   (0, 0x13cc9920dd72b21, 2, [], 1),
   (1, 7, 2, [], 1),
   (1, 32, 2, [(0x15fb29, 1), (0x39def5, 1)], 0),
   (1, 18, 2, [(0x1848fb, 1), (0x3327c5b, 1)], 0),
   (0, 0x486a93336db, 2, [(0xa1e391, 1)], 0),
   (0, 0x1b27f7334923, 2, [], 1),
   (1, 1, 2, [], 1),
   (0, 0x3eec76fac85, 2, [(0x2fb216f, 1)], 0),
   (0, 0x2d198396e6aa36d, 2, [], 1),
   (1, 111, 2, [], 1),
   (0, 0x284ce13275, 2, [(443, 1), (0xa5d3, 1)], 0),
   (1, 172, 2, [], 1),
   (0, 0x52ec0716586bb3, 2, [(3, 2), (7, 1), (157, 1), (0xbecf, 1)], 0),
   (1, 16, 2, [], 1),
   (0, 0x2c8a5d399ab557, 2, [(53, 1), (317, 1), (0x4045, 1)], 0),
   (1, 20, 2, [], 1),
   (0, 0x84348441c08cb, 2, [(1553, 1), (0x11d1, 1), (0x18e5, 1)], 0),
   (1, 42, 2, [], 1),
   (0, 0xdc6a159f, 3, [(397, 1), (0x1051, 1)], 0),
   (0, 0x4a40a33b9dec019, 2, [], 1),
   (1, 37, 2, [], 1),
   (0, 0x11d2aa13, 2, [(983, 1), (1601, 1)], 0),
   (0, 0x24e6241b57, 2, [], 1),
   (1, 3, 2, [], 1),
   (1, 23, 2, [(601, 1), (0x3a4575, 1)], 0),
   (0, 0xafb0c277, 2, [(0x3efe1f, 1)], 0),
   (0, 0x4a1e920a35, 2, [], 1),
   (1, 68, 2, [], 1),
   (0, 0x97473b00fdbf9, 3, [(2, 3), (1531, 1), (0x39a1, 1)], 0),
   (1, 24, 2, [], 1),
   (0, 0x477b9cb33, 2, [(0x562b7, 1)], 0),
   (1, 7, 2, [], 1),
   (0, 0xa25922f1, 2, [(0x470b7, 1)], 0),
   (1, 12, 2, [], 1),
   (0, 0x5c29cfbebf, 2, [(0x1c9831, 1)], 0),
   (0, 0x228fade787b, 2, [], 1),
   (0, 0xe8b8d7133e8cbfb, 2, [], 1),
   (1, 138, 2, [], 1),
   (0, 0x241d683dfe7, 2, [(0x109d78b, 1)], 0),
   (1, 72, 2, [], 1),
   (0, 0xb6bc4896e7, 2, [(0xcb05, 1), (0x1d429, 1)], 0),
   (1, 54, 2, [], 1),
   (0, 0x492d183d5, 2, [(149, 1), (0xc5c3, 1)], 0),
   (0, 0x2ab8453d87fb829, 2, [], 1),
   (0, 0x100519f712fe50f7, 2, [], 1),
   (1, 43, 2, [], 1),
   (0, 0x694678e7, 2, [(29, 2), (359, 1)], 0),
   (0, 0x28b8dae62146af3, 2, [], 1),
   (1, 67, 2, [], 1),
   (0, 0x6da1013b0119, 2, [(0x1693747, 1)], 0),
   (1, 60, 2, [], 1),
   (0, 0x351eece83, 2, [(0xb33a5f, 1)], 0),
   (1, 32, 2, [], 1),
   (1, 1, 2, [(0x1004bf, 1), (0x45bc8d, 1)], 0),
   (1, 1, 3, [(2, 5), (0x2479, 1), (0x7d9f, 1)], 0),
   (0, 0x16fb84c7, 2, [(941, 1), (2203, 1)], 0),
   (0, 0xd2141d753555, 2, [], 1),
   (0, 0x26d8442a6a2a858f, 2, [], 1),
   (1, 12, 2, [], 1),
   (1, 13, 2, [(0x1808501, 1), (0xcec2b01, 1)], 0),
   (0, 0x445032dc1, 2, [(2081, 1), (0x30e5, 1)], 0),
   (0, 0xa3bebbe8bbdb, 2, [], 1),
   (1, 53, 2, [], 1),
   (0, 0x1e213b11913, 2, [(0x4847, 1), (0x51cb9, 1)], 0),
   (1, 1, 2, [], 1),
   (1, 88, 2, [(1399, 1), (1801, 1), (0x1169, 1)], 0),
   (1, 67, 2, [(13, 1), (19, 1), (461, 1), (0x3f701, 1)], 0),
   (0, 0x5845c2295, 2, [(0x70d905, 1)], 0),
   (0, 0x211a28cf7f, 2, [], 1),
   (0, 0x2f0f64683b7666f3, 2, [], 1),
   (1, 23, 2, [], 1),
   (0, 0x4228c7ae96c65, 2, [(2693, 1), (0x126f7, 1)], 0),
   (1, 18, 2, [], 1),
   (1, 52, 2, [(61, 1), (181, 1), (0xfebb1, 1)], 0),
   (0, 0x1854a3949, 2, [(0x103dd7, 1)], 0),
   (1, 81, 2, [], 1),
   (0, 0x135d29fd, 2, [(197, 1), (239, 1)], 0),
   (0, 0x135d29fd1, 2, [], 1),
   (1, 1, 2, [], 1),
   (0, 0x4c43d60bd9085, 2, [(0x3517, 1), (0x5245, 1)], 0),
   (0, 0x1b980b520966a1f3, 2, [], 1),
   (1, 105, 2, [], 1),
   (0, 0x7a28eb9703, 2, [(0x3387f47, 1)], 0),
   (0, 0xf451d72e07, 2, [], 1),
   (0, 0x1e8a3ae5c0f, 2, [], 1),
   (0, 0x42ce60d6960d1, 2, [], 1),
   (1, 23, 2, [], 1),
   (0, 0x13a81a85, 2, [(0x5243, 1)], 0),
   (1, 77, 2, [(3, 1), (7, 1)], 1),
   (1, 13, 6, [(2, 1), (3, 1), (5, 1), (0x805f031, 1)], 0),
   (0, 0x76dc6ebf7, 2, [(0x1d09, 1), (0x2543, 1)], 0),
   (1, 44, 2, [], 1),
   (1, 6, 3, [(2, 6), (47, 1), (71, 1), (0x3a87, 1)], 0),
   (0, 0x6ae28c57093, 2, [(0x315b75, 1)], 0),
   (1, 69, 2, [], 1),
   (0, 0x1d30ef8f02f, 2, [(0x28d9, 1), (0xf67f1, 1)], 0),
   (0, 0x455438f3a6fb, 2, [], 1),
   (1, 14, 2, [], 1),
   (1, 33, 2, [(2207, 1), (2477, 1), (0x18df, 1)], 0),
   (1, 24, 5, [(3, 1), (23, 1), (0x54c11b3, 1)], 0),
   (1, 1, 2, [(0x371b, 1), (0xb64a3, 1)], 0),
   (1, 17, 2, [(0x66f82f, 1), (0x67cac9, 1)], 0),
   (0, 0x1b262dbea1, 2, [(0x154333, 1)], 0),
   (1, 123, 2, [], 1),
   (1, 23, 2, [(89, 1), (101, 1), (0x60553, 1)], 0),
   (1, 14, 2, [(0x6e93669, 1), (0xe07f875, 1)], 0),
   (0, 0x3efd79993, 2, [(0xadc95, 1)], 0),
   (1, 3, 2, [], 1),
   (1, 24, 2, [(43, 1), (0x1b55, 1), (0x11261, 1)], 0),
   (0, 0xeebe2ed01, 2, [(1367, 1), (0x3707, 1)], 0),
   (1, 25, 2, [], 1),
   (0, 0xda626822d9, 2, [(0x11fb, 1), (0x1cec7, 1)], 0),
   (1, 85, 2, [], 1),
   (0, 0x104ecbd292f, 2, [(0x8909, 1), (0xa98b9, 1)], 0),
   (1, 37, 2, [], 1),
   (0, 0x8033c3a9d3, 2, [(0x276b, 1), (0x4c8fd, 1)], 0),
   (1, 95, 2, [], 1),
   (0, 0x3fb600e564f, 2, [(0x1f8ef0f, 1)], 0),
   (1, 3, 2, [], 1),
   (0, 0x1a952be85f11ab, 2, [(3, 2), (227, 1), (0x2d079, 1)], 0),
   (1, 14, 2, [], 1),
   (0, 0xb43499cb35, 2, [(0x1f12eb, 1)], 0),
   (0, 0x1d90a13b56b3, 2, [], 1),
   (1, 41, 2, [], 1),
   (0, 0x56fb2090d, 2, [(0x18d843, 1)], 0),
   (1, 23, 2, [], 1),
   (1, 17, 6, [(2, 3), (7, 1), (0x29f3, 1), (0xb11f, 1)], 0),
   (0, 0x10a4659d5, 2, [(0x37fa3, 1)], 0),
   (0, 0x2148cb3ab, 2, [], 1),
   (1, 105, 2, [], 1),
   (0, 0xb6db555f, 2, [(0x3a83a07, 1)], 0),
   (0, 0x28c7289243dce7, 2, [], 1),
   (1, 91, 2, [], 1),
   (0, 0x18ccbac636a3, 2, [(0x1045aa7, 1)], 0),
   (0, 0x221980d08b203, 2, [], 1),
   (1, 90, 2, [], 1),
   (0, 0x44d813611c910d75, 2, [(7, 1), (11, 1), (83, 1), (179, 1), (3851, 1)], 0),
   (1, 49, 2, [], 1),
   (0, 0x2f5a293f3dd08c93, 2, [(0x1d06b, 1), (0x365b3, 1)], 0),
   (1, 172, 2, [], 1),
   (1, 49, 3, [(2, 3), (1471, 1), (0x794f9, 1)], 0),
   (1, 4, 2, [(0x2239, 1), (0x24f5, 1), (0x22b47, 1)], 0),
   (1, 14, 2, [(101, 1), (0xd04f, 1), (0xff71, 1)], 0),
   (0, 0x473731f474de7, 2, [(0xa7d1, 1), (0x29af5, 1)], 0),
   (1, 73, 2, [], 1),
   (0, 0x129bdee3, 2, [(0x2a347, 1)], 0),
   (0, 0xa8d7c08e205, 2, [], 1),
   (0, 0x1f403ef1ce570eb, 2, [], 1),
   (1, 7, 2, [], 1),
   (0, 0x2ad1316fdf6e3a31, 2, [(17, 1), (0x132d, 1), (0x6209, 1)], 0),
   (1, 3, 2, [], 1)]

def E802 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(0, 0x28e8b865b, 2, [(2593, 1), (0x58f1, 1)], 0),
   (1, 166, 2, [], 1),
   (0, 0x8178056773, 2, [(239, 1), (0x42b77, 1)], 0),
   (0, 0x1239c8003090f8f7, 2, [], 1),
   (1, 53, 2, [], 1),
   (0, 0x7ca0e23f836a1, 11, [(2, 5), (5, 1), (409, 1), (911, 1)], 0),
   (1, 5, 2, [], 1),
   (0, 0x12fe4b7c1, 2, [(1571, 1), (0x4207, 1)], 0),
   (0, 0x327e4d8897413, 2, [], 1),
   (1, 8, 2, [], 1),
   (0, 0x2742fad29, 2, [(397, 1), (0x14c5f, 1)], 0),
   (1, 41, 2, [], 1),
   (1, 87, 2, [(0x115b1f, 1), (0x68b11a7, 1)], 0),
   (1, 33, 2, [(73, 1), (149, 1), (0xb6a19, 1)], 0),
   (0, 0x17bcda29bd, 2, [(457, 1), (0x301d5, 1)], 0),
   (0, 0x283e29dac26a1, 2, [], 1),
   (1, 12, 2, [], 1),
   (1, 56, 5, [(2, 3), (59, 1), (0x3aef0c7, 1)], 0),
   (1, 16, 2, [(0x4273, 1), (0xc97c1, 1)], 0),
   (0, 0x15cf1cdd5, 2, [(0x30919, 1)], 0),
   (0, 0x1c9fd5e2791, 2, [], 1),
   (1, 63, 2, [], 1),
   (0, 0x52d0a57fd64375ed, 2, [(149, 1), (983, 1), (0x594b, 1)], 0),
   (1, 72, 2, [], 1),
   (0, 0x1804e1ec5e1, 6, [(2, 5), (19, 1), (2521, 1)], 0),
   (1, 68, 2, [], 1),
   (1, 23, 3, [(2, 1), (3, 1), (11, 1), (101, 1), (331, 1), (3851, 1)], 0),
   (0, 0x1b46cbff65f, 2, [(0x536a63d, 1)], 0),
   (1, 43, 2, [], 1),
   (0, 0x13258a2902b69, 2, [(2731, 1), (0x186b3, 1)], 0),
   (1, 77, 2, [], 1),
   (1, 38, 2, [(73, 1), (89, 1), (3049, 1), (0x11fb, 1)], 0),
   (0, 0x3245e6469, 2, [(3391, 1), (3917, 1)], 0),
   (1, 145, 2, [], 1),
   (0, 0x24c114363d3, 2, [(2, 1), (3, 1), (23, 1), (0x4253, 1)], 0),
   (1, 7, 2, [], 1),
   (1, 105, 2, [(17, 1), (1327, 1), (0x4d579, 1)], 0),
   (1, 60, 2, [(1709, 1), (0x2141, 1), (0x1ec07, 1)], 0),
   (0, 0x69cd6be59bd55, 2, [(0x31dc3b9, 1)], 0),
   (1, 61, 2, [], 1),
   (0, 0x48413430ad3, 2, [(439, 1), (0x23fbf, 1)], 0),
   (1, 3, 2, [], 1),
   (0, 0x3d14f4d05, 2, [(0x643ca57, 1)], 0),
   (0, 0x90979b851d7, 2, [], 1),
   (1, 6, 2, [], 1),
   (0, 0x3a5a6ce4bef86f, 2, [(7, 4), (0x27e41, 1)], 0),
   (1, 12, 2, [], 1),
   (0, 0x77e53ddc053bbb1, 3, [(2, 4), (0x12b9, 1), (0xd12d, 1)], 0),
   (1, 14, 2, [], 1),
   (0, 0x1e18865ef709, 2, [(0x117e3d5, 1)], 0),
   (0, 0xd66ebd64a0203, 2, [], 1),
   (1, 54, 2, [], 1),
   (1, 52, 2, [(277, 1), (0x26c3, 1), (0x3029, 1)], 0),
   (0, 0x5b5816edb491, 7, [(2, 4), (3, 1), (13, 1), (0x8b21, 1)], 0),
   (1, 32, 2, [], 1),
   (0, 0x5a9b9dd9, 2, [(0x4a584d, 1)], 0),
   (0, 0xb132e112e5dae55, 2, [], 1),
   (1, 63, 2, [], 1),
   (1, 85, 2, [(2, 2), (5, 1), (7, 1), (0xb03418b, 1)], 0),
   (0, 0x138b8d5b11, 2, [(0x22329d, 1)], 0),
   (1, 49, 2, [], 1),
   (1, 232, 2, [(0x2057db, 1), (0x664999, 1)], 0),
   (0, 0x256d47da6a4b, 2, [(0x53b6381, 1)], 0),
   (1, 52, 2, [], 1),
   (0, 0x1ffdbe11, 2, [(809, 1), (0x2065, 1)], 0),
   (0, 0x4e3a7ac593, 2, [], 1),
   (1, 1, 2, [], 1),
   (0, 0x1318bbf3, 2, [(0x15d31ff, 1)], 0),
   (0, 0xa193463a03, 2, [], 1),
   (1, 12, 2, [], 1),
   (0, 0xb4036ba36769, 2, [(0x3659, 1), (0x2b225, 1)], 0),
   (1, 23, 2, [], 1),
   (0, 0x5e51284d4e7, 2, [(0xf5d9989, 1)], 0),
   (1, 54, 2, [], 1),
   (1, 32, 2, [(0x1e38f, 1), (0x49181, 1)], 0),
   (0, 0xe96cca9b, 2, [(0x614dd, 1)], 0),
   (0, 0x3af2a77911145ef, 2, [], 1),
   (1, 3, 2, [], 1),
   (1, 54, 5, [(3, 3), (61, 1), (433, 1), (0x3c4df, 1)], 0),
   (0, 0x75849b729, 2, [(0x1f51, 1), (0x7105, 1)], 0),
   (1, 95, 2, [], 1),
   (0, 0x69ddf4b3, 2, [(0x3ed3b, 1)], 0),
   (0, 0x41220e0c209, 2, [], 1),
   (1, 24, 2, [], 1),
   (0, 0x6f64fb359ac2dcd, 2, [(2, 2), (5, 1), (17, 1), (37, 1), (0x2bb55, 1)], 0),
   (1, 24, 2, [], 1),
   (0, 0xf8f937439ebf, 2, [(0x1ce59, 1), (0x1cf5b, 1)], 0),
   (1, 3, 2, [], 1),
   (0, 0x1c2301db87, 2, [(0x1534d, 1), (0x389c5, 1)], 0),
   (1, 115, 2, [], 1),
   (0, 0x2d451616c86a15789, 3, [(2, 3), (7, 1), (443, 1), (0x16bd61, 1)], 0),
   (1, 12, 2, [], 1),
   (0, 0x175486f64c7adb027, 2, [(0x21e9, 1), (0xd4fdb, 1)], 0),
   (1, 32, 2, [], 1),
   (0, 0x663f7741111, 2, [(709, 1), (0x784d5, 1)], 0),
   (0, 0x2657ccb86667, 2, [], 1),
   (1, 29, 2, [], 1),
   (0, 0x11d1bf3c191, 2, [(443, 1), (0x36af, 1)], 0),
   (1, 17, 2, [], 1),
   (0, 0x5abed6af7, 2, [(71, 1), (0x123fb, 1)], 0),
   (0, 0xb8347f3d65622bd, 2, [], 1),
   (1, 130, 2, [], 1),
   (0, 0x2bd7b394d, 2, [(349, 1), (0x6a93, 1)], 0),
   (0, 0x8fdbc5404a9, 2, [], 1),
   (1, 36, 2, [], 1),
   (0, 0x160c3efb, 2, [(0x82207, 1)], 0),
   (0, 0x1181d8d9905bd, 2, [], 1),
   (1, 204, 2, [], 1),
   (0, 0x61a5db3314b, 2, [(0x1a0258b, 1)], 0),
   (1, 18, 2, [], 1),
   (0, 0x365c71e1, 2, [(73, 1), (0x2e37, 1)], 0),
   (0, 0x16c5cdfc9f7f, 2, [], 1),
   (0, 0x574f61400d816a9, 2, [], 1),
   (1, 35, 2, [], 1),
   (0, 0x21b2318e74257, 3, [(2, 1), (3, 2), (31, 1), (0x1482b, 1)], 0),
   (1, 33, 2, [], 1),
   (0, 0x2e5411e21, 2, [(379, 1), (1861, 1)], 0),
   (0, 0x450b5e9ece247, 2, [], 1),
   (1, 69, 2, [], 1),
   (1, 91, 2, [(0x8f9d35, 1), (0xa6ddf5, 1)], 0),
   (0, 0x1216feb0009, 2, [(3019, 1), (0x42dd, 1)], 0),
   (1, 18, 2, [], 1),
   (0, 0x8e3fa2f5d7, 2, [(89, 1), (0x76e0b, 1)], 0),
   (1, 23, 2, [], 1),
   (0, 0x686334e3f, 2, [(0x91880b, 1)], 0),
   (0, 0x34319a71f9, 2, [], 1),
   (1, 14, 2, [], 1),
   (0, 0xaede9d2e07d, 2, [(0xee3822d, 1)], 0),
   (0, 0x2fd0defa9622f, 2, [], 1),
   (1, 60, 2, [], 1),
   (0, 0x223a8178a61, 2, [(0x1bc8ce9, 1)], 0),
   (1, 63, 2, [], 1),
   (0, 0x14cde7fd5f25, 2, [(2, 2), (5, 1), (0x48cfd, 1)], 0),
   (1, 16, 2, [], 1),
   (1, 71, 5, [(2, 4), (3, 1), (23, 1), (1699, 1), (0x2231, 1)], 0),
   (0, 0x650bd31cf8feab, 2, [(23, 1), (0x1813, 1), (0x6193, 1)], 0),
   (1, 13, 2, [], 1),
   (0, 0x14a8c72c7ec995bd1, 3, [(2, 4), (193, 1), (2141, 1), (2729, 1)], 0),
   (1, 17, 2, [], 1),
   (0, 0xee52de0f9, 2, [(2237, 1), (0x38ff, 1)], 0),
   (0, 0x10687489d24b, 2, [], 1),
   (0, 0xf7b2e049143f76f, 2, [], 1),
   (1, 6, 2, [], 1),
   (0, 0xd26022987, 2, [(0x74925c5, 1)], 0),
   (0, 0x35e8f69d84237, 2, [], 1),
   (0, 0x1f316bb1e415012f, 2, [], 1),
   (1, 14, 2, [], 1),
   (1, 4, 2, [(0x2f09, 1), (0x28ba43, 1)], 0),
   (0, 0xfc0170e7b, 2, [(157, 1), (0x224f5, 1)], 0),
   (1, 37, 2, [], 1),
   (1, 41, 2, [(0x41bb91, 1), (0x1696d09, 1)], 0),
   (0, 0x170631fe321, 2, [(0x2303, 1), (0x438d, 1)], 0),
   (1, 53, 2, [], 1),
   (0, 0x165ef73d4b, 2, [(0x463c61, 1)], 0),
   (0, 0x218e72dbf09, 2, [], 1),
   (0, 0x144a6e9bd5fa52d, 2, [], 1),
   (1, 12, 2, [], 1),
   (0, 0x1a77edc66b5, 2, [(0x8c64d, 1), (0xc10e1, 1)], 0),
   (1, 175, 2, [], 1),
   (1, 215, 2, [(3, 3), (0x109d, 1), (0x2a0a7, 1)], 0),
   (1, 52, 2, [(0x4632fd, 1), (0x1d06635, 1)], 0),
   (0, 0x2b203a93f9, 2, [(0xfdcc619, 1)], 0),
   (1, 4, 2, [], 1),
   (1, 39, 2, [(1063, 1), (0x16af, 1), (0xc953, 1)], 0),
   (0, 0xc34223b8f29, 3, [(2, 3), (5, 1), (17, 1), (0x1e89, 1)], 0),
   (1, 7, 2, [], 1),
   (0, 0x423d7718bb, 2, [(0x9efae9, 1)], 0),
   (0, 0x6cacd76492cd, 2, [], 1),
   (1, 4, 2, [], 1),
   (0, 0x3a7ba1c00d, 2, [(3271, 1), (0x4b85, 1)], 0),
   (0, 0x2a5097e66ee7f3, 2, [], 1),
   (1, 18, 2, [], 1),
   (0, 0x367d1234d, 2, [(0x79cf3, 1)], 0),
   (0, 0xc4cc34f392853, 2, [], 1),
   (1, 37, 2, [], 1),
   (0, 0x111736cd, 2, [(53, 1), (0x100f, 1)], 0),
   (0, 0xb5b04914539, 2, [], 1),
   (0, 0x455d39265e96edd, 2, [], 1),
   (1, 13, 2, [], 1),
   (0, 0x2f134b9746f4986e3, 2, [(0x1bf91, 1), (0x5a059, 1)], 0),
   (1, 77, 2, [], 1),
   (1, 1, 2, [(0x3f0d, 1), (0x59f5, 1), (0x39be7, 1)], 0),
   (1, 17, 2, [(0xa8a963, 1), (0xac0103, 1)], 0),
   (1, 4, 2, [(31, 1), (0x4e3d, 1), (0x69f2b, 1)], 0),
   (0, 0x287e902511, 2, [(0x2cd72b, 1)], 0),
   (1, 104, 2, [], 1),
   (0, 0xa3bd9641bbe647e73, 2, [(101, 1), (0x1253, 1), (0xe90f, 1)], 0),
   (1, 23, 2, [], 1),
   (0, 0xa8a61ec190dd922f3, 2, [(41, 1), (0x18d1, 1), (0x12e27, 1)], 0),
   (1, 38, 2, [], 1),
   (1, 5, 2, [(0x730d5, 1), (0xb233f, 1)], 0),
   (0, 0x17d2a7f42b847, 2, [(739, 1), (0xc0b5, 1)], 0),
   (0, 0x17735d545ad65e5, 2, [], 1),
   (1, 6, 2, [], 1),
   (0, 0x3ab93ce18dcfc1, 7, [(2, 6), (3, 3), (0xb76fd, 1)], 0),
   (1, 33, 2, [], 1),
   (1, 38, 2, [(523, 1), (0x7f6d, 1), (0x139eb, 1)], 0),
   (0, 0xf58ed614d, 2, [(0x1086845, 1)], 0),
   (1, 83, 2, [], 1),
   (0, 0x54ca3e7eef, 2, [(239, 1), (0x665e1, 1)], 0),
   (0, 0xa9947cfddf, 2, [], 1),
   (1, 143, 2, [], 1),
   (1, 143, 2, [(13, 1), (977, 1), (0x465fc5, 1)], 0),
   (0, 0x2c55ac095b, 2, [(2399, 1), (0x27b3, 1)], 0),
   (0, 0x75c7c416659adec1, 2, [], 1),
   (1, 87, 2, [], 1),
   (0, 0x1674bf40f5, 2, [(0x5999f, 1)], 0),
   (1, 77, 2, [], 1)]

def E902 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(0, 0x270e257051e5875, 2, [(2, 2), (193, 1), (1061, 1), (1831, 1)], 0),
   (1, 161, 2, [], 1),
   (0, 0x9b837957, 2, [(0xa7466d, 1)], 0),
   (0, 0x64cfcfa3db965, 2, [], 1),
   (1, 12, 2, [], 1),
   (0, 0x6b142cad0f, 2, [(0x3ae5, 1), (0x24ddf, 1)], 0),
   (0, 0x5db1a7176d3, 2, [], 1),
   (1, 114, 2, [], 1),
   (0, 0xdd4cf5b6c4fc65d, 2, [(5, 1), (1783, 1), (0x7fa4d, 1)], 0),
   (1, 287, 2, [], 1),
   (0, 0x5f4117a3, 2, [(0xf485, 1)], 0),
   (0, 0xe4fe12380e443, 2, [], 1),
   (1, 6, 2, [], 1),
   (1, 18, 2, [(2767, 1), (3881, 1), (0x5c75, 1)], 0),
   (0, 0x183a7fad, 2, [(0xc9b51, 1)], 0),
   (0, 0xb244437db9, 2, [(0x249275, 1)], 0),
   (1, 6, 2, [], 2),
   (1, 32, 2, [(0x17071, 1), (0x5c6c9, 1)], 0),
   (0, 0x4c258c9b38531, 2, [(0x2430f71, 1)], 0),
   (1, 67, 2, [], 1),
   (1, 1, 2, [(0x20b2cb, 1), (0x596050d, 1)], 0),
   (0, 0x12f713e5d1fc658245, 2, [(53, 2), (137, 2), (0x1b41, 1)], 0),
   (1, 53, 2, [], 1),
   (1, 18, 2, [(0x18c5fab, 1), (0x4568afd, 1)], 0),
   (0, 0x11cb6376b, 2, [(0x36757, 1)], 0),
   (0, 0x11609f21e7f, 2, [], 1),
   (1, 44, 2, [], 1),
   (0, 0x565a0cb747c4b, 2, [(3, 1), (103, 1), (151, 1), (1051, 1)], 0),
   (0, 0xfc59e8691c9baad7, 2, [], 1),
   (1, 39, 2, [], 1),
   (0, 0x1335d30d2d, 2, [(0x229b1d, 1)], 0),
   (0, 0x99ae986969, 2, [], 1),
   (1, 144, 2, [], 1),
   (1, 14, 2, [(0x3a73f, 1), (0xbde29, 1)], 0),
   (1, 85, 2, [(3, 2), (5, 2), (23, 1), (0x1fd6a13, 1)], 0),
   (0, 0x18ead2e9cc3, 2, [(2957, 1), (0x4a5d, 1)], 0),
   (1, 162, 2, [], 1),
   (0, 0x1e892a7c3b95, 3, [(3, 4), (5, 1), (0x4c1b, 1)], 0),
   (1, 37, 2, [], 1),
   (0, 0x1f3be95c3, 2, [(0x47a83, 1)], 0),
   (0, 0x7dab0ce8e93, 2, [], 1),
   (1, 14, 2, [], 1),
   (0, 0x77ca77c5, 2, [(0x178a3, 1)], 0),
   (0, 0x363cc796f, 2, [(0xc5467, 1)], 0),
   (0, 0x363cc796f1, 2, [], 1),
   (1, 36, 2, [], 2),
   (0, 0x3daff9f15, 2, [(0x1c032b, 1)], 0),
   (0, 0x16e806716d236b23, 2, [], 1),
   (1, 102, 2, [], 1),
   (0, 0xac897823, 2, [(0x254e27d, 1)], 0),
   (0, 0xc21aa7277, 2, [], 1),
   (0, 0x1fc01c179373, 2, [], 1),
   (1, 87, 2, [], 1),
   (0, 0xd3a382c11, 2, [(0xc7307b1, 1)], 0),
   (1, 31, 2, [], 1),
   (0, 0xaaa6637ced, 2, [(0x285629, 1)], 0),
   (0, 0x2101d6d635c735, 2, [], 1),
   (1, 16, 2, [], 1),
   (0, 0x1d57a92590a93e5c05, 2, [(491, 1), (0x27af, 1), (0x19b2f, 1)], 0),
   (1, 6, 2, [], 1),
   (0, 0x1c6da0971a82031b9, 2, [(0x212b3, 1), (0x4692b, 1)], 0),
   (1, 49, 2, [], 1),
   (0, 0x11620a0a5f2f, 2, [(1619, 1), (0x387d, 1)], 0),
   (0, 0xa5d38fd5ccdec1a15, 2, [], 1),
   (1, 33, 2, [], 1),
   (1, 5, 2, [(3, 3), (5, 2), (1279, 1), (0xe951, 1)], 0),
   (0, 0x27947c99e3, 2, [(0x65f64e3, 1)], 0),
   (1, 60, 2, [], 1),
   (0, 0xc3c43cd5, 2, [(0xcee0d, 1)], 0),
   (0, 0x873a2dfb2ba39, 2, [], 1),
   (1, 178, 2, [], 1),
   (1, 32, 2, [(127, 1), (2207, 1), (0x1fd77, 1)], 0),
   (1, 20, 2, [(0x31397, 1), (0x7c6a3, 1)], 0),
   (0, 0x10beea3a17, 2, [(0xa74b537, 1)], 0),
   (0, 0x1ab0454c94a9, 2, [], 1),
   (1, 87, 2, [], 1),
   (0, 0x129e03f6121485, 2, [(2, 2), (5, 1), (7, 2), (13, 1), (17, 1), (1033, 1)], 0),
   (1, 7, 2, [], 1),
   (1, 32, 2, [(0x168e6b, 1), (0x85ee7b, 1)], 0),
   (0, 0x1fb7b7fff, 2, [(257, 1), (0x90c1, 1)], 0),
   (0, 0xbe4e4fffb, 2, [], 1),
   (0, 0x10c66d717ef2bb, 2, [], 1),
   (1, 5, 2, [], 1),
   (1, 183, 2, [(23, 1), (0xe053, 1), (0x6bc63, 1)], 0),
   (0, 0x1300547235a9d, 2, [(0x165d25, 1), (0x25d3dd, 1)], 0),
   (0, 0x40211d01751d1f, 2, [], 1),
   (1, 32, 2, [], 1),
   (1, 51, 2, [(3, 3), (0x2e57, 1), (0x25367, 1)], 0),
   (1, 63, 2, [(0x22edaff, 1), (0x29fa155, 1)], 0),
   (1, 52, 2, [(3, 4), (5, 1), (71, 1), (307, 1), (0x1349, 1)], 0),
   (0, 0x29277b29, 2, [(0x6f7c9, 1)], 0),
   (0, 0x389649587, 2, [], 1),
   (0, 0x154c328dc6250666f, 2, [], 1),
   (1, 119, 2, [], 1),
   (0, 0x16feff6d8919770d, 14, [(2, 2), (3, 1), (0xd5d535f, 1)], 0),
   (1, 76, 2, [], 1),
   (0, 0x1bce554705, 2, [(0xa53b, 1), (0x1325b, 1)], 0),
   (0, 0x4646efb36810d55, 2, [], 1),
   (1, 12, 2, [], 1),
   (0, 0x15fefb9f1, 2, [(0x1421, 1), (0x37f3, 1)], 0),
   (0, 0x4498bbfc4109d, 2, [], 1),
   (1, 37, 2, [], 1),
   (1, 6, 2, [(0x19d5af, 1), (0x158886d, 1)], 0),
   (0, 0xbfe97bce1, 2, [(0x9c869, 1)], 0),
   (1, 16, 2, [], 1),
   (0, 0x175293ea5ca9b, 2, [(13, 1), (983, 1), (3499, 1)], 0),
   (1, 28, 2, [], 1),
   (0, 0x26673a7a025, 2, [(1669, 1), (2203, 1)], 0),
   (0, 0x519b5c4344eb, 2, [], 1),
   (1, 3, 2, [], 1),
   (0, 0xddd49a864e7, 2, [(0xe8fd95, 1)], 0),
   (1, 102, 2, [], 1),
   (1, 7, 2, [(1213, 1), (0x91dc07b, 1)], 0),
   (1, 5, 2, [(0x56b30d, 1), (0x35cacbf, 1)], 0),
   (0, 0x9f647e441d23, 2, [(353, 1), (0x2780f, 1)], 0),
   (1, 1, 2, [], 1),
   (0, 0x3b85d64b, 2, [(0xebfd, 1)], 0),
   (0, 0xc5cf05e5be5, 2, [], 1),
   (1, 48, 2, [], 1),
   (1, 60, 2, [(2693, 1), (0x23bca35, 1)], 0),
   (0, 0x56ff69467, 2, [(769, 1), (0x2b13, 1)], 0),
   (0, 0xc3beacde7d, 2, [], 1),
   (1, 1, 2, [], 1),
   (1, 14, 3, [(2, 3), (811, 1), (1129, 1), (0x5395, 1)], 0),
   (0, 0x379fd2b25bb, 2, [(0xc1d7947, 1)], 0),
   (1, 3, 2, [], 1),
   (0, 0x43ca778fb0f, 2, [(773, 1), (0xc2fb7, 1)], 0),
   (1, 7, 2, [], 1),
   (0, 0x105d570d, 2, [(0x7d1d, 1)], 0),
   (0, 0x8b5b949d8b, 2, [(0x996059, 1)], 0),
   (1, 7, 2, [], 2),
   (0, 0x21bb7389, 2, [(0x12eff9, 1)], 0),
   (0, 0xc4f86a6b0199, 2, [], 1),
   (1, 18, 2, [], 1),
   (0, 0xa13611fe5, 2, [(401, 1), (0xcca3, 1)], 0),
   (0, 0x54de7a65a033529e21, 2, [], 1),
   (1, 60, 2, [], 1),
   (0, 0x37a63ea7aa90f, 2, [(0x10efb, 1), (0x54649, 1)], 0),
   (1, 114, 2, [], 1),
   (0, 0x24ad680189b55, 2, [(0x44b7daf, 1)], 0),
   (0, 0x59d52cef564c127d45, 2, [], 1),
   (1, 23, 2, [], 1),
   (1, 216, 2, [(89, 1), (239, 1), (0x318c581, 1)], 0),
   (0, 0x6df333ae1, 2, [(257, 1), (0x2e93, 1)], 0),
   (0, 0x1eec6688f49, 2, [], 1),
   (1, 1, 2, [], 1),
   (0, 0x711dc3af, 2, [(0xe34d, 1)], 0),
   (0, 0x30e89da3f4b84759e5, 2, [(2, 2), (13, 1)], 1),
   (1, 49, 2, [], 1),
   (1, 16, 2, [(0x29e9, 1), (0x2ce9, 1), (0xe61b, 1)], 0),
   (0, 0x37d006831fe1, 2, [(0xa608c49, 1)], 0),
   (0, 0x2b2ae5096aa807, 2, [], 1),
   (1, 121, 2, [], 1),
   (0, 0xae997977f9e3, 2, [(0x2345, 1), (0x5b92b, 1)], 0),
   (1, 7, 2, [], 1),
   (0, 0x1d58708b, 2, [(0x2790b, 1)], 0),
   (0, 0x3ab0e117, 2, [], 1),
   (1, 1, 2, [(2, 1), (43, 1)], 1),
   (1, 17, 2, [(3, 2), (5, 1), (7, 1), (11, 1), (19, 1), (1361, 1), (2851, 1)], 0),
   (1, 76, 2, [(3, 3), (151, 1), (617, 1), (0x16c49, 1)], 0),
   (1, 3, 5, [(2, 3), (13, 1), (37, 1), (0x6dc2533, 1)], 0),
   (1, 53, 2, [(149, 1), (173, 1), (619, 1), (0x111eb, 1)], 0),
   (0, 0x125adf3dbe13d82fd, 2, [(0x440ba3b, 1), (0x50ffc45, 1)], 0),
   (1, 33, 2, [], 1),
   (0, 0xd5808d6b307, 2, [(0x89b2c55, 1)], 0),
   (1, 41, 2, [], 1),
   (0, 0x1d9a5dccfd, 2, [(37, 1), (41, 1), (53, 1), (109, 1)], 0),
   (1, 16, 2, [], 1),
   (0, 0xb3859673, 2, [(659, 1), (853, 1)], 0),
   (1, 102, 2, [(5, 1), (11, 1)], 1),
   (0, 0xd4b99ee11141fd6f, 2, [(23, 1), (1279, 1), (0x2d349, 1)], 0),
   (0, 0x8d4343817575d24bb7, 2, [], 1),
   (1, 251, 2, [], 1),
   (0, 0xf7dd808b7b3b, 2, [(0x3272f, 1), (0x5b86d, 1)], 0),
   (1, 92, 2, [], 1),
   (0, 0x62016151, 2, [(0x1b3dd, 1)], 0),
   (0, 0xa4f4076c4c5554b, 2, [], 1),
   (1, 54, 2, [], 1),
   (0, 0x64025015, 2, [(1019, 1), (0x1607, 1)], 0),
   (1, 33, 2, [(3, 2), (11, 1)], 1),
   (0, 0x268a167a3bf1a01, 7, [(2, 9), (503, 1), (0x4541, 1)], 0),
   (1, 60, 2, [], 1),
   (0, 0x8c3ca320b, 2, [(0x146f33, 1)], 0),
   (0, 0x1c92b5512f981b, 2, [], 1),
   (1, 83, 2, [], 1),
   (0, 0x42626ad2e2f, 2, [(0x5d3fa3, 1)], 0),
   (1, 37, 2, [], 1),
   (0, 0x103e25a3857, 2, [(0x144b59, 1)], 0),
   (0, 0x165573c0d77b, 2, [], 1),
   (1, 48, 2, [], 1),
   (1, 4, 2, [(7, 1), (79, 1), (3313, 1), (0x15151, 1)], 0),
   (0, 0x1b251ff9, 2, [(0x25c459, 1)], 0),
   (1, 3, 2, [(101, 1), (151, 1)], 1),
   (0, 0xcea44af139, 2, [(2953, 1), (0xe16d, 1)], 0),
   (0, 0x671e7c65e031d, 2, [], 1),
   (0, 0xbb1d553562c71b1f55, 2, [], 1),
   (1, 7, 2, [], 1),
   (0, 0x7dced5463, 2, [(223, 1), (977, 1)], 0),
   (0, 0x4d086516b9e5, 2, [], 1),
   (1, 6, 2, [], 1),
   (1, 41, 2, [(3, 2), (0x28d05, 1), (0x61a6b, 1)], 0),
   (0, 0x6cb4c50e9, 2, [(0xa5a5be9, 1)], 0),
   (0, 0x3aa1d7b84a1df37, 2, [], 1),
   (1, 107, 2, [], 1),
   (0, 0x2db92d174159, 2, [(0x81917, 1), (0xde601, 1)], 0),
   (1, 41, 2, [], 1),
   (0, 0x156372c79171, 2, [(0x12382f1, 1)], 0),
   (1, 5, 2, [], 1),
   (1, 23, 2, [(317, 1), (0xb963, 1), (0x101ed, 1)], 0),
   (0, 0x3f01075169971, 2, [(17, 2), (1499, 1), (0x4067, 1)], 0),
   (1, 33, 2, [], 1),
   (1, 12, 6, [(2, 1), (3, 3), (13, 1), (0x8aa28dd, 1)], 0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_good (m : ℕ) (h1 : 2 ≤ m) (h2 : m ≤ 1000) :
    ∃ v, okF m v = true ∧ (valF m v).Prime := by
  have b2 : ∀ m, 2 ≤ m → m < 102 → ∃ v, okF m v = true ∧ (valF m v).Prime :=
    run_sound valF okF E2 2 102 [] (by simp) (by decide +kernel)
  have b102 : ∀ m, 102 ≤ m → m < 202 → ∃ v, okF m v = true ∧ (valF m v).Prime :=
    run_sound valF okF E102 102 202 [] (by simp) (by decide +kernel)
  have b202 : ∀ m, 202 ≤ m → m < 302 → ∃ v, okF m v = true ∧ (valF m v).Prime :=
    run_sound valF okF E202 202 302 [] (by simp) (by decide +kernel)
  have b302 : ∀ m, 302 ≤ m → m < 402 → ∃ v, okF m v = true ∧ (valF m v).Prime :=
    run_sound valF okF E302 302 402 [] (by simp) (by decide +kernel)
  have b402 : ∀ m, 402 ≤ m → m < 502 → ∃ v, okF m v = true ∧ (valF m v).Prime :=
    run_sound valF okF E402 402 502 [] (by simp) (by decide +kernel)
  have b502 : ∀ m, 502 ≤ m → m < 602 → ∃ v, okF m v = true ∧ (valF m v).Prime :=
    run_sound valF okF E502 502 602 [] (by simp) (by decide +kernel)
  have b602 : ∀ m, 602 ≤ m → m < 702 → ∃ v, okF m v = true ∧ (valF m v).Prime :=
    run_sound valF okF E602 602 702 [] (by simp) (by decide +kernel)
  have b702 : ∀ m, 702 ≤ m → m < 802 → ∃ v, okF m v = true ∧ (valF m v).Prime :=
    run_sound valF okF E702 702 802 [] (by simp) (by decide +kernel)
  have b802 : ∀ m, 802 ≤ m → m < 902 → ∃ v, okF m v = true ∧ (valF m v).Prime :=
    run_sound valF okF E802 802 902 [] (by simp) (by decide +kernel)
  have b902 : ∀ m, 902 ≤ m → m < 1001 → ∃ v, okF m v = true ∧ (valF m v).Prime :=
    run_sound valF okF E902 902 1001 [] (by simp) (by decide +kernel)
  by_cases h502 : m < 502
  ·
    by_cases h202 : m < 202
    ·
      by_cases h102 : m < 102
      ·
        exact b2 m (by omega) (by omega)
      ·
        exact b102 m (by omega) (by omega)
    ·
      by_cases h302 : m < 302
      ·
        exact b202 m (by omega) (by omega)
      ·
        by_cases h402 : m < 402
        ·
          exact b302 m (by omega) (by omega)
        ·
          exact b402 m (by omega) (by omega)
  ·
    by_cases h702 : m < 702
    ·
      by_cases h602 : m < 602
      ·
        exact b502 m (by omega) (by omega)
      ·
        exact b602 m (by omega) (by omega)
    ·
      by_cases h802 : m < 802
      ·
        exact b702 m (by omega) (by omega)
      ·
        by_cases h902 : m < 902
        ·
          exact b802 m (by omega) (by omega)
        ·
          exact b902 m (by omega) (by omega)

end A239936Part

open A239936Part in
theorem OMA.solution : OMA.R_oeis_a239936_R1.H1 := by
  intro n h1 h2
  obtain ⟨k, hok, hp⟩ := all_good n h1 h2
  simp only [okF, decide_eq_true_eq] at hok
  unfold valF at hp
  rw [← qtab n (by omega), ← ptab k (by omega)] at hp
  refine ⟨k, hok.1, hok.2, ?_⟩
  have hq : OMA.S_oeis_a239936.q n = (Nat.Partition.distincts n).card := by
    unfold OMA.S_oeis_a239936.q
    rw [← Set.ncard_coe_finset]
    congr 1
    ext π
    simp [Nat.Partition.distincts]
  rw [hq]
  exact hp
