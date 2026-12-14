import OMAReductions.R_oeis_a233307_R1
import Mathlib

/-! A233307 for `1 < n ≤ 1000`: a witness `0 < k < n` with `p(k)^2 + q(n-k)^2` prime.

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

namespace A233307Part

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

def valF (n k : ℕ) : ℕ := pL.getD k 0 ^ 2 + qL.getD (n - k) 0 ^ 2

def okF (n k : ℕ) : Bool := decide (0 < k ∧ k < n)

def E2 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(1, 1, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 9, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 16, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 17, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 23, 0, [], 0),
   (1, 30, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 32, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 24, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 36, 2, [(0x4d0e1dd, 1)], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 12, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 2, [(5, 6), (89, 2)], 0),
   (1, 7, 0, [], 0),
   (1, 1, 2, [(2713, 2)], 0),
   (1, 12, 0, [], 0),
   (1, 4, 2, [(0xf5c29, 1)], 0),
   (1, 6, 2, [(0x1d0dd7, 1)], 0),
   (1, 1, 2, [(953, 2)], 0),
   (1, 13, 0, [], 0),
   (1, 4, 2, [(0xe522e9, 1)], 0),
   (1, 17, 0, [], 0),
   (1, 8, 2, [(659, 1), (0x205f, 1)], 0),
   (1, 4, 2, [(0x22cfd, 1)], 0),
   (1, 16, 5, [(2, 7), (3049, 1)], 0),
   (1, 13, 2, [(0x293c5, 1)], 0),
   (1, 6, 2, [(241, 1), (0x45a3, 1)], 0),
   (1, 16, 2, [(0x2add5, 1)], 0),
   (1, 23, 0, [], 0),
   (1, 20, 2, [(0x47c71, 1)], 0),
   (1, 3, 2, [(0xc8353, 1)], 0),
   (1, 3, 2, [(0x3626b3, 1)], 0),
   (1, 17, 2, [(0x42b51, 1)], 0),
   (1, 1, 2, [(281, 2), (283, 2)], 0),
   (1, 36, 2, [(619, 1), (2083, 1)], 0),
   (1, 21, 2, [(83, 1), (0x2635, 1)], 0),
   (1, 4, 2, [(1201, 1), (0x175f9, 1)], 0),
   (0, 0x1b2f478371, 2, [(13, 3), (0x2341d, 1)], 0),
   (1, 60, 2, [], 1),
   (1, 1, 3, [(2, 10), (53, 2)], 0),
   (1, 29, 2, [(911, 1), (0x20a1, 1)], 0),
   (1, 24, 2, [(521, 1), (2521, 1)], 0),
   (1, 7, 2, [(0xea60c1, 1)], 0),
   (1, 23, 2, [(0x3dc98d, 1)], 0),
   (1, 3, 2, [(0xf9d561, 1)], 0),
   (1, 1, 2, [(0x31f2b, 2)], 0),
   (1, 7, 2, [(337, 1), (0x396b, 1)], 0)]

def E102 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(1, 7, 2, [(619, 1), (0x16af, 1)], 0),
   (1, 6, 2, [(0xcb03b, 1)], 0),
   (1, 24, 2, [(0x6fd0e5, 1)], 0),
   (1, 14, 2, [(0xd7e4ef, 1)], 0),
   (0, 0x4c6dd0b3, 2, [(1759, 1), (0x267b, 1)], 0),
   (1, 12, 2, [], 1),
   (0, 0x14f6d0c1, 2, [(617, 1), (2969, 1)], 0),
   (1, 4, 2, [], 1),
   (1, 5, 2, [(0xeb5bb, 1)], 0),
   (1, 9, 2, [(0x2bcde1, 1)], 0),
   (0, 0x37b3624fb, 2, [(223, 1), (0x38dd, 1)], 0),
   (1, 13, 2, [], 1),
   (1, 38, 2, [(0x73e8ab, 1)], 0),
   (1, 5, 2, [(3547, 1), (0xb215, 1)], 0),
   (1, 20, 2, [(0x4d0dfd, 1)], 0),
   (1, 39, 2, [(0x28332b, 1)], 0),
   (1, 4, 2, [(293, 1), (0x195b, 1)], 0),
   (1, 4, 2, [(197, 1), (0x30367, 1)], 0),
   (1, 6, 2, [(0x6a8d, 1), (0x23c6f, 1)], 0),
   (1, 4, 2, [(0xc79549, 1)], 0),
   (1, 3, 2, [(0xf76e2e1, 1)], 0),
   (1, 5, 2, [(0x12ed1, 1), (0x17041, 1)], 0),
   (0, 0x3876548b, 2, [(0x9690e17, 1)], 0),
   (1, 36, 2, [], 1),
   (1, 23, 2, [(257, 1), (0x2627, 1)], 0),
   (0, 0x3d202581, 7, [(2, 7), (1229, 1)], 0),
   (1, 13, 2, [], 1),
   (1, 13, 2, [(1733, 1), (0x7fd35, 1)], 0),
   (1, 6, 2, [(2917, 1), (0x14cc9, 1)], 0),
   (1, 4, 2, [(0x98e44b3, 1)], 0),
   (1, 23, 2, [(0x1197fd, 1)], 0),
   (0, 0x631be18f, 2, [(0x1183, 1), (0x2a9d, 1)], 0),
   (1, 11, 2, [], 1),
   (0, 0x80bdd97903, 2, [(0xab7793, 1)], 0),
   (1, 5, 2, [], 1),
   (1, 44, 2, [(383, 1), (653, 1)], 0),
   (1, 1, 2, [(2437, 2)], 0),
   (1, 12, 2, [(0xa4101af, 1)], 0),
   (1, 3, 10, [(2, 2), (3, 1), (19, 1), (41, 1), (761, 1)], 0),
   (1, 8, 2, [(0x12931, 1), (0x16741, 1)], 0),
   (0, 0x11187d1fb, 2, [(1171, 1), (1423, 1)], 0),
   (1, 6, 2, [], 1),
   (1, 13, 2, [(2, 2), (271, 1), (3541, 1)], 0),
   (1, 4, 2, [(0x2363, 1), (0x85e37, 1)], 0),
   (1, 37, 2, [(1291, 1), (0x552b, 1)], 0),
   (1, 12, 2, [(1669, 1), (0x482a7, 1)], 0),
   (0, 0x2b4b6193d7, 2, [(0x156b, 1), (0x9c97, 1)], 0),
   (1, 4, 2, [], 1),
   (0, 0x1b584ec1, 3, [(2, 6), (433, 1)], 0),
   (1, 7, 2, [], 1),
   (1, 13, 3, [(2, 3), (0xd230d, 1)], 0),
   (1, 49, 2, [(0x1600f, 1), (0x22829, 1)], 0),
   (1, 12, 2, [(0x158f04b, 1)], 0),
   (1, 61, 2, [(0x411f53, 1)], 0),
   (1, 23, 2, [(0x115f, 1), (0x8ffb7, 1)], 0),
   (0, 0x6708a0188fb, 2, [(0x421efe9, 1)], 0),
   (1, 4, 2, [], 1),
   (0, 0x64d4f5273, 2, [(0xd59eb, 1)], 0),
   (1, 23, 2, [], 1),
   (1, 13, 2, [(0x32574c1, 1)], 0),
   (1, 3, 2, [(2, 2), (3, 1), (67, 1), (0xe593, 1)], 0),
   (1, 1, 2, [(0x12cd, 2)], 0),
   (1, 14, 2, [(0x10a8f, 1), (0x21229, 1)], 0),
   (1, 33, 5, [(2, 6), (3, 1), (17, 1), (1151, 1)], 0),
   (0, 0x16d5ad91087, 2, [(0x2f09, 1), (0x3904d, 1)], 0),
   (1, 23, 2, [], 1),
   (1, 35, 2, [(0x1147, 1), (0x32ad, 1)], 0),
   (1, 4, 3, [(2, 3), (73, 1), (179, 1), (251, 1)], 0),
   (1, 5, 2, [(0x5a9d, 1), (0x7ebb, 1)], 0),
   (1, 1, 2, [(0x26ef, 2)], 0),
   (0, 0x61e9b8eb, 2, [(0x695173, 1)], 0),
   (0, 0xc3d371d7, 2, [], 1),
   (1, 42, 2, [], 1),
   (1, 48, 2, [(0x4705, 1), (0x266e3, 1)], 0),
   (0, 0x16a7dc8ba1, 2, [(0x132a49, 1)], 0),
   (1, 60, 2, [], 1),
   (1, 16, 2, [(0xdf8752b, 1)], 0),
   (0, 0x18560e829, 2, [(0x14731, 1)], 0),
   (1, 14, 2, [], 1),
   (0, 0xda212ed39, 2, [(1549, 1), (0x1d945, 1)], 0),
   (1, 5, 2, [], 1),
   (0, 0x234386ca2b3, 2, [(0x35cd865, 1)], 0),
   (1, 33, 2, [], 1),
   (1, 23, 2, [(0x3a3228d, 1)], 0),
   (1, 4, 7, [(2, 3), (3, 1), (31, 1), (0x1ecdd, 1)], 0),
   (0, 0x1563bfe7, 2, [(0xab1dff3, 1)], 0),
   (0, 0xab1dff39, 2, [], 1),
   (0, 0x8d9f739b4cf, 2, [], 1),
   (1, 12, 2, [], 1),
   (1, 67, 2, [(1583, 1), (0x1acef, 1)], 0),
   (1, 23, 2, [(0x4e8dbd1, 1)], 0),
   (0, 0x4beb3505987, 2, [(0x5f729b, 1)], 0),
   (1, 7, 2, [], 1),
   (1, 1, 2, [(373, 2), (571, 2)], 0),
   (0, 0x95199fe81f, 2, [(0xea9ba7, 1)], 0),
   (1, 134, 2, [], 1),
   (1, 52, 2, [(3217, 1), (0xa765, 1)], 0),
   (0, 0x14833ae31, 2, [(397, 1), (0x5297, 1)], 0),
   (0, 0x11752fbdff3f, 2, [], 1),
   (1, 13, 2, [], 1),
   (0, 0x2614ff45, 2, [(0x32c6a9b, 1)], 0),
   (1, 6, 2, [], 1),
   (0, 0x41b7fc0977, 2, [(1171, 1), (0x23687, 1)], 0),
   (1, 13, 2, [], 1),
   (1, 69, 2, [(0xe1a597, 1)], 0),
   (1, 7, 2, [(0x2f993, 1), (0xb4bb7, 1)], 0),
   (0, 0x47ec8f5dfd, 2, [(0x4243, 1), (0xed1f, 1)], 0),
   (1, 14, 2, [], 1),
   (0, 0x12373debeb, 2, [(0x1bef, 1), (0x51df, 1)], 0),
   (1, 33, 2, [], 1),
   (0, 0x167ad037, 2, [(0x24827, 1)], 0),
   (1, 20, 2, [], 1),
   (0, 0x5362b923, 2, [(31, 1), (0x7993, 1)], 0),
   (1, 6, 2, [], 1),
   (1, 43, 2, [(0x1271, 1), (0x2364d, 1)], 0),
   (1, 38, 2, [(1823, 1), (0x14137, 1)], 0),
   (0, 0x457efb47, 2, [(0x3dc634b, 1)], 0),
   (0, 0x8e489a34bcf, 2, [], 1),
   (1, 6, 2, [], 1),
   (0, 0x35e36ffa443, 2, [(0x2f598c5, 1)], 0),
   (1, 60, 2, [], 1),
   (0, 0x95a2aab369757, 7, [(3, 1), (397, 1), (0x14ab3, 1)], 0),
   (1, 13, 2, [], 1),
   (0, 0xff05c7bdb, 2, [(0x4a905, 1)], 0),
   (1, 4, 2, [], 1),
   (1, 6, 2, [(0x1c4827, 1), (0x1ae949f, 1)], 0),
   (0, 0x13c53df195, 2, [(659, 1), (0x1402f, 1)], 0),
   (1, 7, 2, [], 1),
   (0, 0xf90b03e1, 2, [(1193, 1), (0x20e3, 1)], 0),
   (1, 23, 2, [], 1),
   (1, 53, 2, [(0x668b3c1, 1)], 0),
   (0, 0x18fbe65403, 2, [(2693, 1), (3733, 1)], 0),
   (1, 81, 2, [], 1),
   (0, 0x5ecd6c0e06bb, 2, [(0x2c35, 1), (0x1b623, 1)], 0),
   (0, 0x1b67613c0df20f, 2, [], 1),
   (1, 6, 2, [], 1),
   (0, 0x4ab95d1e1, 2, [(0x137b, 1), (0x1eafd, 1)], 0),
   (0, 0x9572ba3c3, 2, [], 1),
   (1, 4, 2, [], 1),
   (1, 36, 2, [(0x3daf, 1), (0x58b5, 1)], 0),
   (0, 0x1a72a4b19c9, 2, [(37, 2), (2999, 1)], 0),
   (1, 7, 2, [], 1),
   (0, 0x2e5da1e9, 2, [(241, 1), (853, 1)], 0),
   (0, 0xd6710cd5b, 2, [], 1),
   (0, 0xbba2eb3afb, 2, [], 1),
   (0, 0x17745d675f7, 2, [], 1),
   (0, 0x3d33a3b9bd085, 2, [], 1),
   (1, 4, 2, [], 1),
   (1, 60, 2, [(0x1082a7d, 1)], 0),
   (0, 0xea0759b69, 2, [(0x2a6a45, 1)], 0),
   (1, 3, 2, [], 1)]

def E202 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(0, 0x1b5fcd2ebcd9, 2, [(0xec9819, 1)], 0),
   (1, 3, 2, [], 1),
   (1, 5, 2, [(0xf925, 1), (0x67e01, 1)], 0),
   (0, 0x1ccc979b6d05, 2, [(0x12ddc21, 1)], 0),
   (1, 77, 2, [], 1),
   (1, 39, 29, [(2, 4), (13, 1), (0xf214f, 1)], 0),
   (0, 0x8c75deab9, 2, [(787, 1), (1151, 1)], 0),
   (1, 30, 2, [], 1),
   (0, 0x309f2e15, 2, [(0x543eb, 1)], 0),
   (1, 18, 2, [], 1),
   (0, 0xae3a3f61, 2, [(0x51fd4b, 1)], 0),
   (0, 0x1f333e4986d81, 2, [], 1),
   (1, 17, 2, [], 1),
   (0, 0x33d81be5, 2, [(13, 1), (0x5e49, 1)], 0),
   (0, 0x4dc429d79, 2, [], 1),
   (0, 0x91cfce742f, 2, [], 1),
   (1, 18, 2, [], 1),
   (1, 71, 2, [(0x452b, 1), (0x2b073, 1)], 0),
   (0, 0x2dae95f9, 2, [(367, 1), (1249, 1)], 0),
   (1, 18, 2, [], 1),
   (0, 0x79eec3edad090f, 2, [(3, 1), (2791, 1), (0xaa95, 1)], 0),
   (1, 118, 2, [], 1),
   (1, 29, 2, [(563, 1), (2089, 1), (0xa6f1, 1)], 0),
   (1, 1, 2, [(229, 2), (1223, 2)], 0),
   (0, 0x1c0e76eb3, 2, [(0x3131e91, 1)], 0),
   (1, 105, 2, [], 1),
   (1, 36, 7, [(2, 6), (179, 1), (0x13265, 1)], 0),
   (1, 62, 3, [(2, 3), (1951, 1), (0x2813, 1)], 0),
   (1, 1, 2, [(0xb8cd, 2)], 0),
   (1, 60, 2, [(0x402a9fd, 1)], 0),
   (0, 0x1c2b7be1, 2, [(0xe15bdf, 1)], 0),
   (0, 0x14cc1a751d1, 2, [], 1),
   (1, 24, 2, [], 1),
   (1, 12, 2, [(127, 1), (503, 1), (0x5a17, 1)], 0),
   (0, 0x1aa6d99f, 2, [(0x2b033, 1)], 0),
   (1, 5, 2, [(2, 2)], 1),
   (1, 12, 2, [(0x29ec37, 1), (0x4f2a34b, 1)], 0),
   (0, 0x15aed5ad0b, 2, [(223, 1), (0x1d3f5, 1)], 0),
   (1, 24, 2, [], 1),
   (0, 0xd7e2ca36c9, 2, [(0x466807, 1)], 0),
   (0, 0x194c93b26b8e1, 2, [], 1),
   (1, 29, 2, [], 1),
   (0, 0x2b885c99cf, 2, [(71, 1), (0xde83, 1)], 0),
   (1, 50, 2, [], 1),
   (0, 0xa3f1fcc815, 2, [(0x19a9, 1), (0x59b3, 1)], 0),
   (1, 7, 2, [], 1),
   (0, 0xa2ae4a7a9, 2, [(0x4337, 1), (0x529d, 1)], 0),
   (0, 0x65acee8c9b, 2, [], 1),
   (1, 4, 2, [], 1),
   (0, 0x14677c39, 2, [(1231, 1), (0x2d43, 1)], 0),
   (0, 0xaffc8f6bb, 2, [], 1),
   (1, 3, 2, [], 1),
   (1, 6, 2, [(0x544513, 1), (0x214970f, 1)], 0),
   (0, 0x4595d799587f007, 2, [(0x1ce3f1, 1), (0x13ea5a9, 1)], 0),
   (1, 5, 2, [], 1),
   (1, 68, 2, [(0x493d, 1), (0xebfd, 1)], 0),
   (0, 0x30dbe48ece515, 2, [(0x82417f7, 1)], 0),
   (1, 12, 2, [], 1),
   (0, 0x229d9c0fdc7, 2, [(0x251bb25, 1)], 0),
   (1, 60, 2, [], 1),
   (0, 0x25d7c3541, 5, [(2, 6), (2089, 1)], 0),
   (1, 3, 2, [], 1),
   (1, 52, 2, [(23, 1), (29, 1), (0x55e23, 1)], 0),
   (1, 90, 2, [(0x16c3, 1), (0x2771b, 1)], 0),
   (0, 0x199f2dcdd5, 2, [(0x93dd53, 1)], 0),
   (1, 13, 2, [], 1),
   (0, 0x652deff79f041, 2, [(0x527a491, 1)], 0),
   (1, 3, 2, [], 1),
   (1, 1, 2, [(0x21d7, 2), (0x5f65, 2)], 0),
   (1, 5, 2, [(0x6ddb, 1), (0x91d3b, 1)], 0),
   (1, 66, 2, [(2521, 1), (0x93b15, 1)], 0),
   (0, 0x459e0dc13, 2, [(0x2db2943, 1)], 0),
   (1, 76, 2, [], 1),
   (1, 12, 2, [(83, 1), (139, 1), (0x964c1, 1)], 0),
   (0, 0x262544081cf, 2, [(0x30b87, 1), (0xe5117, 1)], 0),
   (1, 54, 2, [], 1),
   (0, 0x1ce7d59b0f5809f, 2, [(179, 1), (2089, 1), (2389, 1)], 0),
   (1, 4, 2, [], 1),
   (0, 0x4ee1b22d, 2, [(1109, 1), (0x4db1, 1)], 0),
   (0, 0x314d0f5c3, 2, [], 1),
   (1, 32, 2, [], 1),
   (0, 0x1527dfd32fb7, 2, [(0x8c0471, 1)], 0),
   (1, 105, 2, [], 1),
   (1, 63, 5, [(3, 2), (701, 1), (0x29fa1, 1)], 0),
   (1, 6, 2, [(461, 1), (491, 1), (0x11489, 1)], 0),
   (0, 0x167fea31ad2039f3, 2, [(0x72ca1b, 1), (0x8cf7773, 1)], 0),
   (1, 3, 2, [], 1),
   (1, 35, 3, [(3, 3), (29, 2), (0x1028f, 1)], 0),
   (0, 0x10bee0ff6d, 2, [(0x53f7d, 1)], 0),
   (0, 0x85f707fb681, 2, [], 1),
   (1, 3, 2, [], 1),
   (0, 0x10947c2f16b4b, 2, [(0x394e7, 1), (0x6441b, 1)], 0),
   (1, 12, 2, [], 1),
   (0, 0xe7fc3a7bf, 2, [(0x362e1f, 1)], 0),
   (0, 0x39ff0e9efd, 2, [], 1),
   (1, 45, 2, [], 1),
   (1, 44, 2, [(23, 1), (163, 1), (0xce537, 1)], 0),
   (1, 24, 11, [(2, 4), (1097, 1), (0xfc06b, 1)], 0),
   (1, 77, 5, [(2, 4), (3, 1), (13, 1), (53, 1), (0x1655, 1)], 0),
   (0, 0x46b151eb0de4b95, 2, [(0x37c8c7, 1), (0x821f4b, 1)], 0),
   (1, 14, 2, [], 1),
   (0, 0x182e506bb, 2, [(149, 1), (0x4b3b, 1)], 0),
   (0, 0xbb66ef4295, 2, [], 1),
   (0, 0x305b84b72f50bb1, 2, [], 1),
   (1, 12, 2, [], 1),
   (0, 0x4d33abc4b, 2, [(2953, 1), (0x4e53, 1)], 0),
   (1, 4, 2, [], 1),
   (0, 0x219c88b95b, 2, [(1187, 1), (0x366b, 1)], 0),
   (1, 24, 2, [], 1),
   (0, 0x54ba5635aa6ef9, 2, [(0xa475, 1), (0x14521, 1)], 0),
   (1, 35, 2, [], 1),
   (1, 1, 2, [(0x123b615, 2)], 0),
   (0, 0x330c080ad2d9, 2, [(0x1a4d, 1), (0x4b77, 1)], 0),
   (1, 23, 2, [], 1),
   (0, 0x140d51843d5f7af5, 2, [(0xb13a7b, 1), (0x13bbcb9, 1)], 0),
   (1, 29, 2, [], 1),
   (0, 0x1cf418d5f, 2, [(0xbb0e5b, 1)], 0),
   (1, 23, 2, [], 1),
   (1, 23, 2, [(17, 1), (61, 1), (0x128308f, 1)], 0),
   (0, 0x6774805ca9, 2, [(0x1349, 1), (0x1c50d, 1)], 0),
   (0, 0x26cbb022bf7, 2, [], 1),
   (1, 4, 2, [], 1),
   (0, 0x468c606b, 2, [(269, 1), (0x1c8d, 1)], 0),
   (0, 0xdc76ad4e7, 2, [], 1),
   (1, 43, 2, [], 1),
   (0, 0x5b1ff8a2f, 2, [(0x184a5d, 1)], 0),
   (1, 4, 2, [], 1),
   (0, 0x581f0147, 2, [(5, 2), (109, 1), (271, 1)], 0),
   (0, 0x4c039ec612cd, 2, [], 1),
   (0, 0x6884fa5059d9f, 2, [], 1),
   (1, 99, 2, [], 1),
   (1, 16, 5, [(2, 4), (47, 1), (0x384c1d3, 1)], 0),
   (0, 0x16e9e429, 2, [(0x1956b, 1)], 0),
   (0, 0x11c2813556a77f, 2, [], 1),
   (1, 44, 2, [], 1),
   (0, 0x2e552dfd97a941, 21, [(2, 6), (3, 3), (0x2ab1d, 1)], 0),
   (1, 5, 2, [], 1),
   (0, 0x3d0858c1f57bcd, 2, [(29, 1), (101, 1), (0x2c423, 1)], 0),
   (1, 4, 2, [], 1),
   (1, 54, 3, [(3, 2), (11, 1), (17, 2), (29, 1), (2281, 1)], 0),
   (0, 0x6079eebc3, 2, [(0x13492d, 1)], 0),
   (0, 0x1366085f0e0943, 2, [], 1),
   (1, 12, 2, [], 1),
   (0, 0xe72a8b5bc35, 2, [(0x456047, 1)], 0),
   (0, 0x3cc0cc23977d0634d, 2, [], 1),
   (1, 6, 2, [], 1),
   (1, 24, 2, [(0x27e9b, 1), (0x2850d, 1)], 0),
   (1, 121, 2, [(5, 3), (1471, 1), (0xc9cb, 1)], 0),
   (0, 0x6be2b779, 2, [(0x1183, 1), (0x41b7, 1)], 0),
   (1, 67, 2, [], 1),
   (0, 0xc484081aa57d7, 2, [(0x11d443, 1), (0x78b69b, 1)], 0),
   (0, 0x1890810354afaf, 2, [], 1),
   (1, 41, 2, [], 1),
   (0, 0xf93967c087, 2, [(0x3303ff7, 1)], 0),
   (1, 4, 2, [], 1),
   (0, 0xaa872e0386ffef1, 2, [(0x7add87, 1), (0x18661f1, 1)], 0),
   (1, 6, 2, [], 1),
   (1, 36, 3, [(2, 4), (19, 1), (0x4ed7365, 1)], 0),
   (0, 0x185ccdca72be69, 2, [(0x278647, 1), (0x109c2e9, 1)], 0),
   (1, 134, 2, [], 1),
   (0, 0x48339984cef, 2, [(0xb97547, 1)], 0),
   (1, 17, 2, [], 1),
   (1, 4, 2, [(653, 1), (0x103f, 1), (0xec5c9, 1)], 0),
   (0, 0x17e2b268b, 2, [(0x16b87d, 1)], 0),
   (1, 63, 2, [], 1),
   (1, 24, 13, [(2, 4), (5, 1), (23, 1), (0x33456b5, 1)], 0),
   (1, 7, 2, [(61, 1), (113, 1), (1627, 1), (0x3a13, 1)], 0),
   (1, 107, 2, [(0x1857131, 1), (0x76834cd, 1)], 0),
   (0, 0x109fbe83f, 2, [(0x1443f47, 1)], 0),
   (0, 0x1446d8206d7d, 2, [], 1),
   (1, 4, 2, [], 1),
   (0, 0x27653455, 2, [(613, 1), (0x1279, 1)], 0),
   (0, 0x3cf08cf37d, 2, [], 1),
   (1, 32, 2, [], 1),
   (0, 0x6ec7de494ba74d81, 3, [(2, 7), (0x119b, 1), (0x9397, 1)], 0),
   (0, 0x298af35b7c5ebd107, 2, [], 1),
   (1, 37, 2, [], 1),
   (0, 0x32c02e31, 2, [(0x10eaba1, 1)], 0),
   (0, 0x723067ee5, 2, [], 1),
   (0, 0x2ad226f95f, 2, [], 1),
   (1, 53, 2, [], 1),
   (0, 0x6d2adc686903, 2, [(0x53a7cf1, 1)], 0),
   (1, 24, 2, [], 1),
   (0, 0x5efb5dff5a5e9, 7, [(2, 3), (5, 1), (499, 1), (0x1093, 1)], 0),
   (1, 71, 2, [], 1),
   (1, 48, 5, [(2, 4), (3, 1), (0xd3b01e1, 1)], 0),
   (0, 0x5b4edfc012d3f93d, 2, [(367, 1), (2039, 1), (0x2c87, 1)], 0),
   (1, 5, 2, [], 1)]

def E302 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(0, 0x11eb7e5d6ccbb7b, 2, [(313, 1), (401, 1), (0x349c9, 1)], 0),
   (1, 3, 2, [], 1),
   (1, 41, 29, [(2, 4), (3, 2), (0x14e7, 1), (0x93e5, 1)], 0),
   (0, 0xcdeea3148d, 2, [(3673, 1), (0xba0b5, 1)], 0),
   (0, 0x4d397d27b4f, 2, [], 1),
   (1, 24, 2, [], 1),
   (0, 0x8dcd2e7d, 2, [(0xbd11935, 1)], 0),
   (0, 0x58a03d0e3, 2, [], 1),
   (1, 37, 2, [], 1),
   (0, 0x1798ee65, 2, [(443, 1), (0x298f, 1)], 0),
   (0, 0x4f4c93103533, 2, [], 1),
   (0, 0xbc55dd467e593, 2, [], 1),
   (1, 61, 2, [], 1),
   (1, 7, 2, [(0x25947b, 1), (0xff50f9, 1)], 0),
   (0, 0x373edef783cdb5, 2, [(0x14a2b, 1), (0xdb5b1, 1)], 0),
   (1, 86, 2, [], 1),
   (0, 0x1d19b69598956c089, 2, [(7, 5), (0xa795, 1), (0xbbdb, 1)], 0),
   (1, 7, 2, [], 1),
   (0, 0x3119106eb, 2, [(0x67217b, 1)], 0),
   (0, 0xca8763c897, 2, [], 1),
   (1, 36, 2, [], 1),
   (0, 0xa6e708ff1, 2, [(0xbde5df, 1)], 0),
   (0, 0x318c96abb8d, 2, [], 1),
   (0, 0x18c64b55dc69, 2, [], 1),
   (1, 38, 2, [], 1),
   (1, 3, 5, [(2, 2), (3, 2), (11, 1), (19, 1), (0x33cef33, 1)], 0),
   (0, 0x8d0cf6490066f855, 2, [(2, 2), (3, 1), (59, 1), (89, 1), (0x1d11d, 1)], 0),
   (0, 0x47a0951112344a1b2b, 2, [], 1),
   (1, 6, 2, [], 1),
   (0, 0x3def84aa368103, 2, [(23, 1), (523, 1), (0x152d7, 1)], 0),
   (0, 0x7bdf09546d0207, 2, [], 1),
   (1, 43, 2, [], 1),
   (0, 0x1b9bb111, 2, [(0x345a7, 1)], 0),
   (0, 0x1369787ff5, 2, [], 1),
   (1, 83, 2, [], 1),
   (0, 0xfed8a919075f, 2, [(5, 1), (13, 1), (17, 1), (0x3fe9, 1)], 0),
   (0, 0x9f4769afa49b7, 2, [], 1),
   (1, 14, 2, [], 1),
   (0, 0x7750d9791375, 2, [(2, 2), (3, 1), (857, 1), (2663, 1)], 0),
   (1, 71, 2, [], 1),
   (0, 0x12b10c84811d, 2, [(0x2dfc47f, 1)], 0),
   (1, 38, 2, [], 1),
   (1, 6, 2, [(113, 1), (373, 1), (3581, 1), (0x34a5, 1)], 0),
   (0, 0x57e25a02d, 2, [(1823, 1), (3631, 1)], 0),
   (0, 0xc5bd4a8655, 2, [], 1),
   (0, 0x95a803272ad4c1, 2, [], 1),
   (1, 61, 2, [], 1),
   (1, 121, 2, [(11, 1), (23, 1), (3049, 1), (0x5897, 1)], 0),
   (1, 82, 13, [(2, 5), (73, 1), (89, 1), (0x3f1c3, 1)], 0),
   (0, 0x2d4a5c3bf79, 2, [(0x1115, 1), (0xa0e35, 1)], 0),
   (1, 72, 2, [], 1),
   (0, 0x2d85dcad39, 2, [(0x21b3, 1), (0x40b7, 1)], 0),
   (1, 38, 2, [], 1),
   (0, 0x8ecebc4f01, 2, [(337, 1), (3181, 1)], 0),
   (1, 4, 2, [], 1),
   (1, 6, 2, [(11, 1), (1399, 1), (2161, 1), (0x2719, 1)], 0),
   (0, 0x17ab5e49, 2, [(181, 1), (389, 1)], 0),
   (1, 39, 13, [(2, 5), (5, 2)], 1),
   (0, 0x3b5a2705, 2, [(0xb4e1fd, 1)], 0),
   (0, 0x15dc8ab8fd0019, 2, [], 1),
   (1, 3, 2, [], 1),
   (1, 29, 3, [(2, 3), (7, 1), (101, 1), (433, 1), (0x14e73, 1)], 0),
   (1, 41, 2, [(0x4633, 1), (0x23167, 1), (0x2e219, 1)], 0),
   (0, 0x1f76cff3, 2, [(0x5176f, 1)], 0),
   (0, 0x20da1e85f, 2, [(0x4ae85, 1)], 0),
   (0, 0x1026a3af5e1798cb5, 2, [], 2),
   (1, 4, 2, [], 1),
   (0, 0x291840f0a488d, 2, [(0xff65, 1), (0x4a131, 1)], 0),
   (1, 32, 2, [], 1),
   (0, 0xafdcdfb3, 2, [(1447, 1), (3967, 1)], 0),
   (0, 0x1479f6fd54d9f, 2, [], 1),
   (0, 0x42de4a934917b3d, 2, [], 1),
   (1, 48, 2, [], 1),
   (0, 0x35b1f35f, 2, [(983, 1), (0x1619, 1)], 0),
   (0, 0x21ad6c344571, 2, [], 1),
   (0, 0x693df22359013, 2, [], 1),
   (1, 18, 2, [], 1),
   (0, 0x75766b9797, 2, [(0x2a105ad, 1)], 0),
   (0, 0xeaecd72f2f, 2, [], 1),
   (0, 0x1606342c6c69, 2, [], 1),
   (1, 73, 2, [], 1),
   (0, 0x4425e76b, 2, [(89, 1), (0x1bd9, 1)], 0),
   (0, 0x289de75151dc1, 2, [], 1),
   (1, 51, 2, [], 1),
   (0, 0x877d80ec1dfdb, 2, [(0x14813, 1), (0x58009, 1)], 0),
   (1, 67, 2, [], 1),
   (0, 0x15ccc6a83e9, 2, [(0x7d7fb33, 1)], 0),
   (1, 33, 2, [], 1),
   (1, 23, 7, [(2, 4), (3, 1), (1171, 1), (0x5489bf, 1)], 0),
   (0, 0x923adf633, 2, [(0x3ce9f, 1)], 0),
   (0, 0x1a0d0cfb4c5e33013, 2, [], 1),
   (1, 29, 2, [], 1),
   (0, 0x12602d2a7c7, 2, [(0xd5727c7, 1)], 0),
   (0, 0x2ecaa7028f9db3, 2, [], 1),
   (1, 6, 2, [], 1),
   (1, 1, 2, [(1019, 2), (0x7dcb, 2)], 0),
   (1, 52, 2, [(397, 1), (0x1d9f, 1), (0x1b385, 1)], 0),
   (0, 0x77b9d929590d, 2, [(0xd91b, 1), (0x39d93, 1)], 0),
   (1, 5, 2, [], 1),
   (0, 0x18953c3d8f4656cef, 2, [(1669, 1), (0x2975, 1), (0x3ed7, 1)], 0),
   (1, 49, 2, [], 1),
   (0, 0x68143b2f3, 2, [(0x326d7, 1)], 0),
   (0, 0xa920e02caf, 2, [], 1),
   (1, 51, 2, [], 1),
   (0, 0x50e23a4b7765, 2, [(0x6d104cb, 1)], 0),
   (1, 6, 2, [], 1),
   (0, 0x2481fefcb4cbf7, 2, [(19, 1), (59, 1), (0xa80e5, 1)], 0),
   (0, 0x12a9633374faf2b645, 2, [], 1),
   (1, 6, 2, [], 1),
   (1, 77, 2, [(0x8fa00d3, 1), (0xc060cd9, 1)], 0),
   (1, 61, 13, [(2, 10), (193, 1), (1871, 1), (3947, 1)], 0),
   (0, 0x49e9b165, 2, [(683, 1), (839, 1)], 0),
   (1, 16, 5, [(2, 4), (61, 1)], 1),
   (0, 0x8701fc19f8a3, 2, [(0xf14f51, 1)], 0),
   (1, 49, 2, [], 1),
   (1, 48, 2, [(7, 1), (47, 1), (53, 1), (1087, 1), (0x59ed, 1)], 0),
   (0, 0x179a2cf35a84f, 2, [(5, 1), (37, 1), (0x3be03, 1)], 0),
   (1, 29, 2, [], 1),
   (1, 123, 2, [(5, 1), (37, 1), (263, 1), (0x21fb3, 1)], 0),
   (0, 0x1fb417154f, 2, [(0x10a425, 1)], 0),
   (0, 0x21c67d1cfd9e0b3, 2, [], 1),
   (1, 11, 2, [], 1),
   (1, 38, 7, [(2, 6), (5, 2), (73, 1), (1087, 1), (0x1505, 1)], 0),
   (0, 0xe36ce05be0f, 2, [(0x254f, 1), (0x45ddb, 1)], 0),
   (0, 0x2677b16eea6af831, 2, [], 1),
   (1, 4, 2, [], 1),
   (0, 0x22fa4b7978e051c1d, 2, [(0x12fe5, 1), (0x22ca5, 1)], 0),
   (1, 35, 2, [], 1),
   (0, 0x5ccd9df7, 2, [(1733, 1), (0x1aff, 1)], 0),
   (0, 0x8222890c7f99f29, 2, [], 1),
   (1, 44, 2, [], 1),
   (0, 0xb6a03e96cf42b118ad, 2, [(0x19b907, 1), (0x554a2f5, 1)], 0),
   (1, 5, 2, [], 1),
   (0, 0x3067372ea16d80989, 7, [(3, 2), (5, 2), (3169, 1), (0x327b, 1)], 0),
   (1, 77, 2, [], 1),
   (1, 1, 2, [(0x5fd11b, 2)], 0),
   (0, 0x6ddec29023, 2, [(0x188f, 1), (0x3983, 1)], 0),
   (1, 36, 2, [], 1),
   (0, 0x435e15b53dd, 2, [(2, 2), (11, 1), (0x1589f, 1)], 0),
   (0, 0x131098bd27497a7f5, 2, [], 1),
   (1, 49, 2, [], 1),
   (0, 0x569adbe3db020f, 2, [(0x3d79, 1), (0x2f34d, 1)], 0),
   (1, 5, 2, [], 1),
   (1, 29, 5, [(5, 4), (179, 1), (0x1798d23, 1)], 0),
   (0, 0x1355f09b, 2, [(2281, 1), (0x1edd, 1)], 0),
   (0, 0x780686305, 2, [(0x9433d, 1)], 0),
   (0, 0x784289736829, 2, [], 1),
   (1, 5, 2, [], 2),
   (1, 36, 2, [(2, 2), (199, 1), (0x3e11, 1), (0x19009, 1)], 0),
   (0, 0x529f6699, 2, [(0x11179, 1)], 0),
   (0, 0x1efbc6797, 2, [], 1),
   (0, 0x1fd582b9bea7, 2, [(0xbeb0cd7, 1)], 0),
   (1, 4, 2, [], 2),
   (0, 0xf6674ab9, 2, [(0x4cf91, 1)], 0),
   (0, 0x1b6e7fd1989, 2, [], 1),
   (1, 39, 2, [], 1),
   (0, 0x4347bd4f5ff091, 31, [(2, 4), (3, 3), (7, 1), (0x15a4b, 1)], 0),
   (1, 127, 2, [], 1),
   (0, 0xa661d3da6dd, 2, [(811, 1), (0x276d, 1)], 0),
   (0, 0x526f3c0c9aa42bf, 2, [], 1),
   (1, 24, 2, [], 1),
   (0, 0xc86f9f2baf, 2, [(419, 1), (0x55ebb, 1)], 0),
   (1, 51, 2, [], 1),
   (0, 0x36a3fe71, 2, [(0x2e035d, 1)], 0),
   (0, 0xd81e98cdd6af, 2, [], 1),
   (1, 30, 2, [], 1),
   (1, 37, 2, [(887, 1), (0x6c67, 1), (0x4eaa5, 1)], 0),
   (0, 0x5a072a1a1, 2, [(0xb2247, 1)], 0),
   (1, 114, 2, [], 1),
   (0, 0x37bb08474f8cc10777, 2, [(101, 2), (151, 1), (0x24ac9, 1)], 0),
   (1, 4, 2, [], 1),
   (1, 4, 2, [(5, 1), (11, 1), (1427, 1), (0x502308b, 1)], 0),
   (1, 123, 2, [(0x12b83e7, 1), (0x771cc67, 1)], 0),
   (1, 20, 2, [(211, 1), (1123, 1), (2333, 1), (0x2d07, 1)], 0),
   (0, 0x11ce95efddc95cd, 2, [(0x35e27d, 1), (0xa4120cf, 1)], 0),
   (0, 0x2bd264fc4bcd8a67f, 2, [], 1),
   (1, 38, 2, [], 1),
   (0, 0x87e394ad, 2, [(0x9d969, 1)], 0),
   (0, 0x1db9c885d9, 2, [], 1),
   (1, 16, 10, [(2, 4), (3, 1)], 1),
   (0, 0x3cb5a65323d, 2, [(0xacf48a9, 1)], 0),
   (0, 0x37fda75e3e3fc79b, 2, [], 1),
   (1, 23, 2, [], 1),
   (1, 152, 2, [(0x25cf, 1), (0xf517, 1), (0x851d7, 1)], 0),
   (0, 0x1ed36e9c7e8b42af, 5, [(2, 1), (2423, 1), (0x920ad, 1)], 0),
   (1, 18, 2, [], 1),
   (1, 18, 2, [(0x142dcb, 1), (0x2e94ad, 1)], 0),
   (0, 0x1a2822925, 2, [(2011, 1), (0x1b47, 1)], 0),
   (0, 0x38d9931375cd, 2, [(2, 2), (5, 1), (19, 1), (23, 2), (83, 1)], 0),
   (0, 0x71b32626eb9b, 2, [], 1),
   (1, 4, 2, [], 2),
   (0, 0x2bed481fd1, 2, [(0x14d13f, 1)], 0),
   (0, 0x1d091f92d1d6db5, 2, [], 1),
   (1, 56, 2, [], 1),
   (0, 0xfdce01bbb, 2, [(0x39b26d, 1)], 0),
   (0, 0x3589745d9721, 2, [], 1),
   (1, 44, 2, [], 1),
   (0, 0x2150b10381b, 2, [(0x26198a1, 1)], 0),
   (0, 0xd45c9835b7395a9dd, 2, [], 1),
   (1, 35, 2, [], 1),
   (1, 39, 17, [(2, 5), (3, 4), (67, 1), (443, 1), (0x96c1, 1)], 0),
   (1, 37, 2, [(283, 1), (397, 1), (0x3cb5, 1), (0x585b, 1)], 0),
   (0, 0x6cc3e881, 3, [(3, 5), (17, 2)], 0),
   (0, 0x306f3d8973, 2, [], 1),
   (0, 0x5e3257cdb087b, 2, [], 1),
   (0, 0xeadfa2f2bdd4b4167, 2, [], 1),
   (0, 0xc62cb17cd02b77f2ee81, 2, [], 1),
   (1, 2, 2, [], 1),
   (0, 0xf70e90fb, 2, [(0x500f17, 1)], 0),
   (0, 0x5a6b00b7d4af8d, 2, [], 1),
   (1, 168, 2, [], 1),
   (0, 0x907f3a11, 2, [(31, 2), (457, 1)], 0),
   (0, 0x16b82500fac45, 2, [], 1),
   (0, 0x18f32512fd62c9e2b, 2, [], 1),
   (1, 33, 2, [], 1),
   (0, 0x4252d1d776f95db, 2, [(0x2d8ccb, 1), (0x6fbcf75, 1)], 0),
   (0, 0x3a08779c881a31fb, 2, [], 1),
   (1, 33, 2, [], 1),
   (1, 1, 2, [(0xe280c5, 2)], 0),
   (0, 0x3b304811, 2, [(0x970d, 1)], 0),
   (1, 48, 6, [(2, 2), (7, 1), (73, 1)], 1),
   (1, 63, 2, [(5, 2), (17, 1), (23, 1), (53, 1), (0x835f49, 1)], 0),
   (0, 0x759462e9, 2, [(1091, 1), (2659, 1)], 0),
   (0, 0x8446ef463, 2, [], 1),
   (0, 0xca0acf2c1, 2, [(0x12b689, 1)], 0),
   (0, 0x5eb5111ca79, 2, [], 1),
   (1, 29, 2, [], 2)]

def E402 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(1, 13, 2, [(0x4f7a1, 1), (0x54dfaf9, 1)], 0),
   (1, 33, 11, [(2, 6), (19, 1), (71, 1), (0x3a27, 1), (0x546b, 1)], 0),
   (0, 0xc80881b67, 2, [(661, 1), (0x341b, 1)], 0),
   (0, 0x7d05511207, 2, [], 1),
   (0, 0x2ee1fe66c2b, 2, [], 1),
   (0, 0x35e91ee96a1f23, 2, [], 1),
   (1, 36, 2, [], 1),
   (1, 36, 2, [(19, 2), (569, 1), (0x1615, 1), (0x21e6f, 1)], 0),
   (0, 0x431e195e7, 2, [(853, 1), (2161, 1)], 0),
   (0, 0x192b49836b, 2, [], 1),
   (0, 0x2c8028d9fb0ef, 2, [], 1),
   (1, 5, 2, [], 1),
   (0, 0x18529e4f90799, 2, [(0x1ddb, 1), (0x8959f, 1)], 0),
   (1, 24, 2, [], 1),
   (1, 5, 2, [(0x8a0c01, 1), (0xa0c55b, 1)], 0),
   (0, 0x3b9a9fb368fd, 2, [(0x19730b3, 1)], 0),
   (1, 72, 2, [], 1),
   (0, 0x2866b41efc255ad2a205, 2, [(11, 1), (31, 1), (109, 1), (0x268d3a1, 1)], 0),
   (1, 23, 2, [], 1),
   (0, 0x58e731f5, 2, [(0xda05, 1)], 0),
   (0, 0x77794b75a1ccd1, 2, [], 1),
   (0, 0x2ccd7c4c1cacce7, 2, [], 1),
   (1, 29, 2, [], 1),
   (1, 13, 2, [(967, 1), (0x3fc31, 1), (0xaf4ea3, 1)], 0),
   (0, 0xbd080e6902a6571b, 2, [(3, 1), (0x7771, 1), (0xb443, 1)], 0),
   (1, 7, 2, [], 1),
   (0, 0x8b62cd6f, 2, [(0x7be60bf, 1)], 0),
   (0, 0x13af4d968db68f, 2, [], 1),
   (1, 13, 2, [], 1),
   (0, 0x639b062b1, 2, [(0x194bf15, 1)], 0),
   (0, 0x25061782f1aa81, 2, [], 1),
   (1, 69, 2, [], 1),
   (1, 32, 2, [(0x304ff, 1), (0x286e77f, 1)], 0),
   (0, 0xb9e6aec05c1a1f904c7, 2, [(3191, 1), (0x502febf, 1)], 0),
   (1, 60, 2, [], 1),
   (0, 0x29e28245, 2, [(0xb2b55f, 1)], 0),
   (0, 0x5e3da51b5, 2, [], 1),
   (0, 0x9a302b99e7ab9, 2, [], 1),
   (1, 32, 2, [], 1),
   (0, 0x161461a9, 2, [(0x2c28c35, 1)], 0),
   (1, 6, 2, [(0x41f33, 1)], 1),
   (0, 0xa48a655f1, 2, [(0xf0c91, 1)], 0),
   (0, 0x10c432305dcb7, 2, [], 1),
   (0, 0x613795680a94f9c94709, 2, [], 1),
   (1, 23, 2, [], 1),
   (0, 0x5601f101, 2, [(0x5601f1, 1)], 0),
   (1, 35, 2, [(0x175d, 1)], 1),
   (0, 0x28371b815, 2, [(0xab95cab, 1)], 0),
   (1, 49, 2, [(19, 1), (23, 1)], 1),
   (1, 95, 5, [(5, 1), (7, 2), (683, 1), (0x8f988b, 1)], 0),
   (0, 0x65973185a175c99, 5, [(2, 3), (11, 1), (19, 1), (97, 1), (0x13af, 1)], 0),
   (0, 0x1473e25e513380a657b, 2, [], 1),
   (1, 12, 2, [], 1),
   (1, 4, 2, [(0x3d0d, 1), (0x63c1, 1), (0xf739d, 1)], 0),
   (0, 0x1a1acd22fabdf9d, 2, [(7, 1), (11, 1), (101, 1), (0x21f7d, 1)], 0),
   (0, 0x12c5920f856ff497b403, 2, [], 1),
   (1, 17, 2, [], 1),
   (0, 0xacaeacf9, 2, [(0x47c39b, 1)], 0),
   (1, 33, 2, [(3, 3), (7, 1), (59, 1)], 1),
   (0, 0x971894373d, 2, [(1291, 1), (0x1f4b, 1)], 0),
   (0, 0x11bb51d9a234a8851, 2, [], 1),
   (1, 7, 2, [], 1),
   (1, 43, 2, [(0x29d9b27, 1), (0xb2ac647, 1)], 0),
   (0, 0x10a04fd879, 2, [(0x1a7b, 1), (0x9bdd, 1)], 0),
   (0, 0xdf382ebcb0d40f, 2, [], 1),
   (1, 7, 2, [], 1),
   (0, 0x1183aff9520769, 11, [(2, 3), (5, 1), (17, 1), (23, 1), (0x2fe7, 1)], 0),
   (0, 0x45a0537913ceea587311c3, 2, [], 1),
   (1, 13, 2, [], 1),
   (1, 166, 2, [(137, 1), (263, 1), (3221, 1), (3527, 1)], 0),
   (0, 0x158dd795, 2, [(0x8eaf, 1)], 0),
   (0, 0x65892adca22c3, 2, [], 1),
   (1, 29, 2, [], 1),
   (0, 0x7e1182aff, 2, [(0x27b713, 1)], 0),
   (0, 0x5e8d2203f5, 2, [], 1),
   (0, 0x2a9fdc2c572f0e8b, 2, [], 1),
   (1, 20, 2, [], 1),
   (0, 0x37bac9663, 2, [(0x9408bb, 1)], 0),
   (0, 0x1ce1aedf35f, 2, [(89, 1), (347, 1), (2129, 1)], 0),
   (0, 0x2e5e80938d779bee8111f, 2, [], 2),
   (1, 10, 2, [], 1),
   (0, 0x2629c5ab7, 2, [(11, 2), (0x5d95, 1)], 0),
   (0, 0xf177d793dd9411, 2, [], 1),
   (1, 4, 2, [], 1),
   (0, 0x522a77045ee961, 3, [(2, 5), (5, 2), (0x87443, 1)], 0),
   (1, 29, 2, [], 1),
   (0, 0x100c49ac29cfdd1, 2, [(0x1e961f, 1), (0x2db99ed, 1)], 0),
   (0, 0xc3357828349a7704a1, 2, [], 1),
   (1, 52, 2, [], 1),
   (0, 0x1dbd1480cf1dbe1, 2, [(0x5e8b, 1), (0x2965f, 1)], 0),
   (1, 39, 2, [], 1),
   (1, 7, 11, [(2, 5), (7, 1), (0x98fb, 1), (0x746a11, 1)], 0),
   (0, 0x719369365bdd33f863, 2, [(11, 1), (491, 1), (0x1b3714b, 1)], 0),
   (0, 0xaa5d1dd189cbcdf4949, 2, [], 1),
   (1, 13, 2, [], 1),
   (0, 0x32013d86f058abeaf95a51, 2, [(277, 1), (389, 1), (0x11d1, 1), (0x223d9, 1)], 0),
   (1, 4, 2, [], 1),
   (0, 0x33115c27, 3, [(3, 5), (0x3cf1, 1)], 0),
   (1, 35, 5, [(2, 3), (13, 1), (419, 1)], 1),
   (0, 0x168a93b3278b, 3, [(2, 1), (3, 1), (17, 1), (83, 1), (727, 1)], 0),
   (1, 37, 2, [], 1),
   (0, 0x27aae9d9eda0d6cb1, 11, [(2, 4), (7, 2), (13, 1), (0x187943, 1)], 0),
   (1, 23, 2, [], 1),
   (0, 0xfc1bd9961, 2, [(0x18fd, 1), (0x4bf7, 1)], 0),
   (1, 12, 2, [(2027, 1)], 1),
   (1, 6, 19, [(2, 3), (5, 1), (11, 1), (13, 1), (17, 1), (257, 1), (0x4360db, 1)], 0),
   (0, 0x17ea196df, 2, [(293, 1), (419, 1)], 0),
   (0, 0x1ed3c4c7b77, 2, [], 1),
   (0, 0xb8f69cae4cb, 2, [], 1),
   (1, 83, 2, [], 1),
   (0, 0x1426baf71c5a5465, 2, [(127, 1), (853, 1), (0x1a957, 1)], 0),
   (1, 29, 2, [], 1),
   (0, 0xa2b3d0a2f8c955d, 2, [(7, 1), (11, 1), (281, 1), (0x1ef29, 1)], 0),
   (1, 35, 2, [], 1),
   (1, 44, 2, [(0xef0e9, 1), (0x199e155, 1)], 0),
   (1, 99, 2, [(223, 1), (0xfe95, 1), (0x16a015, 1)], 0),
   (1, 3, 2, [(0x57b5759, 1), (0xa4f6db9, 1)], 0),
   (0, 0x6d7dae820ab, 2, [(0x101c84b, 1)], 0),
   (0, 0x685bca53f22fd, 2, [], 1),
   (0, 0x421c5414bd6ed77b9d, 2, [], 1),
   (1, 7, 2, [], 1),
   (1, 67, 2, [(199, 1), (0x4e793, 1), (0xfce54b, 1)], 0),
   (0, 0x1daf4e01, 2, [(0x1a62f, 1)], 0),
   (0, 0x9bd859855, 2, [], 1),
   (0, 0x42fca100305fd2c171, 2, [], 1),
   (1, 49, 2, [], 1),
   (0, 0x139d613bfd4f, 2, [(1367, 1), (0x13c7f, 1)], 0),
   (0, 0xb00af0211094f6330fb, 2, [], 1),
   (1, 39, 2, [], 1),
   (0, 0x203c0466425, 2, [(1049, 1), (3259, 1)], 0),
   (0, 0x101e02332129, 2, [], 1),
   (0, 0x386907b2f40f9, 2, [], 1),
   (0, 0x6ca6ac0839fd09875, 2, [], 1),
   (1, 67, 2, [], 1),
   (0, 0x2a909bfb7, 2, [(0x6f309cb, 1)], 0),
   (0, 0x3e623cd7b0854a701, 2, [], 1),
   (1, 4, 2, [], 1),
   (1, 1, 3, [(2, 28), (1447, 2)], 0),
   (0, 0x12c9e72bf7b, 5, [(3, 5), (0x111a3, 1)], 0),
   (0, 0x4236be1a7, 2, [(0x2502d, 1)], 0),
   (0, 0xead1e36e01f3, 2, [], 1),
   (1, 5, 2, [], 2),
   (1, 1, 2, [(0x2884a63, 2)], 0),
   (1, 48, 2, [(0x92609, 1), (0x44ad2b5, 1)], 0),
   (0, 0x25b5109b3a925, 2, [(2539, 1), (0x7e3cb, 1)], 0),
   (1, 68, 2, [], 1),
   (0, 0x82a0ac0b, 2, [(193, 1), (0xa6c1, 1)], 0),
   (1, 4, 2, [(107, 1), (1187, 1)], 1),
   (0, 0xfd785094b8cd4614d, 2, [(0x21c1, 1), (0x756175, 1)], 0),
   (1, 69, 2, [], 1),
   (0, 0xa0a8b09ab059d2d1, 5, [(2, 4), (7, 1), (2693, 1), (0xb569, 1)], 0),
   (1, 5, 2, [], 1),
   (1, 5, 2, [(0x413b, 1), (0x80f5, 1), (0x4d92f, 1)], 0),
   (1, 63, 2, [(109, 1), (0x29c9e1, 1), (0x33ca3d, 1)], 0),
   (1, 99, 2, [(67, 1), (0x1947d, 1), (0x180bfc9, 1)], 0),
   (0, 0x402ad34aab33, 2, [(1999, 1), (0x20fb, 1)], 0),
   (0, 0x540b490b7068cad7a25903, 2, [], 1),
   (1, 46, 2, [], 1),
   (0, 0x196bc521, 2, [(0xcb5e29, 1)], 0),
   (1, 24, 2, [(0x1021, 1), (0x1c33, 1)], 1),
   (1, 1, 2, [(0x4280c7d, 2)], 0),
   (0, 0x834608c646c0763f7b, 2, [(101, 1), (1747, 1), (0x70d21, 1)], 0),
   (0, 0xb586d8222dd62383c817, 2, [], 1),
   (1, 7, 2, [], 1),
   (0, 0x1125d68d, 2, [(0x1584d1, 1)], 0),
   (0, 0x10bef385b3, 2, [], 1),
   (0, 0x217de70b67, 2, [], 1),
   (0, 0x42fbce16cf, 2, [], 1),
   (0, 0x15f90db8a76327, 2, [], 1),
   (0, 0x83d65253ec52eb, 2, [], 1),
   (1, 253, 2, [], 1),
   (0, 0x3bbbb0849, 2, [(0x22ad7, 1)], 0),
   (0, 0xb3b107694dc7127df, 2, [], 1),
   (1, 14, 2, [], 1),
   (0, 0x3a5ce5ab2750d1, 2, [(43, 1), (173, 1), (0x1b0d7, 1)], 0),
   (1, 41, 2, [], 1),
   (0, 0x96b81273, 2, [(241, 1), (0x1795, 1)], 0),
   (0, 0x1abe8470ccd, 2, [(2, 2), (647, 1), (673, 1)], 0),
   (1, 155, 2, [], 2),
   (1, 144, 2, [(0x3ea827, 1), (0x5e8d27d, 1)], 0),
   (0, 0x8a21f1f1b, 2, [(0x12217f, 1)], 0),
   (0, 0x6799757545, 2, [], 1),
   (0, 0x4172d5514647cab, 2, [], 1),
   (1, 33, 2, [], 1),
   (0, 0x481dd805, 2, [(0x101ed, 1)], 0),
   (1, 7, 2, [(599, 1), (1303, 1)], 1),
   (0, 0x83a5dff4d, 2, [(0x302541d, 1)], 0),
   (1, 13, 2, [(2, 2), (3, 1), (541, 1)], 1),
   (1, 24, 2, [(571, 1), (1097, 1), (0x44f3b, 1), (0x467b9, 1)], 0),
   (0, 0x73f540eb19be39, 2, [(0xd34b, 1), (0xb2271, 1)], 0),
   (1, 3, 2, [], 1),
   (1, 18, 3, [(2, 8), (5, 2), (0x414d7, 1), (0x11b469, 1)], 0),
   (0, 0x26acd4e7, 2, [(0x3ee99, 1)], 0),
   (0, 0x66bb158599, 2, [], 1),
   (0, 0x181f17f7b1d2b95453, 2, [], 1),
   (1, 193, 2, [], 1),
   (0, 0x128d6333de878ec475, 2, [(211, 1), (797, 1), (0x650ff, 1)], 0),
   (1, 37, 2, [], 1),
   (0, 0xd1cd20759a0e3, 6, [(2, 1), (7, 1), (53, 1), (73, 1), (1567, 1)], 0),
   (1, 99, 2, [], 1),
   (0, 0x1e1d38bd, 2, [(0x33a73, 1)], 0),
   (0, 0xc64b4ce945a578eb, 2, [(3, 1), (5, 1)], 1),
   (0, 0x4a5c3cd77a1e0d583, 2, [], 1),
   (1, 13, 2, [], 1),
   (0, 0x2a5f1dd5, 2, [(73, 1), (1171, 1)], 0),
   (1, 24, 11, [(2, 8), (5, 2), (383, 1)], 1),
   (0, 0x12b7c1339, 2, [(0x1c85b8b, 1)], 0),
   (0, 0x85f2a3cbd623fdd3, 2, [], 1),
   (1, 24, 2, [], 1),
   (0, 0x3b801aeb9, 2, [(0xb12e9, 1)], 0),
   (0, 0xfe352e034cf6b, 2, [], 1),
   (0, 0x850fd615ba49203, 2, [], 1),
   (1, 249, 2, [], 1),
   (1, 13, 2, [(631, 1), (3767, 1), (0x155f, 1), (0xddf5, 1)], 0),
   (0, 0x14df5ca11, 2, [(127, 1), (139, 1), (239, 1)], 0),
   (1, 60, 11, [(2, 3), (3, 1), (7, 1), (67, 1)], 1),
   (0, 0x39ce5d9407, 2, [(1433, 1), (2311, 1)], 0),
   (1, 69, 2, [(11, 1), (19, 1)], 1),
   (0, 0x69d1a5fb7, 2, [(0x6cc7, 1), (0x9941, 1)], 0),
   (0, 0x27ae9e3e4b, 2, [], 1),
   (1, 67, 3, [(2, 4), (31, 1)], 1),
   (0, 0x14a07f9bea0aec193a079b, 2, [(0x5e58d7, 1), (0x3391963, 1)], 0),
   (1, 3, 2, [], 1),
   (0, 0x3145e0c2624f98745, 2, [(7, 2), (0x7d3f, 1), (0xc895, 1)], 0),
   (0, 0x24f46891c9bbb2573d, 2, [], 1),
   (1, 5, 2, [], 1),
   (0, 0xc71eef88d, 2, [(0x401c5, 1)], 0),
   (0, 0x634ee84cdb52547, 2, [(0x10b3757, 1), (0x6815aa1, 1)], 0),
   (1, 7, 2, [], 2),
   (0, 0x35d8919d, 2, [(0x93091, 1)], 0),
   (0, 0x12f9b0ec7a7cd, 2, [(0x3638f71, 1)], 0),
   (1, 95, 2, [], 2),
   (0, 0xacf8f6f1e1, 2, [(739, 1), (0xc4a93, 1)], 0),
   (0, 0x1ea801f85b7d4f0d41d, 2, [], 1),
   (0, 0x3ac9d6a7301230d44030cbd, 2, [], 1),
   (1, 13, 2, [], 1)]

def E502 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(0, 0x14e349171, 2, [(0x965cf, 1)], 0),
   (0, 0xc56fb8ba1, 2, [(3583, 1), (0x259e1, 1)], 0),
   (0, 0xb24787427153d3, 2, [], 1),
   (1, 24, 2, [], 2),
   (0, 0x21ebab78d4c3f7d, 2, [(5, 3), (11, 2), (887, 1), (1117, 1)], 0),
   (0, 0x262920e7ef5c76cb, 2, [], 1),
   (1, 18, 2, [], 1),
   (0, 0x19eddf4d, 2, [(0x2f543, 1)], 0),
   (0, 0x1dead58577f, 2, [], 1),
   (0, 0x3818505a40e3, 2, [], 1),
   (0, 0xc5357a7d4c1e0d, 2, [], 1),
   (0, 0x19094a0ce829d0a69, 2, [], 1),
   (1, 60, 2, [], 1),
   (0, 0x137926d78b, 2, [(0x2313695, 1)], 0),
   (1, 69, 2, [(1907, 1)], 1),
   (0, 0x24289a47, 2, [(0x1d365, 1)], 0),
   (0, 0x291180abe3b94a62bcd, 2, [(2719, 1)], 1),
   (1, 35, 2, [], 1),
   (0, 0x1240e31e0447e325d, 3, [(3, 5), (5, 1), (0x780353, 1)], 0),
   (0, 0x6d8552b419af52e2f, 2, [], 1),
   (1, 38, 2, [], 1),
   (1, 68, 2, [(0x3770f9, 1), (0x7ae5835, 1)], 0),
   (0, 0x174bbbbe892f, 2, [(0x3ae97, 1), (0x9c1db, 1)], 0),
   (1, 99, 2, [], 1),
   (0, 0xfba61627, 2, [(0x4a90069, 1)], 0),
   (0, 0xecb1c4106759e5, 2, [], 1),
   (0, 0x3b70f9fcff1666276eb, 2, [], 1),
   (0, 0x54344cc1dac314fa0016a63, 2, [], 1),
   (1, 43, 2, [], 1),
   (0, 0x2dc0e844abb537, 2, [(0x326b, 1), (0x1444f, 1)], 0),
   (1, 20, 2, [], 1),
   (0, 0x1525307161f24f31, 2, [(229, 1), (281, 1), (0x8341, 1)], 0),
   (0, 0x97f0b996b74ca0089781, 2, [], 1),
   (1, 81, 2, [], 1),
   (0, 0x5eee8a11a27579977c6c81, 2, [(0xabece7, 1), (0x1f91f29, 1)], 0),
   (1, 69, 2, [], 1),
   (0, 0x746a685297, 2, [(0x251e9ed, 1)], 0),
   (0, 0x5a7e99fd994c5a5, 2, [], 1),
   (0, 0xcb9cda7a98ebcb35, 2, [], 1),
   (1, 20, 2, [], 1),
   (0, 0x3ffb6d8bc322dd6a884e5, 2, [(7, 1), (157, 1), (601, 1), (0x3c139d, 1)], 0),
   (1, 12, 2, [], 1),
   (0, 0x1951c3d63ec7f10ea25, 5, [(2, 2), (3, 1), (13, 1), (577, 1), (0xfd56d, 1)], 0),
   (1, 5, 2, [], 1),
   (0, 0x36fa5f331, 2, [(613, 1), (0x187d9, 1)], 0),
   (0, 0xa18eb16da4e950e73c84d, 2, [(19, 2)], 1),
   (1, 18, 2, [], 1),
   (0, 0xc294ae8f3, 2, [(1373, 1), (0x4fcf, 1)], 0),
   (0, 0x20c0564680a6f09, 2, [], 1),
   (1, 38, 2, [], 1),
   (1, 17, 2, [(0x78cbb9, 1), (0xb3e7e4f, 1)], 0),
   (0, 0x21bc6447db1fcea9fb84c9, 2, [(0x24fb, 1), (0x5c7d, 1), (0x11731, 1)], 0),
   (1, 56, 2, [], 1),
   (0, 0x23cdb2693a2d476f49, 2, [(0x5894fd5, 1), (0xe566b0b, 1)], 0),
   (1, 26, 2, [], 1),
   (1, 4, 2, [(53, 1), (0x58387, 1), (0x9b1f1b5, 1)], 0),
   (0, 0x1f4f9f377a87179d, 2, [(0x9883, 1), (0xe28d9, 1)], 0),
   (1, 17, 2, [], 1),
   (0, 0x4877d6e2e6d, 2, [(0x4bdcb29, 1)], 0),
   (0, 0x1f88d5ec007c26f, 2, [], 1),
   (0, 0x2b5c262480aab58b, 2, [], 1),
   (1, 37, 2, [], 1),
   (0, 0x14f135020e9e713, 2, [(3, 2), (11, 1), (673, 1), (0x1a17, 1)], 0),
   (0, 0x232d2709748e221eb, 2, [], 1),
   (1, 32, 2, [], 1),
   (0, 0xab3eebf1, 2, [(0x59a67, 1)], 0),
   (0, 0x46c749755, 2, [(0x23aafab, 1)], 0),
   (0, 0x9204fb88497f5, 2, [], 1),
   (0, 0x186b4df33f6c2f829bd295, 2, [], 2),
   (1, 90, 2, [], 1),
   (1, 4, 5, [(5, 2), (11, 1), (0x16897, 1), (0x5879a23, 1)], 0),
   (0, 0xf01a472d, 2, [(0x18a03bd, 1)], 0),
   (0, 0x3f69a8b14a029, 2, [], 1),
   (1, 52, 2, [], 1),
   (1, 14, 2, [(41, 1), (149, 1), (0x8cc5, 1), (0x6b7b921, 1)], 0),
   (0, 0x2df7cf5d, 2, [(137, 1), (0x1f0f, 1)], 0),
   (0, 0x73214435, 2, [(151, 1), (0x11c5, 1)], 0),
   (0, 0x5d0b2609b3395f, 2, [], 1),
   (1, 87, 2, [], 2),
   (0, 0x167f5ef1, 2, [(0x2089f, 1)], 0),
   (1, 7, 2, [(71, 1), (137, 1), (1129, 1)], 1),
   (0, 0x46b7ba0c97, 2, [(0x175d08d, 1)], 0),
   (0, 0xb9ed6df5fb187, 2, [(47, 1), (0x10a5, 1), (0x13ff, 1)], 0),
   (1, 24, 2, [], 2),
   (0, 0x238a59a985d51, 2, [(0x26d624b, 1)], 0),
   (0, 0x8e2966a6175441, 2, [], 1),
   (0, 0x63f51c2cc8673db5, 2, [], 1),
   (1, 141, 2, [], 1),
   (0, 0x62a73de303, 2, [(283, 1), (0x71df7, 1)], 0),
   (1, 41, 2, [(41, 1), (43, 1)], 1),
   (1, 20, 2, [(0x24cd, 1), (0xb6d31, 1), (0x25575d9, 1)], 0),
   (0, 0x13a755ef61, 2, [(0x1f0ec0b, 1)], 0),
   (0, 0x2cc4899ee3d33, 2, [], 1),
   (1, 61, 2, [], 1),
   (0, 0xcaf3ac469f64c2987ea1, 2, [(0x223fa0f, 1), (0xe7c9fa7, 1)], 0),
   (1, 13, 2, [], 1),
   (1, 14, 2, [(0x38e5157, 1), (0x7316add, 1)], 0),
   (0, 0x2a4854182e9, 2, [(0x56bf165, 1)], 0),
   (0, 0x2e3f1bfa72ed9, 2, [], 1),
   (0, 0x5c7e37f4e5db3, 2, [], 1),
   (0, 0x696b5dd18660c201c6ebbfb, 2, [], 1),
   (1, 37, 2, [], 1),
   (0, 0x129e1d6a680bcd, 2, [(0x6cb4017, 1)], 0),
   (0, 0x924f999556738afee24eed, 2, [], 1),
   (1, 12, 2, [], 1),
   (0, 0x8fb70756d47, 2, [(0xc29251, 1)], 0),
   (0, 0x11f6e0eada8f, 2, [], 1),
   (0, 0xae4f7e66d0b38d, 2, [], 1),
   (0, 0x10637ccd6e8775b43305ab, 2, [], 1),
   (1, 37, 2, [], 1),
   (1, 185, 3, [(2, 8), (211, 1), (239, 1), (0xfef897, 1)], 0),
   (0, 0xb53fafa0d, 2, [(0x5f57, 1), (0xd84d, 1)], 0),
   (1, 69, 3, [(2, 4), (2213, 1)], 1),
   (0, 0x29e3d730375fd5a58c91845, 2, [(2, 2), (5, 2), (7, 1), (0x11f75, 1), (0xa001b, 1)], 0),
   (1, 99, 2, [], 1),
   (0, 0x2903b9a21, 2, [(491, 1), (877, 1)], 0),
   (0, 0xd5037d8ae1f8a9, 3, [(2, 3), (71, 1), (103, 1), (0x151f, 1)], 0),
   (1, 44, 2, [], 2),
   (0, 0x1af03329e4c7ed4c8b273, 2, [(0x1972d63, 1), (0x576829f, 1)], 0),
   (1, 24, 2, [], 1),
   (0, 0x374bc2c7627, 2, [(0x58c1f5, 1)], 0),
   (0, 0x14bc690ac4eb, 2, [], 1),
   (0, 0x28d2eecd33aea9, 2, [], 1),
   (1, 13, 2, [], 1),
   (0, 0x20e21e8b, 2, [(0x922f, 1)], 0),
   (0, 0x10f2ed7c0a689, 2, [(0x25f90ab, 1)], 0),
   (0, 0x1a200a01f674e68c5bca5, 2, [], 2),
   (1, 18, 2, [], 1),
   (0, 0x2bf086839, 2, [(761, 1), (0xf421, 1)], 0),
   (0, 0x6a0b3765d3, 2, [(0xee4f, 1), (0x175e1, 1)], 0),
   (0, 0x86ad7ebb31997, 2, [], 1),
   (0, 0x58a317343b38b7d25, 2, [], 1),
   (1, 6, 2, [], 2),
   (0, 0x12eb03d61e5c11a7, 2, [(5, 1), (7, 1), (19, 1), (0x387b87, 1)], 0),
   (1, 56, 2, [], 1),
   (0, 0x1ccf0d7b, 2, [(0x151253, 1)], 0),
   (0, 0xc0ecc07d7491c2d31, 2, [(17, 1), (23, 1), (1153, 1), (0x2e127, 1)], 0),
   (1, 36, 2, [], 2),
   (0, 0x1fba8daf, 2, [(211, 1), (0x16b5, 1)], 0),
   (0, 0x3a40801f4b, 2, [], 1),
   (0, 0x1094c1e8a148f967, 2, [], 1),
   (0, 0x14b1a801d54a93440c9, 2, [], 1),
   (0, 0x26fb8bb2f808fbfb13c43129, 2, [], 1),
   (1, 38, 2, [], 1),
   (0, 0x165842575d84f, 10, [(2, 1), (11, 1), (149, 1), (0x27c1, 1)], 0),
   (1, 155, 2, [], 1),
   (0, 0x16d78f4d, 2, [(0x2793d, 1)], 0),
   (0, 0x19b28136b, 2, [], 1),
   (1, 12, 2, [(2, 2), (7, 1), (19, 1), (2711, 1)], 1),
   (0, 0xb81e4db4b, 2, [(547, 1), (0x2bf15, 1)], 0),
   (0, 0xac9c68d9651, 2, [], 1),
   (0, 0x280b0c0814dc984bf, 2, [], 1),
   (1, 52, 2, [], 1),
   (1, 1, 2, [(0x5d32a67, 2)], 0),
   (0, 0x65144ef1b2a3, 2, [(0x1f9d, 1), (0x386f, 1)], 0),
   (0, 0x32f294880f6918766132cf, 2, [], 1),
   (1, 118, 2, [], 1),
   (1, 145, 2, [(0x32cb, 1), (0x4bb3, 1), (0x1bc9b, 1)], 0),
   (0, 0x34b0fcde31, 2, [(379, 1), (0x17e1, 1)], 0),
   (1, 56, 2, [(41, 1), (97, 1)], 1),
   (0, 0x256c6ffc5db11, 3, [(2, 4), (13, 1), (23, 1), (0x574d, 1)], 0),
   (0, 0x1d3cb77d2932549, 2, [], 1),
   (1, 9, 2, [], 1),
   (0, 0x2750a803c3b7, 2, [(0xb4d30f, 1)], 0),
   (0, 0xf7f7229d487fa65cf37083, 2, [], 1),
   (0, 0x1efee453a90ff4cb9e6e107, 2, [], 1),
   (1, 67, 2, [], 1),
   (0, 0x63951c255d, 2, [(0x491938d, 1)], 0),
   (1, 54, 2, [(23, 1), (443, 1)], 1),
   (0, 0x344e7b4f, 2, [(0x12318f1, 1)], 0),
   (1, 44, 2, [(0x53773fd, 1)], 1),
   (1, 16, 5, [(2, 4), (0x1292b63, 1), (0x2c90957, 1)], 0),
   (0, 0x294e0249, 2, [(0x529c049, 1)], 0),
   (0, 0x5175b8c1b7f, 2, [], 1),
   (0, 0x189f06fc1aa11f, 2, [(23, 1), (1301, 1), (0x103d, 1)], 0),
   (0, 0x313e0df835423f, 2, [], 1),
   (1, 72, 2, [], 2),
   (0, 0x647f760b, 2, [(0x4326d, 1)], 0),
   (0, 0x286a9991fd5166468aad, 2, [(3, 4), (23, 1)], 1),
   (1, 38, 2, [], 1),
   (0, 0x2e6029965, 2, [(0x279f1, 1)], 0),
   (0, 0x2761e4bb, 2, [(0x3f03079, 1)], 0),
   (0, 0x8baf374745, 2, [], 1),
   (0, 0x502f10875547c5, 2, [], 1),
   (1, 14, 2, [], 2),
   (0, 0x4919fb0989153ccbdc111b, 2, [(1429, 1), (0x1c3af, 1), (0x8f32d, 1)], 0),
   (1, 32, 2, [], 1),
   (0, 0x1eb0056801, 13, [(2, 11), (521, 1)], 0),
   (1, 29, 2, [(43, 1), (67, 1), (313, 1)], 1),
   (0, 0x1401cdae4f, 2, [(0xdd8ee9, 1)], 0),
   (1, 152, 2, [(0x14d5, 1)], 1),
   (1, 51, 2, [(151, 1), (619, 1), (859, 1), (967, 1), (0x1609f, 1)], 0),
   (0, 0x195048248c38a0e428217, 2, [(3, 2), (19, 1), (701, 1), (0xd4f63b, 1)], 0),
   (1, 85, 2, [], 1),
   (0, 0x489733bb, 2, [(0x8ef29d, 1)], 0),
   (0, 0x6044851a7e9, 2, [], 1),
   (0, 0x2acde7cbbf194d1c05, 2, [], 1),
   (1, 17, 2, [], 1),
   (0, 0x2106dbf97db, 2, [(0x127d3, 1), (0x1c5bf, 1)], 0),
   (0, 0x1a1778754cfe508f21, 2, [], 1),
   (1, 149, 2, [], 1),
   (0, 0x526b7c30f1, 2, [(0x24b2e1, 1)], 0),
   (1, 52, 2, [(2, 2), (0x1183, 1)], 1),
   (0, 0x16c3d92166fb844b5ab3723e83, 2, [(0x2171f, 1), (0x6c5579, 1), (0xce2b11, 1)], 0),
   (1, 5, 2, [], 1),
   (0, 0x1373f273, 2, [(0x8c8f, 1)], 0),
   (0, 0xfe585d4cd9d6bb, 2, [(0x63d9, 1), (0xc28f, 1)], 0),
   (1, 48, 2, [], 2),
   (0, 0x35361be1, 2, [(0x26b2fd, 1)], 0),
   (0, 0x5981760bcf25b9, 2, [], 1),
   (0, 0x91725fd3309d4cb, 2, [], 1),
   (1, 13, 2, [], 1),
   (0, 0xc463bc8a7b74f9e5b, 2, [(0x10133, 1), (0x4ef29, 1)], 0),
   (1, 51, 2, [], 1),
   (0, 0x213952f93, 2, [(229, 1), (1117, 1)], 0),
   (0, 0x49175cd63cc599, 2, [], 1),
   (0, 0x8ed99cfce4fddfaa35, 2, [], 1),
   (0, 0x5edc823ff01096870733, 2, [], 1),
   (1, 23, 2, [], 1),
   (0, 0xcd1c4c89, 2, [(0x520b51d, 1)], 0),
   (0, 0x7716fc8f, 2, [(0x261bd5f, 1)], 0),
   (0, 0xdf4b198c3, 2, [], 1),
   (0, 0x4e8066fb48f, 2, [], 1),
   (0, 0xb499beeb5308c4d, 2, [], 1),
   (1, 18, 2, [], 2),
   (1, 69, 3, [(2, 4), (13, 1), (131, 1), (2417, 1), (0x2ee651b, 1)], 0),
   (0, 0x2e1ef90baaca5b94145d8f5f, 2, [(373, 1), (0x16699, 1), (0x23251eb, 1)], 0),
   (1, 81, 2, [], 1),
   (0, 0x21382f21, 2, [(0x5895d3, 1)], 0),
   (1, 4, 2, [(7, 1), (31, 1), (0x5ec0d, 1)], 1),
   (0, 0x178d6ce19, 2, [(0x15889e1, 1)], 0),
   (0, 0x6630f6e783, 2, [(73, 1), (97, 1), (0x1147, 1)], 0),
   (0, 0xd0730307824ffd13, 2, [], 1),
   (1, 3, 2, [], 2),
   (0, 0x4993652f, 2, [(0x2d47033, 1)], 0),
   (0, 0x20460df87166bf, 2, [(0x30bf, 1), (0x46aad, 1)], 0),
   (1, 67, 2, [], 2),
   (0, 0x97571737, 2, [(0x75673f, 1)], 0),
   (0, 0x378edf7f8abb02d6847ea5a5, 2, [(5, 2), (47, 1), (571, 1)], 1),
   (1, 77, 2, [], 1),
   (0, 0x5b45921171ecf70f29fb, 2, [(0x1385af7, 1), (0x346816d, 1)], 0),
   (1, 69, 2, [], 1),
   (1, 12, 2, [(0x568f, 1), (0x49233b, 1), (0x1f748ed, 1)], 0),
   (0, 0x8e484047, 2, [(0x1e33d9, 1)], 0),
   (0, 0x58ed282c7, 2, [], 1),
   (0, 0xb1da5058f, 2, [], 1),
   (0, 0x69c9e1c9c95fcffb, 2, [], 1),
   (1, 51, 2, [], 1),
   (0, 0x21a27f39, 2, [(0x166c54d, 1)], 0),
   (0, 0x5e0a13339dd, 2, [], 1),
   (0, 0x54f6463d20524e3, 2, [], 1),
   (1, 51, 2, [], 1),
   (0, 0x2235ce213b7, 2, [(0x64f6d5, 1)], 0),
   (0, 0x8f7364bd3f7, 2, [(0x5cd7, 1), (0x2e943, 1)], 0),
   (0, 0x1061b1750c8a8e5, 2, [], 1),
   (1, 12, 2, [], 2),
   (1, 16, 2, [(251, 1), (0x2f29, 1), (0x25dcf, 1), (0x33a2d, 1)], 0),
   (1, 39, 13, [(2, 5), (5, 1), (2549, 1), (0x20ed, 1), (0x4e46db, 1)], 0),
   (0, 0x7625fe55f, 2, [(0x7371565, 1)], 0),
   (0, 0x87e97a5ecc4aea02b, 2, [], 1),
   (0, 0x14895dcd2b3d395646354f, 2, [], 1),
   (1, 71, 2, [], 1),
   (0, 0x3047df0893cc96e26669d7a8b, 2, [(233, 1), (0xa4e1, 1), (0x4fcdb3d, 1)], 0),
   (1, 20, 2, [], 1),
   (1, 164, 2, [(157, 1), (0x1875d, 1), (0xc90bb2b, 1)], 0),
   (0, 0x41af63891adf26a8eb21, 3, [(2, 5), (0x19db, 1), (0x48e881, 1)], 0),
   (1, 99, 2, [], 1),
   (0, 0x10f1d319881fc6e5, 2, [(829, 1), (0x1ca3, 1), (0x16ab9, 1)], 0),
   (0, 0x43c74c66207f1b95, 2, [], 1),
   (0, 0xe4c0a1d8adacfd16f, 2, [], 1),
   (1, 93, 2, [], 1),
   (0, 0x940dd5eda83, 2, [(3833, 1), (0x49f5d, 1)], 0),
   (1, 91, 2, [(17, 2)], 1),
   (0, 0x2e77b5cd, 2, [(0xaed1, 1)], 0),
   (0, 0x91361820b, 2, [], 1),
   (0, 0x637cfd8d, 2, [(311, 1), (0x18d7, 1)], 0),
   (0, 0x49734731191, 2, [], 1),
   (0, 0x113704af81dfd, 2, [], 1),
   (0, 0x1e42b63c824b6bb, 2, [], 1),
   (1, 71, 2, [], 2)]

def E602 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(0, 0xd9ca110f, 2, [(0x1b31, 1), (0x4459, 1)], 0),
   (0, 0xf5035330f, 2, [], 1),
   (0, 0x877144c21cadbc43576367a0a7, 2, [(23, 1), (31, 1), (139, 1)], 1),
   (1, 20, 2, [], 1),
   (0, 0x10d3ffad027ceb5, 2, [(0x4465, 1), (0x1bd93, 1)], 0),
   (0, 0x64f7fe0e0eed83f, 2, [], 1),
   (0, 0xd4fb1be5a77d024e5, 2, [], 1),
   (0, 0xbed61c6f613661c2196a57a1, 2, [], 1),
   (1, 41, 2, [], 1),
   (0, 0xb1176cb6b072326471, 2, [(379, 1), (0x4d59, 1), (0xf265f, 1)], 0),
   (1, 7, 2, [], 1),
   (0, 0x431a639b9, 2, [(107, 1), (0x116f, 1)], 0),
   (1, 36, 2, [(0xedc51d, 1)], 1),
   (0, 0x13cc99483, 2, [(0xa8f40af, 1)], 0),
   (0, 0x33f9125d7f, 2, [], 1),
   (1, 23, 2, [(727, 1), (1721, 1)], 1),
   (0, 0x92afeaa4601b76dec60e09bd, 2, [(89, 1), (0x475bb, 1), (0x3377e2d, 1)], 0),
   (1, 112, 2, [], 1),
   (0, 0x292c9b75863f0b651, 5, [(2, 4), (1553, 1), (0x898db, 1)], 0),
   (1, 155, 2, [], 1),
   (0, 0xa363b835eaecd, 5, [(2, 2), (3, 2), (13, 3), (881, 1)], 0),
   (1, 166, 2, [], 1),
   (0, 0x514d5283b, 2, [(47, 1), (0x18413, 1)], 0),
   (0, 0x145354a0ed, 2, [], 1),
   (0, 0x20abf288acf59, 2, [], 1),
   (0, 0x205cb1962e592b29e2f5, 2, [], 1),
   (1, 83, 2, [], 1),
   (0, 0x70c8f721f, 2, [(0x31c52f, 1)], 0),
   (0, 0xd06bc825e8e55843, 2, [], 1),
   (0, 0x4e286b0e375601193, 2, [], 1),
   (1, 67, 2, [], 1),
   (0, 0x19e15a1ff, 2, [(0x2a749, 1)], 0),
   (0, 0x7bef78d758a5b, 2, [(0x54d9d6b, 1)], 0),
   (0, 0x6b79aacabedfaeb, 2, [], 1),
   (1, 17, 2, [], 2),
   (0, 0x57de63b57, 2, [(0x2cc2f, 1)], 0),
   (1, 16, 10, [(2, 4), (11, 1), (73, 1), (151, 1)], 1),
   (0, 0x617c3c8a009, 2, [(0x136b1, 1), (0x8748b, 1)], 0),
   (0, 0xcecf7b1f2039e13db, 2, [], 1),
   (1, 114, 2, [], 1),
   (1, 186, 2, [(73, 1), (83, 1), (0x1af3, 1), (0x8f9447, 1)], 0),
   (0, 0x12c88930961, 2, [(751, 1), (0x784d9, 1)], 0),
   (0, 0x4dded9b02abe08f, 2, [], 1),
   (0, 0x74ce4688401d0d69, 2, [], 1),
   (0, 0x10fb58b9c36c7e45f7a10f71, 2, [], 1),
   (1, 84, 2, [], 1),
   (0, 0x244ce9ed91, 2, [(157, 1), (0x15dd9, 1)], 0),
   (1, 16, 2, [(0xa97e7d1, 1)], 1),
   (1, 29, 2, [(853, 1), (0xe219, 1), (0x2fbfd, 1), (0x106471, 1)], 0),
   (0, 0x12c295cf, 2, [(0x10acf6f, 1)], 0),
   (1, 32, 2, [(5, 2), (0x90a38b, 1)], 1),
   (0, 0x293b6180ed2c6bb, 2, [(0x32c05, 1), (0x340ff, 1)], 0),
   (1, 7, 2, [], 1),
   (0, 0x1fb40bd61, 2, [(0x13827d7, 1)], 0),
   (0, 0x15413a67, 2, [(0x12e4a5b, 1)], 0),
   (0, 0x15a0dfedcf9, 2, [], 1),
   (0, 0x300dd11e5e56349d, 2, [], 1),
   (1, 36, 2, [], 2),
   (0, 0x10fef607, 2, [(103, 1), (0x2659, 1)], 0),
   (1, 77, 13, [(2, 4), (17, 1), (0x30623, 1)], 1),
   (0, 0x12968015, 2, [(0x4a5a005, 1)], 0),
   (1, 36, 3, [(2, 6), (19, 1), (0x5e319, 1)], 1),
   (0, 0x1fdc484bfcf7920283203, 2, [(1579, 1), (0x23e3, 1), (0x27661, 1)], 0),
   (1, 32, 2, [], 1),
   (0, 0x44ed5a21, 2, [(79, 1), (0x1d4b, 1)], 0),
   (0, 0x9164aa1d9d, 2, [], 1),
   (0, 0x18fa02bdeb05156cabc69ad15b, 2, [(0x3ae1, 1)], 1),
   (1, 90, 2, [], 1),
   (0, 0x627e6d83884a5, 2, [(0x7567dff, 1)], 0),
   (0, 0x3304fb3583bb32333039a3, 2, [], 1),
   (0, 0x6609f66b07766466607347, 2, [], 1),
   (1, 111, 2, [], 1),
   (0, 0x91e4a0baf, 2, [(0xcd77d, 1)], 0),
   (0, 0x11e532944989395, 2, [], 1),
   (0, 0xbf67691e5557612ca61b9cb, 2, [], 1),
   (1, 6, 2, [], 1),
   (0, 0x3c718094845652ae9, 3, [(2, 3), (167, 1), (4093, 1), (0x1b05, 1)], 0),
   (0, 0x15086e1931b372fd28a67d963, 2, [], 1),
   (1, 93, 2, [], 1),
   (0, 0x22cf7c1ca80199e07279, 2, [(11, 1), (17, 1), (37, 1), (877, 1), (0x86093, 1)], 0),
   (1, 13, 2, [], 1),
   (0, 0x1551b44273f, 2, [(0x8ab0dfb, 1)], 0),
   (0, 0x5546d109cfd, 2, [], 1),
   (0, 0x63eefcf77f87d, 2, [], 1),
   (0, 0x26cd5ec763003ef04f0c9, 2, [], 1),
   (0, 0x19707be7fba59cc37feb6df6a9, 2, [], 1),
   (1, 40, 2, [], 1),
   (0, 0x3e1529792b8819, 2, [(0x74813b, 1), (0x26f9e1f, 1)], 0),
   (0, 0x1894ce6e6ba3621980a312b, 2, [], 1),
   (1, 73, 2, [], 1),
   (0, 0x9df319d7aaa1f, 2, [(0x1835, 1), (0x54f7, 1)], 0),
   (0, 0x19e9e23d61fe917, 2, [], 1),
   (1, 102, 2, [], 1),
   (0, 0x288de31fc3, 2, [(0x31b877, 1)], 0),
   (1, 14, 13, [(2, 4), (5, 1), (7, 1), (11, 1), (257, 1)], 1),
   (0, 0xac20888bcb7, 2, [(0x5e85, 1), (0x29c23, 1)], 0),
   (0, 0x15841111796f, 2, [], 1),
   (0, 0x44d54a203ab03e3cb, 2, [], 1),
   (1, 225, 2, [], 1),
   (0, 0x1cde19c29, 2, [(0x79165, 1)], 0),
   (1, 3, 2, [(131, 1), (0x4d3009, 1)], 1),
   (0, 0x124147bacf, 2, [(0x1511, 1), (0x6ccb, 1)], 0),
   (1, 38, 3, [(2, 8), (0x1ac0b, 1)], 1),
   (0, 0x6e07c1c19881f79981bdb, 2, [(3, 1), (13, 2), (31, 1), (0xb3a9253, 1)], 0),
   (1, 43, 2, [], 1),
   (0, 0x170efc9d, 2, [(0x127263b, 1)], 0),
   (1, 36, 2, [(0x6b32b83, 1)], 1),
   (0, 0x3e8efc7f, 2, [(797, 1), (1579, 1)], 0),
   (0, 0x261f21dd65, 2, [], 1),
   (0, 0x203bba73e0743b1a008a57, 2, [(241, 1)], 1),
   (1, 23, 2, [], 1),
   (0, 0x8481674f, 2, [(739, 1), (859, 1)], 0),
   (1, 95, 7, [(2, 3), (13, 1), (17, 1), (37, 1), (73, 1)], 1),
   (0, 0xff8ae026185bd1fceec630b3, 2, [(3, 6), (1873, 1), (0xa70f, 1), (0x2d197, 1)], 0),
   (1, 56, 2, [], 1),
   (0, 0xf769f27b6d7, 2, [(0x432754d, 1)], 0),
   (0, 0x13b1249c4534969, 3, [(2, 3), (23, 1), (31, 1), (37, 1), (0x148d, 1)], 0),
   (1, 38, 2, [], 2),
   (0, 0x36f2683672d11, 2, [(0x13bb, 1), (0x84d01, 1)], 0),
   (0, 0x17a0ba0a8bc847cb3cdcd8d, 2, [], 1),
   (1, 43, 2, [], 1),
   (0, 0x85e97fc1, 2, [(347, 1), (0x4f09, 1)], 0),
   (0, 0x23f6d92a779, 2, [(0x3c43, 1), (0x1cedd, 1)], 0),
   (0, 0x6fbeab1973fdaf37c7, 2, [], 1),
   (1, 76, 2, [], 2),
   (0, 0x1b8a1cb91, 2, [(443, 1), (1559, 1)], 0),
   (0, 0x51f9197ed9b, 2, [], 1),
   (1, 49, 12, [(2, 3), (7, 1), (13, 1), (23, 1)], 1),
   (1, 165, 3, [(2, 4), (43, 1), (0x1c279, 1), (0x8cfd7d, 1)], 0),
   (0, 0x18474d52a5fa5, 2, [(2, 2), (853, 1), (0x4627, 1)], 0),
   (0, 0x11db615d634a2949454b45, 2, [], 1),
   (1, 118, 2, [], 1),
   (0, 0x2f025941, 2, [(29, 2), (0x393d, 1)], 0),
   (0, 0xe46f69b7dd, 2, [], 1),
   (0, 0x1c8ded36fbb, 2, [], 1),
   (0, 0x1fca767efef5, 2, [(0x1073, 1), (0x72f5, 1)], 0),
   (0, 0x4f7a283d7d649, 2, [], 1),
   (0, 0x6e0fe6a1c719b6fa5, 2, [], 1),
   (0, 0x2945f67caaa9a49ddf, 2, [], 1),
   (1, 12, 2, [], 2),
   (0, 0x375c4d675, 2, [(0x166159, 1)], 0),
   (0, 0x26084ba8e8d2240080b23cc27, 2, [(71, 1), (857, 1)], 1),
   (1, 61, 2, [], 1),
   (0, 0x873b75c77, 2, [(239, 1), (3797, 1)], 0),
   (0, 0xeaba6764c5422a16bb4dbf3, 5, [(3, 1), (13, 1), (59, 1)], 1),
   (1, 127, 2, [], 1),
   (0, 0x44c781fd, 2, [(0xa6df, 1)], 0),
   (0, 0xf47d301157, 2, [], 1),
   (0, 0x3f084664786f, 2, [], 1),
   (0, 0x4fc67917286c7d, 2, [], 1),
   (0, 0xba6e7e1dd6f899def695ae7, 2, [], 1),
   (1, 5, 2, [], 1),
   (1, 24, 2, [(2, 2), (5, 2), (7, 1), (0x380d91, 1), (0x4d435a7, 1)], 0),
   (0, 0x390761cb, 2, [(0x9813af7, 1)], 0),
   (0, 0xe41d872d, 2, [], 1),
   (0, 0x243c538f03a20c5b1f884fa72067, 2, [(0x510d, 1), (0x8fea9, 1)], 1),
   (1, 4, 2, [], 1),
   (0, 0x14b4a071, 2, [(1249, 1), (0x43e7, 1)], 0),
   (0, 0x14c20d910947, 2, [], 1),
   (0, 0xb50c1606bdab10e29ae3, 2, [], 1),
   (1, 71, 2, [], 1),
   (0, 0xf7a4efc651, 2, [(151, 1), (0x4d44d, 1)], 0),
   (0, 0x4b26d4ea3, 2, [(509, 1), (0x96e5, 1)], 0),
   (0, 0xe5f9b6b11e1f3, 2, [], 1),
   (0, 0x4a003a293e114913, 2, [], 1),
   (1, 3, 2, [], 2),
   (0, 0xa1a0759a9, 2, [(0x72ef429, 1)], 0),
   (0, 0x89443c3139b56f715bfe881, 5, [(2, 7), (19, 1)], 1),
   (1, 4, 2, [], 1),
   (0, 0x24aac8c459, 2, [(571, 1), (0x18659, 1)], 0),
   (0, 0xaec639b161e5, 2, [(0x12e9e85, 1)], 0),
   (0, 0x1c2987ea308dfc77d72830b, 2, [], 2),
   (1, 7, 2, [], 1),
   (0, 0x18e27e675c09c3949a5, 2, [(3853, 1), (0x16cf, 1), (0xbf869, 1)], 0),
   (0, 0x2f8d6df7841ea19211c3b6a41bb, 2, [], 1),
   (1, 52, 2, [], 1),
   (0, 0x868d62295, 2, [(0x62a071, 1)], 0),
   (1, 52, 5, [(2, 3), (3, 1), (0x1058f, 1)], 1),
   (0, 0x26e2a2edd, 2, [(0xa5e91d9, 1)], 0),
   (1, 53, 2, [(137, 1), (251, 1), (2777, 1)], 1),
   (0, 0x410c2b97, 2, [(0x22b1285, 1)], 0),
   (0, 0x10c5233cef, 2, [], 1),
   (0, 0xc77ec71e2d66af03bdad3, 2, [(227, 1)], 1),
   (0, 0xf95e78e5b8c05ac4ad187d, 2, [], 1),
   (1, 69, 2, [], 1),
   (0, 0xc11a521e804d, 2, [(0x13d5, 1), (0x4e7a3, 1)], 0),
   (0, 0x189bfab72319d03, 2, [], 1),
   (0, 0x40997220bc23c27f, 2, [], 1),
   (0, 0x5bc94d2e756d2fc49608e5, 2, [], 1),
   (1, 13, 2, [], 1),
   (0, 0x3ab6b5e4f, 2, [(0x4f0e97, 1)], 0),
   (0, 0x5f8b953be027619cf, 2, [], 1),
   (1, 54, 2, [], 1),
   (1, 134, 2, [(2557, 1), (0x22c985, 1), (0xcfeb103, 1)], 0),
   (0, 0x17277bd73, 2, [(1747, 1), (0x17e1, 1)], 0),
   (1, 3, 5, [(2, 2), (3, 1), (17, 1), (89, 1), (0x1981, 1)], 1),
   (0, 0x3a335931, 2, [(0x6777bb, 1)], 0),
   (0, 0xfdd489debd, 2, [(0x3315af, 1)], 0),
   (0, 0x14fdb69a3f512d8f, 2, [], 1),
   (1, 14, 2, [], 2),
   (0, 0x962468f030b, 2, [(0x166a69f, 1)], 0),
   (0, 0x5266fb97d2b899, 2, [], 1),
   (0, 0x1ee69e58ef05397, 2, [], 1),
   (0, 0x15571a1cc0ca9e9f9f8e0973, 2, [], 1),
   (1, 43, 2, [], 1),
   (0, 0x75889649d7, 2, [(809, 1), (0x7151, 1)], 0),
   (0, 0x6c588b09, 2, [(0xb4b1b, 1)], 0),
   (0, 0xd8b11613, 2, [], 1),
   (0, 0x15d099c59b29171f, 2, [], 1),
   (1, 43, 2, [], 2),
   (0, 0x164141b0ab0b67, 2, [(3, 1), (17, 1), (71, 1), (163, 1), (337, 1)], 0),
   (0, 0x99c0e7a7415c3683f9cb, 2, [], 1),
   (0, 0x36a5b1f0d86e1008eaf58ce4d97, 2, [], 1),
   (1, 44, 2, [], 1),
   (1, 254, 11, [(2, 5), (167, 1), (0x9faf, 1), (0x1eb3bed, 1)], 0),
   (0, 0xab970483, 2, [(0x115f, 1), (0x1253, 1)], 0),
   (0, 0x647863c7, 2, [(0x14faa7, 1)], 0),
   (0, 0x119ee998a6f77d8b, 2, [], 1),
   (0, 0x24a18b3d07999f4c6611, 2, [], 1),
   (1, 35, 2, [], 2),
   (0, 0x36229ecd66b807e3c17, 2, [(0xb3a61f, 1), (0xc76643, 1)], 0),
   (1, 13, 2, [], 1),
   (0, 0x2dc634c8d, 2, [(0x14c6e6f, 1)], 0),
   (0, 0xe4ea76ab, 2, [(71, 1), (0x3d3f, 1)], 0),
   (0, 0x86800682da56c7f, 2, [], 1),
   (1, 6, 2, [], 2),
   (0, 0x1c507897d, 2, [(347, 1), (0xd3c9, 1)], 0),
   (0, 0x4ddd4ba17d, 2, [], 1),
   (0, 0x20d95be820bd, 2, [], 1),
   (0, 0x19b0c09a857f229f3c7b, 2, [], 1),
   (1, 48, 2, [], 1),
   (0, 0xa2074fc3, 2, [(73, 1), (3329, 1)], 0),
   (1, 54, 2, [(229, 1), (1667, 1), (0x141b, 1)], 1),
   (0, 0x102cbe944231118152fb, 2, [(31, 1), (0x8f1d, 1), (0x2480d7, 1)], 0),
   (1, 76, 2, [], 1),
   (0, 0x90a6edcbbd953, 2, [(0x72f5, 1), (0xce2f, 1)], 0),
   (0, 0x363e992c6717f3, 2, [], 1),
   (0, 0x4e0846b9cb072e7d4337, 2, [], 1),
   (1, 4, 2, [], 1),
   (0, 0x81354b8f3, 2, [(0x2ed7e9, 1)], 0),
   (1, 102, 2, [(19, 1), (0x4736b, 1)], 1),
   (0, 0x31f641edca9, 5, [(2, 3), (3, 3), (13, 1), (23, 1), (41, 1)], 0),
   (0, 0x12354a4c688233, 3, [(7, 1), (19, 1), (31, 1), (0xeae5, 1)], 0),
   (1, 139, 2, [], 2),
   (1, 41, 2, [(0x68bd, 1), (0x1220a7, 1), (0x3e42c2f, 1)], 0),
   (0, 0x48e41361b, 2, [(0x34aab, 1)], 0),
   (1, 12, 2, [(2711, 1), (0x82be3f, 1)], 1),
   (0, 0x81dd37cd05079b108a1, 3, [(2, 5), (2903, 1), (0x2d9a43, 1)], 0),
   (1, 54, 2, [], 1),
   (0, 0x562898bf, 2, [(0x455c41, 1)], 0),
   (0, 0x25b1c2d391, 2, [], 1),
   (0, 0x116a75bdcb9, 2, [(2213, 1), (0x59363, 1)], 0),
   (0, 0xa883153d6aa051, 2, [], 1),
   (0, 0x3b3e1577977c5c7b, 2, [], 1),
   (0, 0x3b3e1577977c5c7b1, 2, [], 1),
   (1, 87, 2, [], 2),
   (0, 0x4825b1ad5, 2, [(0x42b81, 1)], 0),
   (0, 0x7585666b4f51, 2, [], 1),
   (0, 0x3461ea0ef03e435f5, 2, [], 1),
   (0, 0x18054cbb4dd757c6d2a6ed72395, 2, [], 1),
   (1, 7, 2, [], 1),
   (0, 0x5acc42de2e90a0265c0220f, 2, [(1373, 1), (0x86c4b, 1), (0x5924b7, 1)], 0),
   (1, 24, 2, [], 1),
   (0, 0x45cbe4a2999127c7d8a45d47, 2, [(0x1b7af, 1), (0x7dfed, 1), (0x16955d5, 1)], 0),
   (1, 119, 2, [], 1),
   (0, 0x3d593f3bbaa8236a7dc3, 2, [(3, 1), (47, 1), (0x665b, 1), (0x2d515, 1)], 0),
   (1, 35, 2, [], 1),
   (0, 0x4d33c30f206a5, 2, [(3361, 1), (0xee789, 1)], 0),
   (0, 0x5d7a803a59c40efd9537b3, 2, [], 1),
   (1, 123, 2, [], 1),
   (0, 0x56e5816b0b, 2, [(641, 1), (0x7eb15, 1)], 0),
   (0, 0xb6480fbf45, 2, [(0x15e9cf, 1)], 0),
   (0, 0x1ceebc3426b88006b5, 2, [], 1),
   (1, 43, 2, [], 2),
   (0, 0x131dbab09, 2, [(0x845ff, 1)], 0),
   (1, 99, 2, [(1303, 1), (0x5363, 1)], 1),
   (0, 0xad815209c4569fff7a69da29e9, 2, [(233, 1), (0x19a8d3, 1), (0x43ff4fb, 1)], 0),
   (1, 38, 2, [], 1),
   (0, 0x3b40a31d4f07, 2, [(0x3c34207, 1)], 0),
   (0, 0x170d2d752ef6a129, 2, [], 1),
   (0, 0x37bdb4466fb97373d9a0003a19f1, 2, [], 1),
   (1, 60, 2, [], 1),
   (0, 0x45a45e2a6061179d4b7, 2, [(439, 1), (0x72ef, 1), (0x2bcc1, 1)], 0),
   (0, 0x1786b3e2ca27b9dd54c441bbf10b, 2, [], 1),
   (1, 3, 2, [], 1),
   (0, 0xae481b649, 2, [(11, 2), (0xebb1, 1)], 0),
   (0, 0x9a53a553a31c25, 2, [], 1),
   (0, 0x2bb4b0522fb1787a9, 2, [], 1),
   (1, 24, 2, [], 1),
   (0, 0xaaa6a34f6ccec963bc4c37, 3, [(5, 1), (19, 1), (163, 1), (2089, 1), (0xc2b97, 1)], 0),
   (1, 67, 2, [], 1),
   (0, 0xd072922dd5c5542badb, 2, [(0x462073f, 1), (0xa5eaf9d, 1)], 0),
   (0, 0xcd30c7e51e6e3edafef95, 2, [], 1),
   (1, 45, 2, [], 1),
   (0, 0x6493b69fb, 2, [(0xf83a1, 1)], 0),
   (1, 14, 2, [(257, 1), (0x3dfd3, 1)], 1),
   (0, 0x3339ee335419ce232ed, 5, [(5, 1), (13, 1), (661, 1), (0x75b495, 1)], 0),
   (0, 0x39a12bf9be9d07e794aa1, 2, [], 1),
   (1, 4, 2, [], 1),
   (0, 0x110551b7, 2, [(599, 1), (0x14b1, 1)], 0),
   (0, 0xa7e542b3, 2, [(251, 1), (827, 1)], 0),
   (1, 20, 2, [], 2),
   (0, 0x7b95211cb, 2, [(0xbc74db, 1)], 0),
   (0, 0x700e8b39, 2, [(0x20947, 1)], 0),
   (0, 0x3dd40651335, 2, [], 1),
   (0, 0xe3a11941f36a09, 2, [], 1),
   (0, 0x6ab383d6ea19b439, 2, [], 1),
   (0, 0x25831c598e4d095c0b, 2, [], 1),
   (1, 17, 2, [], 2),
   (0, 0x1dfc6f0b6a8973, 2, [(0xc0c5d89, 1)], 0),
   (0, 0xee31d7ed8534f85aff, 2, [], 1),
   (1, 89, 2, [], 1)]

def E702 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(0, 0x7bf1fdf9, 2, [(0x195b, 1), (0x1f49, 1)], 0),
   (0, 0x2e7abf3d7, 2, [], 1),
   (0, 0x100abd2e713e7f, 2, [], 1),
   (0, 0x9889e623641a22bc9b5acac3, 2, [], 1),
   (1, 6, 2, [], 1),
   (0, 0x4478775982602e7a693d, 2, [(0x17dc29, 1), (0x4d9779, 1)], 0),
   (0, 0x88f0eeb304c05cf4d27b, 2, [], 1),
   (1, 89, 2, [], 1),
   (0, 0x1c16a8fbae5345fb, 2, [(0x2b4b, 1), (0x43a0b, 1)], 0),
   (0, 0x169a3bfa8647024ffb, 2, [], 1),
   (0, 0x19131a89ecf6c690ba75, 2, [], 1),
   (0, 0xb7abd11b6183b888cdeb59db, 2, [], 1),
   (0, 0x16f57a236c30771119bd6b3b61, 2, [], 1),
   (1, 119, 2, [], 1),
   (0, 0x198ceca2a1, 2, [(163, 1), (0x2be6b, 1)], 0),
   (1, 51, 2, [(401, 1), (0x6cfb5, 1)], 1),
   (0, 0x26ea874a1f, 2, [(0x17e1, 1), (0x8da7, 1)], 0),
   (0, 0x98d9b943de53498c2a7034f4ce9b7, 2, [(149, 1), (0x11f51, 1)], 1),
   (1, 29, 2, [], 1),
   (0, 0x15776f1b215ff42dba6b, 5, [(2, 1), (3, 1), (0x1d3f, 1), (0xcc4afb, 1)], 0),
   (1, 107, 2, [], 1),
   (0, 0xff86f18865b4556078b197eef917, 2, [(5, 1), (7, 1), (13, 1), (31, 1), (107, 1), (0x8621, 1), (0x27b459, 1)], 0),
   (1, 54, 2, [], 1),
   (0, 0x4aebcff7d, 2, [(1049, 1), (0x16f9, 1)], 0),
   (0, 0x23b4611c193, 2, [], 1),
   (0, 0x2d5cec60f3003d, 2, [], 1),
   (0, 0x103c621a32f8f5d53, 2, [], 1),
   (1, 91, 2, [], 1),
   (0, 0x4ef68645e3, 2, [(1117, 1), (0x23329, 1)], 0),
   (0, 0x940e3bc309b, 2, [], 1),
   (0, 0x6f0aacd24745, 2, [], 1),
   (0, 0x328d4dd5, 2, [(3, 3), (73, 1), (331, 1)], 0),
   (0, 0xf973c651505, 2, [], 1),
   (0, 0x1f2e78ca2a0b, 2, [], 1),
   (0, 0x8f205f77602b990b59, 2, [], 1),
   (1, 5, 2, [], 2),
   (0, 0x35d912c0d8604059e82bd26f, 2, [(5, 2), (11, 2), (641, 1), (0x7aa5, 1), (0x7e71, 1)], 0),
   (1, 32, 2, [], 1),
   (0, 0x3ac013c4c735155ef, 2, [(0x11b47af, 1), (0x30a5763, 1)], 0),
   (0, 0x18c90857040a65040d5, 2, [], 1),
   (1, 24, 2, [], 1),
   (0, 0x905ed456f, 2, [(0x7fc57, 1)], 0),
   (1, 87, 2, [(3511, 1), (0x14e3, 1)], 1),
   (0, 0x6fb390aa6f3, 3, [(2, 1), (3, 2), (37, 1), (0x166f, 1)], 0),
   (0, 0x73312d2fc2a99, 2, [], 1),
   (0, 0x1a1743aba9972a849b5, 2, [], 1),
   (0, 0xb01d08c6b8bc5eff185d, 2, [], 1),
   (1, 49, 2, [], 1),
   (0, 0x9a0293222d9, 22, [(2, 3), (3, 1), (5, 1), (17, 1), (3491, 1)], 0),
   (1, 121, 3, [(2, 3), (7, 1), (67, 1)], 1),
   (0, 0x6ecdac79, 2, [(233, 1), (331, 1)], 0),
   (0, 0x4ece00410d818319, 2, [(0x9ab053, 1), (0x2076269, 1)], 0),
   (1, 18, 2, [], 2),
   (0, 0x6425b65d6df, 2, [(1229, 1), (0x86f53, 1)], 0),
   (1, 77, 2, [(2, 2), (53, 1), (311, 1)], 1),
   (0, 0xb1ca16cf, 2, [(0xc15e5, 1)], 0),
   (0, 0x6591b387c1d, 2, [], 1),
   (0, 0x4775163fd0e86a2c2d, 2, [], 1),
   (1, 107, 2, [], 1),
   (0, 0x259253d997, 2, [(0xd3a03, 1)], 0),
   (0, 0x100a9107241f5213, 2, [], 1),
   (1, 24, 2, [], 1),
   (0, 0xc413a4624e2e6aa70d0c4dd, 2, [(0x90c299, 1), (0xa3c187, 1)], 0),
   (1, 6, 2, [], 1),
   (0, 0x1a5d6309, 2, [(0x8119, 1)], 0),
   (0, 0x12dc39639, 2, [(0x430f04f, 1)], 0),
   (0, 0x433593a8fdcb25, 2, [], 1),
   (0, 0x1934175f5f2c2df, 2, [], 1),
   (0, 0x104d2982ef7ee381d6a55, 2, [], 1),
   (1, 36, 2, [], 2),
   (0, 0x139ac1dd, 2, [(0x4e6b077, 1)], 0),
   (0, 0x73bee4e1, 2, [(647, 1), (0x3457, 1)], 0),
   (0, 0xe77dc9c3, 2, [], 1),
   (0, 0x73bee4e19, 2, [], 1),
   (0, 0x39df7270c9, 2, [], 1),
   (0, 0x311b04ad80e92d9b, 2, [], 1),
   (0, 0xb001df6a67d563c1e2103d, 2, [], 1),
   (1, 13, 2, [], 2),
   (0, 0x1e298e55def1, 2, [(0xd9835b, 1)], 0),
   (0, 0x146091a05edc8421d3171579a8d, 2, [(2803, 1)], 1),
   (1, 99, 2, [], 1),
   (0, 0x1a1db2c09bf38f508be16b, 2, [(0x21af, 1), (0x3605, 1), (0x3a96883, 1)], 0),
   (1, 48, 2, [], 1),
   (0, 0x7a4ef17395c0dc208b, 2, [(0x132d, 1), (0x3bf955b, 1)], 0),
   (1, 119, 2, [], 1),
   (0, 0x2908a4b95, 2, [(431, 1), (0x16eb, 1)], 0),
   (1, 85, 2, [(3469, 1), (0x35087, 1)], 1),
   (0, 0x220d5433041, 2, [(0x9b5cf7, 1)], 0),
   (0, 0x10151a505, 2, [(0x6ec23, 1)], 0),
   (0, 0x40b24529cdeea3d, 2, [], 1),
   (0, 0x4a34789412d2d6a373, 2, [], 1),
   (1, 90, 2, [], 2),
   (0, 0xc28b0bbd09, 2, [(0x6381af9, 1)], 0),
   (0, 0xc8fc1a5e895e4b, 2, [], 1),
   (0, 0x28457f9a9c3f4c401e81, 2, [], 1),
   (1, 14, 2, [], 1),
   (0, 0x15787b25f, 2, [(53, 2), (0x148d, 1)], 0),
   (1, 90, 2, [(1879, 1), (0x3995, 1)], 1),
   (0, 0x1aa9e55845, 2, [(37, 1), (0x6a69, 1)], 0),
   (0, 0x15f2d90e3, 2, [(863, 1), (0x10bb, 1)], 0),
   (0, 0x64481c238cb26a1a1a97, 2, [(3, 1), (41, 1)], 1),
   (1, 12, 2, [], 2),
   (0, 0x2545cd94ad3ad, 2, [(2099, 1), (0xd368d, 1)], 0),
   (0, 0x5988d2bcbaf10b798bd, 2, [], 1),
   (1, 90, 2, [], 1),
   (0, 0x327ad1a15, 2, [(0xd4b8a7, 1)], 0),
   (0, 0x2114c4c8bab15, 2, [], 1),
   (0, 0x16260db87caed315f, 2, [], 1),
   (1, 35, 2, [], 1),
   (1, 81, 2, [(223, 1), (281, 1), (0x562b7f, 1), (0x1092d03, 1)], 0),
   (0, 0x2356a483d34745c993dd, 2, [(163, 1), (359, 1), (2719, 1), (3931, 1)], 0),
   (1, 29, 2, [], 1),
   (0, 0x11730d35c42497, 2, [(0x98f9f35, 1)], 0),
   (0, 0x21f1cfb2978f2dbf, 2, [], 1),
   (1, 23, 2, [], 1),
   (0, 0x79073c0b, 2, [(373, 1), (0x2e07, 1)], 0),
   (1, 72, 2, [(3581, 1), (0x161897, 1)], 1),
   (0, 0x2c44f0a0e5b, 2, [(1627, 1), (0x933d, 1)], 0),
   (1, 90, 5, [(3, 2), (0xa897, 1)], 1),
   (0, 0x774a84cd45, 2, [(0x169def9, 1)], 0),
   (0, 0xb6da02d7edbbe4bfabf, 11, [(2, 1), (5, 1), (11, 1), (23, 1), (0x5d2cf5f, 1)], 0),
   (1, 43, 2, [], 2),
   (0, 0x1278841f, 2, [(0x9d01, 1)], 0),
   (0, 0xa80f58e7, 2, [(3, 6), (0x2cb3, 1)], 0),
   (1, 56, 2, [], 2),
   (1, 77, 2, [(13, 1), (17, 1), (19, 1), (53, 1), (1123, 1), (0x2911, 1), (0x40f91, 1)], 0),
   (0, 0x79f566c0f119be61d, 2, [(983, 1), (1879, 1), (0x7195, 1)], 0),
   (1, 26, 2, [], 1),
   (0, 0x205750757f, 3, [(13, 3), (0x29459, 1)], 0),
   (0, 0xa6899e110939d, 2, [], 1),
   (0, 0x22059723e5c099735d3da1, 2, [], 1),
   (0, 0x440b2e47cb8132e6ba7b43, 2, [], 1),
   (1, 12, 2, [], 1),
   (0, 0x111f781c3c7f, 2, [(0x466343, 1)], 0),
   (0, 0x2afce87fa97bd9ecd, 2, [], 1),
   (1, 89, 2, [], 1),
   (0, 0x960e3a67d, 2, [(0x9e3efd, 1)], 0),
   (0, 0x42d51c55, 2, [(0xfb9ac5, 1)], 0),
   (0, 0x18d290feddf91, 2, [], 1),
   (0, 0x1142ec1ae93b2f274eb, 2, [], 1),
   (1, 4, 2, [], 2),
   (0, 0x2ef6b10a0d21175344bd65b7f5, 2, [(2, 2), (0x1a3f, 1), (0x2481b, 1), (0x1011af, 1)], 0),
   (1, 183, 2, [], 1),
   (0, 0xd037193b, 2, [(1693, 1), (0x1e4d, 1)], 0),
   (0, 0x57f145880b7, 2, [], 1),
   (0, 0x122e460372d9d1af1, 2, [], 1),
   (0, 0x64a125470b47d013c23303, 2, [], 1),
   (1, 43, 2, [], 1),
   (0, 0x5d5797b31, 2, [(0x47659, 1)], 0),
   (0, 0x2a133fd8c07188c9, 2, [], 1),
   (0, 0x1306c8882738e4695b3cff1, 2, [], 1),
   (1, 99, 2, [], 1),
   (0, 0x5783de2dc28c7, 2, [(0x9949, 1), (0x10643, 1)], 0),
   (0, 0x6dc5aa60c7510de2ed, 2, [], 1),
   (0, 0xb3ef2166e2b63c6317bb3, 2, [], 1),
   (1, 73, 2, [], 1),
   (0, 0x16887ac7, 2, [(67, 1), (0x32c9, 1)], 0),
   (0, 0x4d63b243, 2, [(0xcb71, 1)], 0),
   (0, 0xa2bd8ef0cbaf3, 2, [(0xc953, 1), (0x1b98f, 1)], 0),
   (0, 0xc4c9927c65893352b8e65, 2, [], 2),
   (1, 29, 2, [], 2),
   (0, 0x27c67ac3, 2, [(0xe761, 1)], 0),
   (0, 0x4f8cf587, 2, [], 1),
   (0, 0x41873cbf943, 2, [], 1),
   (0, 0x7dd91ba947bfae28e0b, 2, [], 1),
   (0, 0xa72458bcd34a934e4a69d, 2, [], 1),
   (0, 0x17811c7a8db67cb70276e15, 2, [], 1),
   (0, 0xc7c97211b48f241394f27b29, 2, [], 1),
   (1, 17, 2, [], 1),
   (0, 0xa2f2a66ea59, 2, [(0x5855, 1), (0xf5f9, 1)], 0),
   (0, 0x10f3fc56f7653b7a9ef49, 2, [], 1),
   (1, 5, 2, [], 1),
   (0, 0x101e8fad4992cb8fa9703b7cd6b, 3, [(5, 2), (7, 2), (0x1f065b, 1), (0x7f7107, 1)], 0),
   (1, 14, 2, [], 1),
   (0, 0x1d9c4e0b, 2, [(443, 1), (1307, 1)], 0),
   (0, 0x9f7b8bffa49a0e655a455, 3, [(3, 4), (11, 2)], 1),
   (1, 53, 2, [], 1),
   (0, 0x1319dfa478ba6b08bfc063, 2, [(0x22c158b, 1), (0x54d722d, 1)], 0),
   (1, 4, 2, [], 1),
   (0, 0x6181bd8ad, 2, [(0x13338af, 1)], 0),
   (0, 0x9bd2dae5, 2, [(0x101c6b, 1)], 0),
   (0, 0x854d6141e71, 2, [], 1),
   (0, 0xf358cf168c55559d, 2, [], 1),
   (1, 127, 2, [], 2),
   (0, 0x90b9b0355, 2, [(0x1811e9, 1)], 0),
   (1, 38, 2, [(587, 1), (0x2f3b8d, 1)], 1),
   (0, 0x1052d48b, 2, [(577, 1), (0x158f, 1)], 0),
   (0, 0x42f3bbc21f, 2, [], 1),
   (0, 0x65e5161d919963837be413, 2, [(3, 3), (7, 1)], 1),
   (0, 0x1c0f96972498bde7b59e4f3b9, 2, [], 1),
   (1, 67, 2, [], 1),
   (0, 0xb577c61cd, 2, [(0x9de0eb, 1)], 0),
   (1, 44, 2, [(7, 1), (23, 1), (53, 1), (0x1c4f, 1)], 1),
   (0, 0x181cbaa33, 2, [(229, 1), (2671, 1)], 0),
   (0, 0x67b066427, 2, [(0x2356eb, 1)], 0),
   (0, 0x25505acca88f, 2, [], 1),
   (0, 0x3fc4eb56b35d3b07dab9, 2, [], 1),
   (1, 6, 2, [], 2),
   (0, 0xdff2b9af0b, 2, [(0x1421, 1), (0x16f7, 1)], 0),
   (0, 0x11fd5604d, 2, [(613, 1), (3931, 1)], 0),
   (0, 0x3788b6445, 2, [(1229, 1), (0x1c8b, 1)], 0),
   (0, 0x7ce11bf469fe01183, 2, [], 2),
   (1, 148, 2, [], 2),
   (0, 0x6086410d3acbfc462edf29, 2, [(137, 1), (811, 1), (0x3277, 1), (0xd7e3f, 1)], 0),
   (1, 51, 2, [], 1),
   (0, 0x14ce693da1, 2, [(2719, 1), (0x7993, 1)], 0),
   (0, 0x284a2a09e07d0035e34b, 2, [(7, 1)], 1),
   (0, 0x4eb0da1b4a7424693fee7d, 2, [], 1),
   (1, 14, 2, [], 1),
   (0, 0x5a3dad4807, 2, [(0x6a65e6b, 1)], 0),
   (0, 0x46376b8b, 2, [(0x3dfbf5, 1)], 0),
   (0, 0x1bbcf240c3ae35, 2, [], 1),
   (0, 0x1bab9c295b33e81ef, 2, [], 1),
   (1, 49, 2, [], 2),
   (0, 0xb9d47d5d1, 2, [(0x6d5caf, 1)], 0),
   (0, 0x2241a3b2ac5, 2, [(0x8ba6a0b, 1)], 0),
   (0, 0x21e4d84520cc9303bf, 2, [], 1),
   (1, 5, 2, [], 2),
   (0, 0x2f7da347, 2, [(617, 1), (0x21a1, 1)], 0),
   (0, 0x1e92dd09, 2, [(0x15bdc5, 1)], 0),
   (0, 0x99d2e81549, 2, [], 1),
   (0, 0x86988b129ff, 2, [], 1),
   (0, 0x4e073191f1fbd55688221, 2, [], 2),
   (1, 23, 2, [], 1),
   (0, 0x3592dceb73, 2, [(919, 1), (2113, 1)], 0),
   (0, 0x27fece9cc497a3f1b9, 2, [], 1),
   (1, 5, 2, [], 1),
   (1, 182, 2, [(11, 1), (41, 1), (0x7b4f, 1), (0x7be9, 1), (0x10b5b, 1)], 0),
   (0, 0x1450289183, 2, [(0x1afb, 1), (0x50e3, 1)], 0),
   (0, 0x2bff967bfb809aeb, 2, [(0x3851b, 1), (0x406a3, 1)], 0),
   (1, 33, 2, [], 2),
   (0, 0x16546ab5f331d, 2, [(0x3079, 1), (0x914f, 1)], 0),
   (0, 0xd2cfbc904bf161ea877, 2, [], 1),
   (1, 71, 2, [], 1),
   (0, 0x1444729d, 2, [(0x10b25, 1)], 0),
   (0, 0x23c2243745, 2, [(3433, 1), (0x5e27d, 1)], 0),
   (0, 0x4784486e8b, 2, [], 1),
   (0, 0x6e576ea8dde1bf, 2, [], 1),
   (0, 0xf844b8fbf33bedd, 2, [], 1),
   (0, 0xe19d7f07267cf2d612bad1f, 2, [], 1),
   (1, 6, 2, [], 2),
   (0, 0x3e878ae7, 2, [(0x8202b, 1)], 0),
   (0, 0x1772d416b, 2, [], 1),
   (1, 32, 2, [(0x3a29d, 1), (0x1065b83, 1)], 1),
   (0, 0x166c10b4f, 2, [(0x56e61, 1)], 0),
   (1, 144, 2, [(2477, 1), (0x491d5, 1)], 1),
   (0, 0x1e4a847f537eb9add56142b61, 11, [(2, 5), (3, 4), (7, 2), (0x1c2b, 1), (0xad2c8d, 1)], 0),
   (1, 159, 2, [], 1),
   (1, 14, 13, [(2, 4), (3, 2), (11, 1), (89, 1), (653, 1), (0x1952b, 1), (0x271d51, 1)], 0),
   (0, 0x17e9cc1b, 2, [(0x3fc4caf, 1)], 0),
   (0, 0x2943b37d5cefe1b5916df4efe4ed, 2, [(1063, 1), (0x522145, 1)], 1),
   (1, 114, 2, [], 1),
   (0, 0x2831d1b61d, 2, [(2383, 1), (0x28f7, 1)], 0),
   (0, 0x12da7e31bfd245, 2, [], 1),
   (0, 0xa29c806d1675933, 2, [], 1),
   (0, 0x8ba9a7ab58a143243d33d4b, 2, [], 1),
   (1, 6, 2, [], 1),
   (0, 0x14ffacf113, 2, [(0x1b71c57, 1)], 0),
   (0, 0x31df3abc8d3, 2, [], 1),
   (0, 0x14d9a0ea5fd, 2, [(2, 2), (3, 1), (17, 1), (19, 1), (337, 1)], 0),
   (0, 0x1b28ae64d5fa1e69d, 2, [], 1),
   (1, 92, 2, [], 2),
   (0, 0x29a71d91, 2, [(0xde25f3, 1)], 0),
   (0, 0x36a74ab1508921, 2, [], 1),
   (0, 0x1f2289cfe2f04f8b3, 10, [(2, 1), (3, 1), (5, 1), (7, 2), (109, 1), (0xc803, 1)], 0),
   (1, 3, 2, [], 2),
   (0, 0xaddeb7a5f9, 2, [(0x121f, 1), (0x230b, 1)], 0),
   (1, 144, 2, [(0x10d351f, 1)], 1),
   (0, 0x306ea2c083eea9d75373, 2, [(7, 1), (17, 1), (0x1393, 1), (0x29d997, 1)], 0),
   (1, 16, 2, [], 1),
   (0, 0x2b33e33a0b502a4cbf, 2, [(61, 1), (0xb65f, 1), (0x8b5d7, 1)], 0),
   (1, 91, 2, [], 1),
   (0, 0x232ffb583, 2, [(0x1e85c9, 1)], 0),
   (0, 0x3789ce06e7068a5a4717957719, 2, [(5, 2), (97, 1), (409, 1)], 1),
   (0, 0x7cf60f8f87ceb74b1ff5104bf85, 2, [], 1),
   (1, 81, 2, [], 1),
   (0, 0x1854d5527c5bb, 2, [(139, 1), (197, 1), (0x160f, 1)], 0),
   (1, 49, 2, [(13, 1), (2593, 1)], 1),
   (0, 0xaba3ee8793, 2, [(0xc365aaf, 1)], 0),
   (0, 0x1108ab232497b095505df53e9, 2, [(31, 1), (331, 1)], 1),
   (0, 0x57e9fd43209be41ea108edfd24b5, 2, [], 1),
   (1, 20, 2, [], 1),
   (0, 0x416c52a49b8a63, 2, [(0x12d339, 1), (0x5ee638b, 1)], 0),
   (0, 0x7f9eadb5d8e912de3, 2, [], 1),
   (1, 76, 2, [], 1),
   (0, 0x17b9ce57d, 2, [(479, 1), (1373, 1)], 0),
   (0, 0x1de8a294ef46afc5, 2, [], 1),
   (0, 0x2cdcf3df66ea07a79, 2, [], 1),
   (0, 0x9e165e85653d3e2f6cd1db59, 2, [], 1),
   (1, 56, 2, [], 1),
   (0, 0x46e6e2f1857, 6, [(2, 1), (3, 2), (53, 1), (0x10bb, 1)], 0),
   (0, 0x990a58f31170d958a9, 2, [], 1),
   (1, 201, 2, [], 1),
   (0, 0x1e89f8bfd, 2, [(0x5381, 1), (0x7cd5, 1)], 0),
   (1, 53, 2, [(2417, 1), (0x3c3163d, 1)], 1),
   (0, 0x16c54607ab, 2, [(0xe5b99df, 1)], 0),
   (0, 0xb1a0257c33d3d5837, 2, [], 1),
   (0, 0x54601efcc4c6ad6cd397801cc3dc1, 2, [], 1),
   (1, 3, 2, [], 1),
   (0, 0x1dd09d31, 2, [(37, 1), (2161, 1)], 0),
   (0, 0xf91355daed, 2, [(0x1af8f, 1), (0x41aad, 1)], 0),
   (0, 0x166ece3d1411127bbf01777fa5d2b203, 2, [], 2),
   (1, 4, 2, [], 1),
   (0, 0x8f5d916b, 2, [(0xc9a82f, 1)], 0),
   (0, 0x369b865c3f10b2885, 2, [(11, 1), (557, 1), (0x14d9f5, 1)], 0),
   (1, 69, 2, [], 2),
   (0, 0x6d62298ca55daca42d, 5, [(3, 2), (59, 1), (0xa76878f, 1)], 0),
   (0, 0x9151057afc2a912010a96c3f13, 2, [], 1),
   (0, 0x76c779bac69dcb1f759e7bba8e47d, 2, [], 1),
   (1, 23, 2, [], 1),
   (0, 0x144de9cfb33, 2, [(0x70cec7, 1)], 0),
   (1, 91, 11, [(2, 4), (0x3d003, 1)], 1),
   (0, 0x193ab019, 2, [(0x5a54d, 1)], 0),
   (0, 0x4a34bab63b, 2, [(0x3209, 1), (0x5da3, 1)], 0),
   (0, 0x16d8f6035b3b502ad, 2, [], 1),
   (0, 0x128fe2b5c3e584e94aed336a75775, 2, [], 2),
   (1, 57, 2, [], 1),
   (0, 0x9153c0247, 2, [(0x2e356b, 1)], 0),
   (0, 0x2577978964f, 2, [], 1),
   (0, 0x211ca659ede69b, 2, [(11, 2), (149, 1), (0x4bb3, 1)], 0),
   (0, 0xa867b60d5ff2d853, 2, [], 1),
   (0, 0x17ae9599e17e266bad, 2, [], 1),
   (1, 145, 2, [], 2),
   (0, 0x4bbbf303, 2, [(0x2ed4af, 1)], 0),
   (0, 0xda28bcff, 2, [(0x76d3bd, 1)], 0),
   (0, 0x21a42c34ea87, 2, [], 1),
   (0, 0x2dfe747058a493, 2, [], 1),
   (0, 0x6d3c548ad286dd3, 2, [], 1),
   (0, 0xda78a915a50dba7, 2, [], 1),
   (0, 0x1fcf9c09d925e68e558adca97, 2, [], 2),
   (1, 82, 2, [], 1),
   (0, 0xd419218a347, 2, [(0x6719, 1), (0x4708f, 1)], 0),
   (0, 0x2cf939bcd4efb8b4d, 2, [], 1),
   (0, 0x10dd75a6cfd9e543cf, 2, [], 1),
   (1, 41, 2, [], 1),
   (0, 0x4a7671a61, 2, [(83, 1), (3761, 1)], 0),
   (1, 226, 2, [(2, 2), (7, 1), (0x73df, 1)], 1),
   (0, 0xaa4774691, 2, [(0x2add, 1), (0x152ff, 1)], 0),
   (1, 132, 2, [(0x1183, 1), (0x4e4ff7, 1)], 1),
   (0, 0x9cfc3b6a589838786188ea345, 2, [(7, 2), (0x2e7f, 1), (0x57a9, 1), (0x3f18b, 1)], 0),
   (1, 16, 2, [], 1),
   (0, 0x14a4f08bb67, 2, [(0x8aa06f, 1)], 0),
   (0, 0x237e7b365c4ef74a9, 2, [], 1),
   (0, 0xd4f6e34629d9cbbf7, 2, [], 1),
   (1, 4, 2, [], 1)]

def E802 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(0, 0x5f970ee45, 2, [(0x41c84c5, 1)], 0),
   (0, 0x4b6d31c0273, 2, [], 1),
   (0, 0x145eed7ad6ed640f, 2, [], 1),
   (0, 0xa2a5f020cc0f6ae7c5, 2, [], 1),
   (0, 0x280a537676fcc7bf1d03fd004438f1, 2, [], 1),
   (1, 72, 2, [], 1),
   (0, 0x116d52e1, 2, [(0xf7d9f, 1)], 0),
   (0, 0x2119e6abde5, 2, [], 1),
   (0, 0x7118056c3f1b2631, 2, [], 1),
   (0, 0x1a0910484aefe10ff674cba8f2a5, 2, [], 1),
   (1, 12, 2, [], 1),
   (0, 0x2b24184c3dad, 2, [(0xa10b, 1), (0x19bb9, 1)], 0),
   (0, 0x12eb967fffd48d4f, 2, [], 1),
   (0, 0x96b05c4e7b75f63b5605f, 2, [], 1),
   (1, 23, 2, [], 1),
   (0, 0x1789574719, 2, [(0x5bb1, 1), (0x2bcf1, 1)], 0),
   (0, 0x16cffdb7c91b3, 2, [], 1),
   (0, 0x47bf0f13ad, 2, [(0x31dec9, 1)], 0),
   (0, 0x1767560cdd8c9f905, 2, [], 1),
   (1, 4, 2, [], 2),
   (0, 0x9cc849229, 2, [(0x5804a6d, 1)], 0),
   (0, 0x3785c716e125a2f0610e34f1dc75, 2, [(61, 1), (239, 1), (1249, 1)], 1),
   (1, 37, 2, [], 1),
   (1, 43, 2, [(1619, 1), (0x15fd9, 1), (0x6b8f9, 1), (0x5df34a9, 1)], 0),
   (0, 0xfd8f07fd, 2, [(0x20651, 1)], 0),
   (0, 0x8d698cca81bf2434976ddc5e2e5f, 2, [(3, 2), (199, 1), (0x2419, 1)], 1),
   (1, 38, 2, [], 1),
   (0, 0x519f40e94127, 2, [(0xb45d77, 1)], 0),
   (0, 0x26cd650f, 2, [(0xa6b5, 1)], 0),
   (0, 0x4d9aca1f, 2, [], 1),
   (0, 0x7b6bced309a529f, 2, [], 1),
   (0, 0x1196f14ddb93e5e6105, 2, [], 1),
   (0, 0x232de29bb727cbcc20a1, 2, [], 1),
   (1, 23, 2, [], 2),
   (0, 0x4835015d7, 2, [(0x7b3bbe1, 1)], 0),
   (0, 0x5be80f162f8791fe0db130017147, 3, [(11, 1), (29, 1), (0x6343, 1)], 1),
   (1, 56, 2, [], 1),
   (0, 0x12d946a4d059, 2, [(0x24493ff, 1)], 0),
   (0, 0x30ce5acc02fc73f, 2, [], 1),
   (0, 0x12844a32a6a2077c6e1, 2, [], 1),
   (1, 16, 2, [], 1),
   (0, 0x2f8f6d6381131359b8655c4fc8b3, 2, [(0x11f75, 1), (0x255029, 1), (0x7f2e35d, 1)], 0),
   (1, 102, 2, [], 1),
   (0, 0x12163eb65f, 2, [(0x58fb7, 1)], 0),
   (0, 0x5186bd7ac25ac5af2a8a709, 2, [(2297, 1)], 1),
   (1, 188, 2, [], 1),
   (0, 0x11b0152c47, 2, [(79, 1), (0x299c9, 1)], 0),
   (0, 0x74e8463c17a822e7, 2, [], 1),
   (0, 0x3bec1711e89324e5bd5ad, 2, [], 1),
   (1, 71, 2, [], 1),
   (0, 0x1a94347b, 2, [(0x1af5f, 1)], 0),
   (0, 0xe4fb308fd051948a9f81bdb, 2, [(0x9af55f, 1)], 1),
   (1, 56, 2, [], 1),
   (0, 0x37ac9f2d, 2, [(73, 1), (0x438b, 1)], 0),
   (0, 0x21b2b20d748d3, 2, [(19, 1), (37, 1), (263, 1), (577, 1)], 0),
   (0, 0x5ab0ea2ed23b2b9a2cadcb, 2, [], 2),
   (1, 24, 2, [], 1),
   (0, 0x11255a0d, 2, [(1063, 1), (0x1d5d, 1)], 0),
   (0, 0x1ee250414ece3, 2, [], 1),
   (0, 0x303faf41070d3e1d1, 2, [], 1),
   (1, 134, 2, [], 1),
   (0, 0x7c12cd45, 2, [(0x15841, 1)], 0),
   (0, 0x1781fb3fdff482e73, 2, [(0x18656b, 1), (0x1a9bcf, 1)], 0),
   (1, 165, 2, [], 2),
   (0, 0x449e5c9e3, 2, [(0x50cfb3, 1)], 0),
   (0, 0x24d68cbeaff58d08143, 2, [(47, 1), (83, 1), (2579, 1), (0x529ed, 1)], 0),
   (1, 43, 2, [], 2),
   (0, 0x134fb2f67d, 2, [(0x3d38e75, 1)], 0),
   (0, 0x31123e7bac4fd0f5, 2, [], 1),
   (0, 0x20eaaadb5941c6d6af51a4d, 2, [], 1),
   (1, 60, 2, [], 1),
   (0, 0x1318280f5, 2, [(0x87c8395, 1)], 0),
   (1, 35, 2, [(1901, 1), (0x1ae3, 1), (0x1d21, 1)], 1),
   (0, 0x87250d435, 2, [(0xe9c38c9, 1)], 0),
   (0, 0x3f595e378d9, 2, [], 1),
   (0, 0x6e63f609, 2, [(0xb5bc7, 1)], 0),
   (0, 0xcefb6d50f, 2, [], 1),
   (0, 0xc0a33de750c8d4cb, 2, [], 1),
   (1, 83, 2, [], 2),
   (1, 72, 3, [(2, 5), (311, 1), (641, 1), (673, 1), (0x9883, 1), (0x16171, 1)], 0),
   (0, 0x2dae135cdfa046a3e67, 2, [(103, 1), (0x3b81, 1), (0x48e3f, 1)], 0),
   (1, 293, 2, [], 1),
   (0, 0x6e16c811, 2, [(0x11cacb, 1)], 0),
   (0, 0x187eb16172392e7b, 2, [], 1),
   (0, 0x2642e1af47f69a85e3b9bf, 2, [], 1),
   (0, 0x98df317d7a905ddf13bc5fc3ba4587, 2, [], 1),
   (1, 38, 2, [], 1),
   (0, 0x3f99ab77, 2, [(0x65c2abf, 1)], 0),
   (0, 0x41b5c6751c93, 2, [], 1),
   (1, 252, 3, [(2, 3), (131, 1)], 1),
   (0, 0x814ea71018bc9c65, 2, [(0x13d0d1, 1), (0x8042b9, 1)], 0),
   (0, 0xbc8ad8fa881d0bbc0e772e979237, 2, [], 1),
   (1, 4, 2, [], 1),
   (0, 0x5b6f8f998673c344a38d577e27cd, 5, [(5, 1), (53, 1), (2833, 1), (0x31b1, 1), (0x99a1cf, 1)], 0),
   (1, 95, 2, [], 1),
   (1, 4, 2, [(97, 1), (0x24d9, 1), (0x127a3, 1), (0x12ff5, 1), (0x18ebd, 1)], 0),
   (1, 157, 2, [(0x1b6b, 1), (0x2345, 1), (0x1881b, 1), (0x55b47, 1)], 0),
   (0, 0x8785b643, 2, [(0xedd4f, 1)], 0),
   (0, 0x124b92d5, 2, [(0x1fa551, 1)], 0),
   (0, 0x6f48babbaae599, 2, [], 1),
   (0, 0x406f5df882db034a5c89c409, 2, [], 2),
   (1, 63, 2, [], 1),
   (0, 0x5015581feef2d, 2, [(0xdf3d, 1), (0x16165, 1)], 0),
   (0, 0xf3c1558713a561dd4f, 2, [], 1),
   (1, 7, 2, [], 1),
   (0, 0x1307de365, 2, [(0x503203, 1)], 0),
   (0, 0x600a749a5270fee3, 2, [], 1),
   (0, 0x2a6c1e493a7251561cbd, 2, [], 1),
   (1, 29, 2, [], 1),
   (1, 76, 2, [(0xc7cc3, 1), (0x52197f7, 1), (0xa1df9dd, 1)], 0),
   (0, 0x4180caed, 2, [(0x1a09db, 1)], 0),
   (0, 0x11f803ff, 2, [(0x2feab55, 1)], 0),
   (0, 0x5fb09baba982b, 2, [(0x286e007, 1)], 0),
   (0, 0x5099330b178f973a8edfd, 2, [], 2),
   (1, 44, 2, [], 2),
   (0, 0x1a1fb8b3c8d462358d992d3d6f31, 2, [(0x26729b, 1), (0x8c2b05, 1), (0x58b6ad3, 1)], 0),
   (0, 0x687ee2cf235188d63664b4f5bcc5, 2, [], 1),
   (1, 44, 2, [], 1),
   (0, 0x29156bda94a3, 2, [(0xf67f, 1), (0x68e6f, 1)], 0),
   (0, 0x1470a579b2bc74695729, 2, [], 1),
   (0, 0x69aaacf1d5958573193af3fed99, 2, [], 1),
   (1, 44, 2, [], 1),
   (0, 0x95678e9037, 2, [(0xed8b, 1), (0x12247, 1)], 0),
   (0, 0xaf0d983a7f1, 2, [(2207, 1), (0x7621, 1)], 0),
   (0, 0x3caff686478ccd, 2, [], 1),
   (0, 0x834d357fc60dc2087, 2, [], 1),
   (1, 101, 2, [], 2),
   (0, 0x29f0644e3ce2cf06de57af33ce3, 5, [(3, 4), (617, 1), (0x2875, 1), (0x4255, 1), (0x77c5, 1)], 0),
   (0, 0x206df64fcf6c917d9ba56565db0b75d, 2, [], 1),
   (1, 14, 2, [], 1),
   (0, 0x7439c38635d, 2, [(2647, 1), (0x5455, 1)], 0),
   (0, 0x18840b874dd, 2, [(0xc67549, 1)], 0),
   (0, 0xe50967bcf5f96e1d15, 2, [], 1),
   (1, 49, 2, [], 2),
   (0, 0x1f851843f1, 2, [(0x224f, 1), (0xfadf, 1)], 0),
   (0, 0x1bf1de536157de80b, 2, [], 1),
   (0, 0x1db0fc38976d5c68bb1, 2, [], 1),
   (0, 0x2bebc0a1888509cde910cab6259, 2, [], 1),
   (1, 35, 2, [], 1),
   (0, 0x1bbdafe7, 2, [(0x14e13, 1)], 0),
   (1, 107, 2, [(97, 1), (0x23c5, 1), (0x2171f, 1)], 1),
   (1, 13, 3, [(2, 3), (5, 2), (587, 1), (0x1273, 1), (0x36bb, 1), (0x27cb009, 1)], 0),
   (0, 0x3a23e7a7, 2, [(0xd4a091, 1)], 0),
   (0, 0xf548d61ff5eb, 2, [], 1),
   (1, 24, 13, [(3, 3), (7, 2), (379, 1)], 1),
   (0, 0x39b4fa4b, 2, [(61, 1), (0x56d5, 1)], 0),
   (0, 0x2c2e8fa16d, 2, [], 1),
   (0, 0x145507a257, 2, [(0x3d1863, 1)], 0),
   (0, 0x7de4fee510f1f, 2, [], 1),
   (0, 0x6356b120bf5ee77, 2, [], 1),
   (0, 0x2ad22c9657be0ecf7d7, 2, [], 1),
   (1, 92, 2, [], 2),
   (0, 0x48d46e613f56fc07, 2, [(0x1a05, 1), (0x1c8b, 1), (0x21c7, 1)], 0),
   (0, 0x43cc59ff8f49d94c9, 2, [(79, 1), (1789, 1), (0x2119d, 1)], 0),
   (1, 29, 2, [], 2),
   (0, 0x4faeaef13, 2, [(0x63340d, 1)], 0),
   (1, 13, 2, [(0xe75bf, 1), (0x283d3d1, 1)], 1),
   (0, 0x1c156d23d05, 2, [(0x1b69ab1, 1)], 0),
   (1, 123, 2, [(31, 1), (0x2c941, 1)], 1),
   (0, 0x42097c91, 2, [(929, 1), (3923, 1)], 0),
   (0, 0x42925163, 2, [(47, 1), (0x4297, 1)], 0),
   (0, 0x7b194f3e703, 2, [], 1),
   (0, 0xf11030daa351a0d6f, 2, [], 1),
   (0, 0x5e0d03fd7736c787479e13, 2, [], 1),
   (1, 12, 2, [], 2),
   (1, 51, 2, [(0x1169, 1), (0x3912095, 1), (0x80c1eb3, 1)], 0),
   (1, 83, 5, [(5, 1), (7, 1), (11, 1), (29, 1), (31, 1), (257, 1), (0x1cb7, 1), (0x344cfff, 1)], 0),
   (0, 0xc72e3b5d, 2, [(281, 1), (0x19a3, 1)], 0),
   (0, 0xe01402c8b, 2, [], 1),
   (0, 0x1258707b, 2, [(97, 1), (3733, 1)], 0),
   (0, 0x63e3496fb6b, 2, [], 1),
   (1, 77, 2, [], 2),
   (0, 0xeb692bf6ff8f, 2, [(0x400265, 1), (0x9ceae9, 1)], 0),
   (1, 73, 3, [(2, 7), (0x14bd, 1)], 1),
   (0, 0x332fd7e6d, 2, [(61, 1), (0x1f01, 1)], 0),
   (0, 0x137dab841c0e494f843b1c9, 2, [(97, 1), (107, 1)], 1),
   (0, 0x689c7e8f0e94ad78c7b5434cf, 2, [], 1),
   (0, 0x5a4205b1adb4872b954e84710193, 2, [], 1),
   (1, 105, 2, [], 1),
   (0, 0xd4dd903296829, 2, [(0x6bcaad5, 1)], 0),
   (0, 0x282830e6a2edd31e7a8ea19, 2, [], 1),
   (1, 281, 2, [], 1),
   (0, 0x50eaac23, 2, [(0x817779d, 1)], 0),
   (0, 0xa1d55847, 2, [], 1),
   (0, 0xc7785b06d324b, 2, [(0x4bb0b73, 1)], 0),
   (0, 0x51b7d88d293d6a54ab43, 2, [], 1),
   (1, 60, 2, [], 2),
   (0, 0x1ad0a346f, 2, [(0x2acdbd, 1)], 0),
   (0, 0x7075b0b916337d, 2, [], 1),
   (1, 18, 3, [(2, 8), (17, 1)], 1),
   (0, 0xb39c19007, 2, [(0x41c4d, 1)], 0),
   (0, 0x3418e6b5, 2, [(227, 1), (0x1aab, 1)], 0),
   (0, 0x63b7a99673, 2, [], 1),
   (1, 77, 2, [], 2),
   (0, 0x7ed05c71, 2, [(59, 1), (0x60bf, 1)], 0),
   (0, 0x56ea152944de7, 2, [], 1),
   (0, 0x7c61f8c28ab2b225c72c4d8c2a95319, 2, [(3, 2), (439, 1)], 1),
   (1, 37, 2, [], 1),
   (0, 0x2b909e67beb, 2, [(0x2c66a53, 1)], 0),
   (0, 0x2a3a7f1ebd18353d4497, 2, [], 1),
   (1, 44, 2, [], 1),
   (0, 0x331d0b2cb, 2, [(0x9c755, 1)], 0),
   (0, 0x663a16597, 2, [], 1),
   (1, 69, 2, [(2851, 1), (0xeddf97, 1)], 1),
   (0, 0x2dfc599c6f, 2, [(463, 1), (0x157f, 1)], 0),
   (0, 0x5bf8b338df, 2, [], 1),
   (1, 111, 2, [(277, 1), (0x1dd16d, 1)], 1),
   (0, 0x519edd925, 2, [(5, 3), (71, 1), (463, 1)], 0),
   (0, 0xb1b130decb68f0f1, 3, [(2, 4), (17, 1), (3167, 1), (0x7a27, 1)], 0),
   (0, 0x58d8986f65b478789, 2, [], 1),
   (0, 0x18791478224db6b5a49953, 2, [], 1),
   (1, 77, 2, [], 2),
   (0, 0x23e8db07f9253732852f, 2, [(599, 1), (0x46a9, 1), (0x2bd695, 1)], 0),
   (1, 48, 2, [], 1),
   (0, 0x16d11aaa39, 2, [(349, 1), (0x2d56f, 1)], 0),
   (0, 0x1c32cd2ab7ac986740389, 2, [(29, 1), (67, 1), (127, 1), (0x1e266b1, 1)], 0),
   (1, 38, 2, [], 2),
   (0, 0x1ed2d75a3, 2, [(0xe0a679, 1)], 0),
   (0, 0x5e637c71115005d765, 2, [(0x4a7ff5, 1), (0x1bf0e15, 1)], 0),
   (1, 82, 2, [], 2),
   (0, 0x5281f16d7, 2, [(0x11dea25, 1)], 0),
   (1, 5, 2, [(19, 1), (3019, 1), (0xb8e85, 1)], 1),
   (0, 0x6c9c426f81bc72a854c98da9403249, 2, [(0x14d71, 1), (0x73063, 1), (0xdfb43, 1), (0xeb919, 1)], 0),
   (1, 91, 2, [], 1),
   (0, 0xfffb581a077, 2, [(1657, 1), (0x85489, 1)], 0),
   (1, 16, 2, [(0x1093, 1), (0xc8cf, 1)], 1),
   (0, 0x5c858b8b5847bf91, 2, [(163, 1), (179, 1), (0x178c9, 1)], 0),
   (0, 0x430aa51e3b240ebf45172f1f4b, 2, [], 1),
   (0, 0x592733f6b810faa209fc4a488a22b3903, 2, [], 1),
   (1, 5, 2, [], 1),
   (0, 0x31c5c3f1, 2, [(461, 1), (599, 1)], 0),
   (0, 0xebe3b37ff37, 2, [(0x266c093, 1)], 0),
   (1, 19, 2, [], 2),
   (0, 0x6116c44c09d8d, 2, [(0xff49, 1), (0xaeed5, 1)], 0),
   (1, 87, 7, [(2, 4), (3, 1), (13, 1), (17, 1)], 1),
   (0, 0xc725d0eb, 2, [(0x2ff9, 1), (0xb11f, 1)], 0),
   (0, 0xd5315dacf2db, 2, [], 1),
   (0, 0x3dfd29f64adcbecc82eb, 2, [], 1),
   (0, 0x743aaeadcc5de5bf7578b, 2, [], 1),
   (1, 16, 2, [], 1),
   (0, 0x3a4a187d191, 2, [(733, 1), (0x103d, 1)], 0),
   (0, 0xb42fefcf, 2, [(0x1ace1, 1)], 0),
   (0, 0x39e10c44dae577d, 2, [], 1),
   (0, 0xcd366f1886dd13874c69, 2, [], 1),
   (0, 0x403f607c72e0cb066b7dc84aae820a67, 2, [], 2),
   (1, 24, 2, [], 1),
   (0, 0x2ff1be5515db, 2, [(0x3de9d01, 1)], 0),
   (1, 12, 3, [(2, 3), (11, 1), (19, 1), (67, 1), (103, 1)], 1),
   (0, 0x4c67251993ac33faa59da3c3, 2, [(1229, 1), (0x1625, 1), (0x12c1f, 1), (0x321fb, 1)], 0),
   (0, 0x130a4452dbb90e041a7dc4eb7c65, 2, [], 1),
   (1, 14, 2, [], 1),
   (0, 0x14e777af3, 2, [(79, 2), (0xfadf, 1)], 0),
   (0, 0x1a28fd235f3, 2, [(0x3b02247, 1)], 0),
   (0, 0x3b08e22e78db3e6ed3, 2, [], 1),
   (1, 87, 2, [], 2),
   (0, 0x64668c69462d6c9c4575, 2, [(1277, 1), (0x70ab, 1), (0x1576d, 1)], 0),
   (0, 0x1367d562ae18a5ce579b6d23573d1, 2, [], 1),
   (1, 39, 2, [], 1),
   (0, 0x3200e1b283, 2, [(0xc18b, 1), (0x17015, 1)], 0),
   (0, 0x60ece96d, 2, [(127, 1), (0x96a7, 1)], 0),
   (0, 0x6201a75660f8c72131bbcb5, 5, [(2, 2), (3, 4), (103, 1)], 1),
   (1, 12, 2, [], 2),
   (0, 0xf716936b293e93e19, 2, [(2039, 1), (0x1faf, 1), (0x769f, 1)], 0),
   (0, 0xba60b799070c8d82760a0364e1, 2, [], 1),
   (1, 38, 2, [], 1),
   (0, 0x1c7e1c7d, 2, [(0x23c165, 1)], 0),
   (0, 0x92303d0949663, 2, [], 1),
   (0, 0x261395b3ca58c04e4f, 2, [], 1),
   (1, 51, 2, [], 1),
   (0, 0xa275859fd, 2, [(0x1d4b, 1), (0xf6eb, 1)], 0),
   (1, 4, 3, [(2, 3), (5, 1), (7, 2), (53, 1), (0x2bffd, 1)], 1),
   (0, 0xd88907ad, 2, [(0x1bda3, 1)], 0),
   (0, 0x2411330b4cd5, 2, [], 1),
   (1, 78, 5, [(2, 3), (0x1f373, 1)], 1),
   (0, 0x2c61acf4a6b, 2, [(0x344ac47, 1)], 0),
   (0, 0xc8c1d45aaa003, 2, [], 1),
   (0, 0xade4fe142f, 2, [(0x26396cb, 1)], 0),
   (0, 0x1460d5c65d83, 2, [], 1),
   (0, 0x3cdd8a1b9f5647c8f, 2, [], 1),
   (1, 118, 2, [], 2),
   (0, 0x3013e93e698b38f4e028ea654d, 2, [(1951, 1), (3911, 1), (0xaa15, 1), (0xcdce1, 1)], 0),
   (1, 37, 2, [], 1),
   (0, 0xc93469be11d5c7b79, 3, [(2, 3), (1667, 1), (0x58737b, 1)], 0),
   (0, 0x649a34df08eae3dbc9, 2, [], 1),
   (1, 132, 2, [], 1),
   (0, 0x13c843e7, 2, [(613, 1), (0x10c9, 1)], 0),
   (0, 0x176b0a6a2890fe90ba6697d2114e1, 2, [(0x11da1, 1), (0xc1261, 1)], 1),
   (1, 4, 2, [], 1),
   (0, 0x30b720f5, 2, [(0x15a6b95, 1)], 0),
   (0, 0xf58b36fb, 2, [(0x106c7, 1)], 0),
   (0, 0xaf7f8329eb99, 2, [(0x827b, 1), (0x35789, 1)], 0),
   (0, 0x63dd1cf5ffbadadb351127b, 2, [], 2),
   (1, 23, 2, [], 2),
   (1, 16, 5, [(2, 4), (23, 1), (1801, 1), (0x25b96a3, 1), (0x7e83e0f, 1)], 0),
   (0, 0x2964b59b3f6d6be1b33bca23af, 2, [(0x3b35763, 1), (0xe09c62d, 1)], 0),
   (1, 24, 2, [], 1),
   (0, 0xa22d2440ff, 2, [(0x246bb9, 1)], 0),
   (0, 0x1a01b862f5, 2, [(0xbf96cd7, 1)], 0),
   (0, 0x625681362e69, 2, [], 1),
   (0, 0x3bdfa73fdb15d20f, 2, [], 1),
   (0, 0x1a2a5d3707de292c4e3, 2, [], 1),
   (1, 17, 2, [], 2),
   (0, 0x1e6f35705, 2, [(0x132da9, 1)], 0),
   (0, 0x6f23c21a5f82223b125dca36b5, 2, [(31, 1), (0x45d9, 1)], 1),
   (0, 0x107f4ecfea2d5114c4b9ec041edf, 2, [], 1),
   (1, 166, 2, [], 1),
   (0, 0x23123c3fe6ce5, 2, [(0x3ba1517, 1)], 0),
   (1, 60, 2, [(181, 1), (1063, 1)], 1),
   (0, 0x17b8bbb7, 2, [(263, 1), (0x247d, 1)], 0),
   (0, 0xcf3c9baf927ca66476c1, 2, [(3361, 1), (0x38dd, 1), (0x104bf, 1)], 0),
   (0, 0x11cf35611696b64ca23497, 2, [], 1),
   (0, 0xe1667b94c5e37339e4e99719, 2, [], 1),
   (1, 4, 2, [], 2),
   (0, 0x393bbc45, 2, [(0x4c4fa5b, 1)], 0),
   (1, 188, 2, [(0x771b, 1), (0x2a5b64f, 1)], 1),
   (0, 0x32917f75f, 2, [(0x9cf5b, 1)], 0),
   (0, 0x69225be590a855d14d, 2, [(2, 2)], 1),
   (0, 0x39f510e8ed5ecc4f0192b, 2, [], 1),
   (0, 0x29fd614b1a0d6b18e93044809f4885, 2, [], 1),
   (1, 83, 2, [], 1),
   (0, 0x2ab1eb67, 2, [(491, 1), (3271, 1)], 0),
   (0, 0x69d5c55e1772689bea802551551, 2, [(257, 1), (1949, 1), (0x2029, 1)], 1),
   (1, 3, 2, [], 1),
   (1, 5, 2, [(0x130df5, 1), (0x6232c9, 1), (0x5d2d583, 1)], 0),
   (0, 0xefa883b7fc3, 2, [(0x1040e55, 1)], 0),
   (0, 0x17b1b82785, 2, [(0x123d0d, 1)], 0),
   (0, 0x9b45157cc968ef, 2, [], 1),
   (0, 0x1759e3bb444a47f19, 2, [], 1),
   (0, 0x910f8c1db63b62a3cf50eae91d003e5, 2, [], 2),
   (1, 44, 2, [], 1),
   (0, 0x1210a093, 2, [(491, 1), (3631, 1)], 0),
   (1, 82, 2, [(0x20d71, 1), (0x302819, 1)], 1),
   (0, 0x64be98921db, 2, [(0x30fcb71, 1)], 0),
   (0, 0x46bb5d9e09c032213dbe9, 2, [], 1),
   (1, 44, 2, [], 1)]

def E902 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(0, 0x8590b839b, 2, [(0xc48287b, 1)], 0),
   (0, 0x3bb9ee3920db65b, 2, [], 1),
   (0, 0x47643ec049463f8c7, 2, [], 1),
   (0, 0x32fb382c43315c9047feab3735, 2, [], 1),
   (1, 49, 2, [], 1),
   (0, 0x1bc5aa84d, 2, [(0x3d7f5, 1)], 0),
   (1, 67, 2, [(179, 1), (0x51d115b, 1)], 1),
   (0, 0x3b8a05439, 2, [(1613, 1), (0x2fe7, 1)], 0),
   (0, 0x1c5054a41deb3f867, 2, [], 1),
   (0, 0xfdfa644998df5ef741e1c5, 2, [], 1),
   (0, 0x14465d99b8229cc0f6b82fb6ba038b9, 2, [], 1),
   (1, 13, 2, [], 1),
   (0, 0x22b895796cb764a85c32d, 2, [(0x29fb15, 1), (0x59d197, 1)], 0),
   (1, 14, 2, [], 1),
   (0, 0xfa67c1a3, 2, [(509, 1), (0xe9a1, 1)], 0),
   (0, 0x9664ed339, 2, [(163, 1), (0x6d3f, 1)], 0),
   (1, 3, 2, [(59, 1)], 2),
   (0, 0x14bc73a39b, 2, [(0x1580a9b, 1)], 0),
   (1, 178, 2, [(1871, 1), (0x4ed7, 1)], 1),
   (0, 0x3caff00b7e1d, 2, [(3779, 1), (0x438bf, 1)], 0),
   (0, 0xfec6e134ac21ecc6977, 2, [], 1),
   (0, 0x8957356664ca49a30da27, 2, [], 1),
   (0, 0xe8e09357c2ded0a42dda7290d, 2, [], 1),
   (1, 4, 2, [], 1),
   (0, 0x138e8e3bb, 2, [(0x81625, 1)], 0),
   (0, 0xaa26c6865950f, 2, [], 1),
   (1, 92, 2, [(89, 1), (509, 1)], 1),
   (0, 0x453644ea681095, 2, [(41, 1), (107, 1), (0x11179, 1)], 0),
   (0, 0xc45e7875f, 2, [(0xc5ea4d1, 1)], 0),
   (0, 0x4b2c2a1d25f, 2, [], 1),
   (0, 0x69b61b38fd599, 2, [], 1),
   (0, 0x3407a1660cb214f, 2, [], 1),
   (0, 0x16134e4bb62a3527e983, 2, [], 1),
   (1, 13, 2, [], 2),
   (0, 0x4352f51aac57, 2, [(0x12bf, 1), (0x4c99, 1)], 0),
   (0, 0xaca7ccd199badf2edf555a197d99acd, 2, [(5, 2), (11, 2), (97, 1)], 1),
   (1, 69, 2, [], 1),
   (1, 90, 2, [(3, 2), (2683, 1), (0x4f87, 1), (0x8c27, 1), (0x51780d, 1)], 0),
   (0, 0x16865729a76c622f83e4cec187, 2, [(53, 1), (277, 1), (0x1ceb5, 1), (0xf283d, 1)], 0),
   (0, 0x8af686d8904e5db59738a5b45bb677, 2, [], 1),
   (1, 105, 2, [], 1),
   (0, 0x1ca433355fd, 2, [(0x2abb, 1), (0xe9a83, 1)], 0),
   (0, 0x3948666abfb, 2, [], 1),
   (1, 69, 3, [(2, 4), (1621, 1), (0x1efd, 1)], 1),
   (0, 0xcb9340239, 2, [(0x1809d49, 1)], 0),
   (0, 0x13bf3aea1, 2, [(281, 1), (0xd157, 1)], 0),
   (0, 0x132d050a0a724bb3, 2, [], 1),
   (0, 0x265ed555576733f8ecd, 2, [], 1),
   (0, 0x4877c46f00b6719b38d99b67f167f, 2, [], 2),
   (0, 0x38afaf67d44eb65dab3837d00e958d7d, 2, [], 1),
   (1, 6, 2, [], 1),
   (0, 0xf6fc80fc0ad4b1547f77, 2, [(487, 1), (3631, 1), (4013, 1), (0x16e1, 1)], 0),
   (1, 32, 2, [], 1),
   (0, 0x1cf00852d, 2, [(0x4a14903, 1)], 0),
   (0, 0xa39dfb3505287, 2, [(1171, 1), (0xe5c6f, 1)], 0),
   (0, 0x43bf6a03f422be7, 2, [], 1),
   (0, 0x3b477cc3759e66a3, 2, [], 1),
   (0, 0x544ce34ebdeda89960eb, 2, [], 1),
   (1, 69, 2, [], 2),
   (0, 0xb4d05f4fcf, 3, [(3, 5), (0xb9ae9, 1)], 0),
   (0, 0x879c477bdb5, 2, [], 1),
   (1, 143, 3, [(2, 3), (0xbb135, 1)], 1),
   (0, 0x151906bd8d, 2, [(0x91a1b, 1)], 0),
   (0, 0x124d41991ad3cbf3a75, 2, [], 1),
   (1, 49, 2, [], 1),
   (0, 0xc7809fc32fe7, 2, [(0x2069, 1), (0x41ddf, 1)], 0),
   (1, 139, 2, [(0x36e1d, 1)], 1),
   (0, 0x1185e0fdf51b9, 2, [(0x87fbb, 1), (0x95785, 1)], 0),
   (0, 0x1603a054eb21c25c06b551b9, 2, [], 1),
   (1, 68, 2, [], 1),
   (0, 0x4e21708e59eb, 2, [(0xf29a73, 1)], 0),
   (0, 0x316cfec10d, 2, [(0x43929ef, 1)], 0),
   (0, 0x12bb5b80349862c59, 2, [], 1),
   (0, 0xab81f7ff469f8fd815a54448d88fa1, 2, [], 2),
   (1, 166, 2, [], 1),
   (0, 0x1a21385b, 2, [(0x1cd93, 1)], 0),
   (0, 0x6c5d3721f, 3, [(149, 1), (3769, 1)], 0),
   (1, 4, 2, [(29, 1), (31, 1)], 2),
   (0, 0x55b56fbb9fadb7b7bc40e92b611, 2, [(0xa7bf, 1), (0x51821, 1), (0x17ca53, 1)], 0),
   (1, 18, 2, [], 1),
   (0, 0x236a3a55, 2, [(1231, 1), (1801, 1)], 0),
   (0, 0x721ce05ff45ec8ecab5, 2, [(3, 2), (67, 1)], 1),
   (1, 7, 2, [], 1),
   (0, 0x1809d99771, 2, [(0x1da5ef, 1)], 0),
   (0, 0x13b8147e3ab3, 2, [], 1),
   (0, 0x4adcc33606817115b, 2, [], 1),
   (0, 0xc65bebc1d56902202a652c5d, 2, [], 1),
   (1, 87, 2, [], 1),
   (0, 0x1f8343de2fd, 2, [(0x373fd3f, 1)], 0),
   (0, 0x219ec26c9d89, 2, [(0x45ca71d, 1)], 0),
   (0, 0x2ca6da384139f5, 2, [], 1),
   (0, 0x230a437b3f8936ac4ee69fd327, 2, [], 2),
   (1, 54, 2, [], 1),
   (0, 0x3a501543, 2, [(0x453b5, 1)], 0),
   (1, 87, 2, [(199, 1), (1123, 1), (1553, 1), (0x6109, 1)], 1),
   (0, 0x1a64ca80c64388b, 2, [(0x31b61, 1), (0xc960b, 1)], 0),
   (0, 0x26f6598f28ad217f0f9, 2, [], 1),
   (1, 209, 2, [], 1),
   (1, 140, 2, [(0x12713, 1), (0x265fd, 1), (0x362dcb, 1), (0x8b8b8d, 1)], 0),
   (0, 0xf1b3cbad, 2, [(0x5dc04f, 1)], 0),
   (0, 0x32818a5ca74671fc0a69101b, 2, [(7, 1), (0x560f, 1)], 1),
   (0, 0xd11e6d45275e1b2f388131b3742ce69, 2, [], 1),
   (1, 139, 2, [], 1),
   (0, 0x12879c6b, 2, [(0x32437, 1)], 0),
   (0, 0x943ce359, 2, [], 1),
   (1, 165, 13, [(2, 7), (199, 1), (1289, 1), (1301, 1)], 1),
   (0, 0x45e2db93, 2, [(0xe22d, 1)], 0),
   (0, 0x32b28e7c9e9d5, 2, [], 1),
   (0, 0x70bb8b569bb34e25, 2, [], 1),
   (0, 0x964e847cad918206d0efb777, 2, [], 1),
   (1, 5, 2, [], 1),
   (0, 0x4f33855f, 2, [(61, 2), (389, 1)], 0),
   (0, 0x4eb392bc6df852d466da1c2eaa43b19, 2, [(0x24dd, 1), (0x7f8d1, 1)], 1),
   (1, 12, 2, [], 1),
   (0, 0x1181f507, 2, [(0x8c0fa83, 1)], 0),
   (0, 0x3dce033ef7a1a4d, 2, [(2699, 1), (0x23d5, 1), (0x35dd, 1)], 0),
   (0, 0xa1cf456cce8920895c9cd0fae1a5, 2, [], 2),
   (0, 0x64d0a3c14aae6fc59533b4344f964d9, 2, [], 1),
   (1, 82, 2, [], 1),
   (1, 54, 3, [(2, 2), (7, 2), (23, 1), (41, 1), (59, 1), (197, 1), (2467, 1), (0x7e22495, 1)], 0),
   (0, 0x1a1b2229, 2, [(0x3436445, 1)], 0),
   (0, 0x179915e183, 2, [(0x3db8f2f, 1)], 0),
   (0, 0x478938e1df7bde84ca840fe29ef90389, 2, [], 2),
   (1, 17, 2, [], 1),
   (0, 0x315f9f4f1e2a1916e006eee5f0e65, 2, [(0x21137, 1), (0x13703f, 1), (0x2f975ff, 1)], 0),
   (1, 69, 2, [], 1),
   (0, 0x62c50949, 2, [(0x2d1c9, 1)], 0),
   (0, 0x2893665c6c1ddd, 2, [], 1),
   (0, 0xa210e8bc9d980fdbd21c329, 2, [], 1),
   (1, 118, 2, [], 1),
   (0, 0x52cce1df, 2, [(277, 1), (0x89f5, 1)], 0),
   (0, 0xd5ef0083, 2, [(0x29033, 1)], 0),
   (1, 82, 2, [(61, 1)], 2),
   (0, 0x17b0e66b, 2, [(0x521b, 1)], 0),
   (0, 0x15a0aa19663d, 2, [], 1),
   (1, 4, 3, [(2, 3), (29, 1), (439, 1), (2647, 1)], 1),
   (0, 0x2565135377, 2, [(0x2d8443, 1)], 0),
   (0, 0x8640a17d7e1c48ef3, 2, [], 1),
   (1, 83, 2, [], 1),
   (0, 0x1aac91597bd, 2, [(1013, 1), (0x1ada3, 1)], 0),
   (0, 0xae07a3ae6bc63, 2, [(2927, 1), (3803, 1), (0x1f39, 1)], 0),
   (0, 0x4142dd61686a53, 2, [], 1),
   (0, 0x5705f25fd526674628f63, 2, [], 1),
   (1, 127, 2, [], 2),
   (0, 0x110edf8d4c5, 2, [(653, 1), (0x3c095, 1)], 0),
   (0, 0xae5f1803, 2, [(0x7f8a4f, 1)], 0),
   (0, 0x1dc8bfebd62e7, 2, [], 1),
   (0, 0x9e401138de0edbb501, 2, [], 1),
   (1, 69, 2, [], 2),
   (0, 0x31b57ed7, 2, [(0x1fdd1, 1)], 0),
   (0, 0x81c459e05, 2, [(3919, 1), (0x1417d, 1)], 0),
   (0, 0x2071167815, 2, [], 1),
   (0, 0x7d2395723decb14ecb, 2, [], 1),
   (1, 168, 2, [], 2),
   (0, 0x123938eff05f7, 2, [(23, 1), (227, 1), (0x17cb, 1)], 0),
   (0, 0x670d03b7c6de254ccbb, 2, [], 1),
   (1, 105, 2, [], 1),
   (0, 0x27a0dda3, 2, [(2389, 1), (0x3c65, 1)], 0),
   (0, 0x3fc50ef7da595, 2, [(0x152b, 1), (0x53563, 1)], 0),
   (0, 0xadcf39a983e5009f59, 2, [], 1),
   (0, 0x1696f76936fb85cc1c0332ec7ed, 2, [], 1),
   (1, 48, 2, [], 2),
   (0, 0x4a7762d8b024a8a75d50b, 2, [(563, 1), (0x3c53, 1), (0x2a0e03, 1)], 0),
   (1, 33, 2, [], 1),
   (0, 0x3332a06fb5, 2, [(499, 1), (0xe29d, 1)], 0),
   (0, 0x1332fc29e3f, 2, [], 1),
   (0, 0xd8b1336a5e857d94c31, 2, [], 1),
   (0, 0x471300566441224f566ac644d4d8b, 2, [], 1),
   (1, 89, 2, [], 1),
   (0, 0xd07b36739a009fd, 2, [(0x29dd9, 1), (0xa1ddf, 1)], 0),
   (0, 0x876d6a5ffe5, 2, [(0xbde7c7, 1)], 0),
   (0, 0x5326a4ccb9c441b75, 2, [], 1),
   (0, 0xaf65839fd7d9fa9eacd, 2, [], 1),
   (1, 35, 2, [], 2),
   (0, 0x16a6b3fb5, 2, [(193, 1), (2111, 1)], 0),
   (0, 0x2d4d67f6b, 2, [], 1),
   (0, 0x526c926d8f55e4683cc214edab, 2, [(59, 1), (0x11bc9, 1)], 1),
   (1, 71, 2, [], 1),
   (0, 0x5f4b363b, 2, [(0x597b9, 1)], 0),
   (0, 0x496cb388f5d, 2, [], 1),
   (0, 0x1436c10cc7c4e5b0ef650d, 2, [], 1),
   (1, 144, 2, [], 1),
   (0, 0xaa51a57b3fa1, 10, [(2, 5), (3, 7), (389, 1)], 0),
   (0, 0xea304389777d7, 2, [], 1),
   (0, 0x751821c4bbbeb9, 2, [], 1),
   (0, 0x29b6d0414e231efcfcc89, 2, [], 1),
   (1, 33, 2, [], 1),
   (0, 0x13b638c57cf65d, 2, [(7, 1), (151, 1), (0x11f89, 1)], 0),
   (1, 95, 2, [(281, 1), (983, 1)], 1),
   (0, 0xe6d937a5, 2, [(0x586f9, 1)], 0),
   (0, 0x6163a3799d, 2, [], 1),
   (0, 0x2bbfc26fa1871, 2, [], 1),
   (0, 0xf616a5b3ec97bb, 2, [], 1),
   (0, 0xcd935d3e74c5a463f91, 2, [], 1),
   (1, 3, 2, [], 1),
   (0, 0x39bc0233, 2, [(983, 1), (0x1073, 1)], 0),
   (0, 0x1e93f9522ee3, 2, [], 1),
   (0, 0xae26c1f60f08d7, 2, [], 1),
   (0, 0x12ee2303e2dcde3cd65, 2, [], 1),
   (0, 0xe622f75571965aeaaedcf240c33, 2, [], 1),
   (1, 36, 2, [], 1),
   (0, 0x937862446ec80f, 2, [(3301, 1), (0xf6a73, 1)], 0),
   (0, 0x4a9f4ab5f761b3e2fd3add09, 2, [], 1),
   (1, 150, 2, [], 1),
   (0, 0x339f171a3, 2, [(0x36fa1b, 1)], 0),
   (0, 0xe1d8051293, 2, [], 1),
   (0, 0x1c3b00a2527, 2, [], 1),
   (0, 0x21a0a0f2da8158e7f7, 2, [], 1),
   (0, 0x39fc55fddd8cd6c3a10675c5, 2, [], 1),
   (0, 0x1cecfb360219987876e991b954002587d97, 2, [], 1),
   (1, 8, 2, [], 1),
   (0, 0x18fe986d, 2, [(0xdc49, 1)], 0),
   (0, 0x5b39a713, 2, [(0xf344683, 1)], 0),
   (0, 0x9fa4e4615, 2, [], 1),
   (0, 0x13f49c8c2b, 2, [], 1),
   (1, 89, 2, [(0x8821, 1)], 2),
   (0, 0x63ed6f275b, 2, [(0x18c59b, 1)], 0),
   (0, 0x5b952cda54f82f, 2, [(0x701f, 1), (0x6ae59, 1)], 0),
   (0, 0x1365387dd16500a05baf11d, 2, [], 1),
   (1, 44, 2, [], 2),
   (0, 0x1730f94d, 2, [(691, 1), (0x3d19, 1)], 0),
   (0, 0x5cc3e535, 2, [], 1),
   (0, 0x11f80dcb, 2, [(0x1304b, 1)], 0),
   (0, 0x8528f166a99f, 2, [], 1),
   (0, 0x15c52674ef32e4976f9e069, 2, [], 2),
   (1, 88, 2, [], 1),
   (0, 0x67053e8dc65a21db542bc07fd89, 2, [(41, 1), (47, 1), (631, 1), (1049, 1), (0xee1fe8d, 1)], 0),
   (1, 76, 2, [], 1),
   (0, 0x5a6c18bd7, 2, [(0xae2b, 1), (0x1626b, 1)], 0),
   (0, 0x186985f7, 2, [(0xc34c2fb, 1)], 0),
   (0, 0x8b9b761c89, 2, [], 1),
   (0, 0x345a4c4ab37, 2, [], 1),
   (1, 51, 2, [], 2),
   (0, 0x1477804a5, 2, [(0x5753347, 1)], 0),
   (0, 0x13df1049a00765, 2, [(193, 1), (0x9a4b9, 1)], 0),
   (0, 0x6cabe112a3287059, 2, [], 1),
   (0, 0x2830640b7d1a1e657003b, 2, [], 1),
   (1, 77, 2, [], 2),
   (0, 0x18556f319, 2, [(0x150b9e7, 1)], 0),
   (0, 0x9397f1c6f, 2, [(0x529c45, 1)], 0),
   (1, 121, 2, [], 2),
   (0, 0x5bbf91030d, 2, [(0x11a1d, 1), (0x1396f, 1)], 0),
   (0, 0xb77f22061b, 2, [], 1),
   (0, 0x12a2e9749ebf, 2, [], 1),
   (0, 0xf38cd38b6865, 3, [(7, 3), (0x81ebf, 1)], 0),
   (0, 0xf93c065b67fb32682f, 2, [], 1),
   (1, 186, 2, [], 2),
   (0, 0x9c8c7fc42b, 2, [(0x139d, 1), (0x1eab5, 1)], 0),
   (0, 0x18b1e1bf8fd077, 2, [], 1),
   (0, 0x46105ca44b18ad, 2, [(0x60f5, 1), (0x6bcb7, 1)], 0),
   (0, 0x3ba9eee3e7f30353, 2, [], 1),
   (0, 0xb82c701132c68f63ccf261a0df72b, 2, [], 2),
   (0, 0xb20c15a6e0522c86bf1521998183e35d5, 2, [], 1),
   (1, 13, 2, [], 1),
   (0, 0x1254ed38b, 2, [(23, 2), (157, 1)], 0),
   (0, 0x1ff9a34243d, 2, [(0x2a5ab5f, 1)], 0),
   (0, 0x5dde43516449b44b1f27, 2, [], 1),
   (0, 0x276788744fc06c9e34f0c8211, 2, [], 1),
   (1, 73, 2, [], 2),
   (0, 0x833e09318f633ffa4323, 2, [(71, 1), (0x224b, 1), (0x114ded7, 1)], 0),
   (0, 0xa92df7d9e2d5f0789a8b1f, 2, [], 1),
   (0, 0x7aa2b453cf2ff8ca4c76acbeaf, 2, [], 1),
   (1, 7, 2, [], 1),
   (0, 0x23b162599a91949d3527269, 2, [(7, 2), (1231, 1), (0x12df, 1), (0x96287, 1)], 0),
   (1, 3, 2, [], 1),
   (0, 0x8d686d3629, 2, [(0x6ea173, 1)], 0),
   (0, 0x11ad0da6c53, 2, [], 1),
   (0, 0x8d686d36299, 2, [], 1),
   (0, 0x1eb32166bab550fea51def4d7e877, 2, [(29, 1), (743, 1)], 1),
   (1, 20, 2, [], 1),
   (0, 0x48d4234545d809de39f, 2, [(23, 1), (1249, 1), (0xf41d19, 1)], 0),
   (1, 63, 2, [], 1),
   (0, 0x712b311b, 2, [(1303, 1), (0x293f, 1)], 0),
   (0, 0xd0fc82ee9c5, 2, [], 1),
   (0, 0x1a1f905dd38b, 2, [], 1),
   (0, 0xd4b98275310bfc3661499, 2, [], 1),
   (1, 182, 2, [], 1),
   (0, 0x17be74f5, 2, [(0xa8d895, 1)], 0),
   (0, 0x396fa896875, 2, [(1069, 1), (0x7ef5f, 1)], 0),
   (0, 0xca6efbd408ec58766f7, 2, [], 2),
   (0, 0x575c8e509ccbd31b388e7319, 2, [], 1),
   (1, 87, 2, [], 1),
   (0, 0x22253b19d1, 2, [(0x11d1, 1), (0x5a3b, 1)], 0),
   (1, 107, 2, [(0x19ab, 1), (0x1ed6b79, 1)], 1),
   (0, 0x14754647, 2, [(59, 1), (0x149f, 1)], 0),
   (0, 0x5e3a3d581fc7b7334199, 2, [(919, 1), (1459, 1), (0x27e3023, 1)], 0),
   (0, 0xb0ad33053b9677801afef, 2, [], 1),
   (1, 43, 2, [], 2),
   (0, 0x6910d57f71, 2, [(97, 1), (0x2b199, 1)], 0),
   (0, 0x8a5619868bc1de6fb22447, 2, [(449, 1), (1451, 1), (0x178d, 1), (0xb3b33, 1)], 0),
   (1, 29, 2, [], 2),
   (0, 0x467fad6d, 2, [(0xbe7a1, 1)], 0),
   (0, 0xde68fa6b, 2, [(0x1257d55, 1)], 0),
   (1, 4, 2, [(127, 1), (821, 1)], 2),
   (1, 33, 2, [(149, 1), (0x1fb5, 1), (0x253d, 1), (0xc297b, 1), (0x152d05, 1)], 0),
   (0, 0x874f716df964722a51b91a8b7a811, 2, [(0x1140b, 1), (0x2abccb, 1), (0x750ee3, 1)], 0),
   (1, 61, 2, [], 1),
   (0, 0x38697db7, 2, [(0x13e451, 1)], 0),
   (0, 0x69c5cbb721, 2, [], 1),
   (0, 0x783f97a87, 2, [(0x16bc3c7, 1)], 0),
   (0, 0x70aae2546e2f6b, 2, [], 1),
   (0, 0x254f0c2eac951e76f9f, 2, [], 1),
   (1, 150, 2, [], 2),
   (0, 0x4f99ce5e7, 2, [(0x1e3bf03, 1)], 0),
   (0, 0x9a1371570341d, 2, [], 1),
   (0, 0xd3dabbd7a47a7f, 2, [], 1),
   (1, 33, 2, [(7, 1), (67, 1), (181, 1)], 1),
   (0, 0x2f74551d461eb3a2095325457, 2, [(3037, 1), (0x4919, 1), (0xa794e53, 1)], 0),
   (0, 0x25ce5cb6a14ee1e183908bf99eb35b, 2, [], 1),
   (1, 3, 2, [], 1),
   (1, 37, 2, [(1367, 1), (1579, 1), (0x74e1, 1), (0x126c17, 1), (0x1855d5, 1)], 0),
   (0, 0x3286b10278267210aebe33, 2, [(0x1e73e4f, 1), (0x1eb2801, 1)], 0),
   (1, 177, 2, [], 1),
   (0, 0x259af9039, 2, [(257, 1), (0x615b, 1)], 0),
   (0, 0x3def5c5e7e0b, 2, [], 1),
   (0, 0x20576ac80cf, 2, [(0x859f885, 1)], 0),
   (0, 0xb0a4447ab3d0b86403, 2, [], 1),
   (0, 0x2e3afdec1d0fa0422cc91, 2, [], 1),
   (1, 3, 2, [], 2),
   (0, 0xa55d799dc8d, 2, [(0x42d89f1, 1)], 0),
   (0, 0x3ad034e519d62f3eec6b3, 2, [], 1),
   (0, 0x495b6c0da6390a97599554936d, 2, [], 1),
   (1, 299, 2, [], 1),
   (0, 0x1cf3fa73d, 2, [(0x3826bef, 1)], 0),
   (0, 0xfbff71f81129640a0f2ea8d5f1cd1, 13, [(2, 4), (59, 1), (307, 1), (1481, 1)], 1),
   (1, 35, 2, [], 1),
   (0, 0x16ce3b726435, 2, [(2593, 1), (0x243af, 1)], 0),
   (0, 0x13c947dace416d2af, 2, [], 1),
   (0, 0x45208dbd82480ee2f44928e41, 2, [], 1),
   (1, 91, 2, [], 1),
   (0, 0x9eee524f, 2, [(2377, 1), (0xc72d, 1)], 0),
   (0, 0xcf6ff99635db, 2, [(0xdec5cc9, 1)], 0),
   (0, 0x10f3080aad0a711333d68b7, 2, [], 1),
   (1, 51, 2, [], 2),
   (0, 0x22f95379, 2, [(0x1750e25, 1)], 0),
   (0, 0x26f0b3534404a619, 2, [(0x1570171, 1), (0x2ae1dc9, 1)], 0),
   (0, 0x1d34867e73037c92d, 2, [], 1),
   (0, 0x25c8c0e1d4a3b2dad68f5b828c87d, 2, [], 2),
   (1, 16, 2, [], 1),
   (0, 0x3bd15142d, 2, [(107, 1), (0x37df, 1)], 0),
   (0, 0xbc5505d85af, 2, [], 1),
   (0, 0x32586cfd7526ea1cf2c31f1a0f0001885, 2, [(0x4ea8e3, 1)], 1),
   (1, 91, 2, [], 1),
   (0, 0xd0a622ef5, 2, [(251, 1), (1609, 1)], 0),
   (0, 0x156b6f4db6ea0cabd537f, 2, [(71, 1), (233, 1), (0x5a6f6a7, 1)], 0),
   (0, 0xce2a0f4c008cb9f5e43a67, 2, [], 1),
   (1, 6, 2, [], 2),
   (0, 0x923eb14ac89, 2, [(0x2cf3105, 1)], 0),
   (1, 32, 5, [(2, 3), (0x5297a01, 1)], 1),
   (0, 0x268ac38d, 2, [(0x2531, 1), (0x4253, 1)], 0),
   (0, 0xc171b63a4f7, 2, [], 1),
   (0, 0x658a1006db726b, 2, [], 1),
   (0, 0xa5005a0b2499edf, 2, [], 1),
   (1, 88, 3, [(13, 1), (173, 1)], 1),
   (0, 0x7c38a9abd, 2, [(0x5953e47, 1)], 0),
   (0, 0x438f8d7dfcebae63f0e2e97079, 2, [(0x17e57, 1)], 1),
   (1, 17, 2, [], 1),
   (0, 0x5f5994ba5225, 2, [(0x1244fb1, 1)], 0),
   (0, 0xb32d8492a57d94a9, 2, [(41, 1), (79, 1), (2083, 1), (0x5117, 1)], 0),
   (0, 0x49fee413e2231baaa761b, 2, [], 1),
   (1, 73, 2, [], 2),
   (0, 0x1a9d6388c1b, 2, [(0xcd585d, 1)], 0),
   (0, 0xa39a0ea3a7b9bfb, 2, [(113, 1), (157, 1), (0xd74d, 1)], 0),
   (0, 0x19a0afef0ed40ed0f7f, 2, [], 1),
   (1, 23, 2, [], 2),
   (0, 0x23dc1c595, 2, [(0x2f234f, 1)], 0),
   (0, 0x28ce222151d077f, 2, [], 1),
   (0, 0xf4d4ccc7eae2cfb, 2, [], 1),
   (0, 0x434dffcb753219d803, 2, [], 1),
   (0, 0x15a9573a96f6b125cfcd2cd, 2, [], 1),
   (0, 0x23c3e44e347be96e6888e946a095, 2, [], 1),
   (1, 48, 2, [], 1),
   (0, 0x10d4f19fd, 2, [(43, 1), (1907, 1)], 0),
   (0, 0x13b3c1f438d09, 2, [], 1),
   (0, 0xb0c6f190d4ddbd94427362249cf6ae15b, 2, [(0x347ec3, 1)], 1),
   (1, 29, 2, [], 1)]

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

end A233307Part

open A233307Part in
theorem OMA.solution : OMA.R_oeis_a233307_R1.H1 := by
  intro n h1 h2
  obtain ⟨k, hok, hp⟩ := all_good n h1 h2
  simp only [okF, decide_eq_true_eq] at hok
  unfold valF at hp
  rw [← qtab (n - k) (by omega), ← ptab k (by omega)] at hp
  exact ⟨k, hok.1, hok.2, hp⟩
