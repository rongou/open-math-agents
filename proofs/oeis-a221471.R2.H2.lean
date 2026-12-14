import OMAReductions.R_oeis_a221471_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a221471.lean (author @deetilya)
-- The declarations below are copied verbatim from that merged proof (whose header credits the proof to @PythonProgrammer77, PR #191456,
-- and the opposite-parity descent LucasDescent to @PythonProgrammer77), trimmed to the dependency closure of
-- LucasDescent.opposite_small; the public declarations that reductions/oeis-a221471.R2.lean already declares (identical text) are omitted.



namespace OMA.A221471
open S_oeis_a221471
open scoped goldenRatio

end OMA.A221471

namespace LucasDifferences
open OMA.S_oeis_a221471
open scoped goldenRatio

end LucasDifferences

namespace LucasDifferences
open OMA.S_oeis_a221471

end LucasDifferences

namespace LucasDifferences
open OMA.S_oeis_a221471

end LucasDifferences

namespace LucasDifferences
open OMA.S_oeis_a221471

end LucasDifferences

namespace LucasDifferences
open OMA.S_oeis_a221471

end LucasDifferences

namespace OMA.A221471
open S_oeis_a221471
open scoped goldenRatio

end OMA.A221471

namespace LucasDescent
open OMA.S_oeis_a221471 OMA.A221471

def quickL (n : ℕ) : ℤ :=
  let p := Nat.fastFibAux n
  2*(p.2:ℤ)-p.1

theorem quickL_eq (n : ℕ) : quickL n = L n := by
  simp only [quickL,Nat.fastFibAux_eq]
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ =>
    change 2*(Nat.fib ((n+1)+2):ℤ)-(Nat.fib (n+2):ℤ)=L (n+1)+L n
    rw [Nat.fib_add_two (n:=n+1)]
    push_cast
    change 2*(Nat.fib (n+2):ℤ)-(Nat.fib (n+1):ℤ)=L (n+1) at h₁
    have hf : (Nat.fib (n+2):ℤ)=(Nat.fib n:ℤ)+(Nat.fib (n+1):ℤ) := by exact_mod_cast Nat.fib_add_two (n:=n)
    linarith

structure Probe where
  modulus : ℕ
  period : ℕ
  mask : ℕ
deriving Inhabited

def Probe.valid (p : Probe) (T : ℕ) : Bool :=
  decide (0<p.modulus ∧ 0<p.period ∧ p.period∣T) &&
  decide (quickL p.period ≡ 2 [ZMOD (p.modulus:ℤ)]) &&
  decide (quickL (p.period+1) ≡ 1 [ZMOD (p.modulus:ℤ)]) &&
  (List.range p.modulus).all fun x => p.mask.testBit (x*x%p.modulus)

def Probe.test (p : Probe) (i j : ℕ) : Bool :=
  p.mask.testBit (((quickL (i%p.period)-quickL (j%p.period))%(p.modulus:ℤ)).toNat)

theorem Probe.necessary {p : Probe} {T i j : ℕ} {m : ℤ}
    (ok : p.valid T=true) (eq : m^2=L i-L j) : p.test (i%T) (j%T)=true := by
  simp only [Probe.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hp,hP,hT⟩,h₀⟩,h₁⟩,hm⟩ := ok
  have h := lucas_square_modulus hP (by simpa only [quickL_eq,show L 0=2 by rfl] using h₀)
    (by simpa only [quickL_eq,show L 1=1 by rfl] using h₁) eq
  let x := (m%(p.modulus:ℤ)).toNat
  have hx : (x:ℤ)=m%(p.modulus:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have lt : x<p.modulus := by
    have hu := Int.emod_lt_of_pos m (show (0:ℤ)<p.modulus by omega)
    omega
  have bit := List.all_eq_true.mp hm x (List.mem_range.mpr lt)
  have hh : x*x%p.modulus = ((L (i%p.period)-L (j%p.period))%(p.modulus:ℤ)).toNat := by
    change (m%(p.modulus:ℤ))^2%(p.modulus:ℤ) = _ at h
    rw [← hx] at h
    rw [← h,pow_two,←Int.natCast_mul,←Int.natCast_emod,Int.toNat_natCast]
  rw [hh] at bit
  simpa only [Probe.test,quickL_eq,Nat.mod_mod_of_dvd _ hT] using bit

def validStage (P k : ℕ) (prev next : List (ℕ×ℕ)) (ps : List Probe) : Bool :=
  ps.all (fun p => p.valid (P*k)) &&
    prev.all (fun z => (List.range k).all fun a => (List.range k).all fun b =>
      let i := z.1+P*a
      let j := z.2+P*b
      decide (i%2=j%2) || !(ps.all fun p => p.test i j) || next.contains (i,j))

theorem stage_sound {P k i j : ℕ} {m : ℤ} {prev next : List (ℕ×ℕ)} {ps : List Probe}
    (hk : 0<k) (even : 2∣P*k) (base : (i%P,j%P)∈prev)
    (ok : validStage P k prev next ps=true) (hp : i%2≠j%2) (eq : m^2=L i-L j) :
    (i%(P*k),j%(P*k))∈next := by
  simp only [validStage,Bool.and_eq_true] at ok
  obtain ⟨pv,h⟩ := ok
  have hi := List.all_eq_true.mp h _ base
  have hbj := List.all_eq_true.mp hi _ (List.mem_range.mpr (Nat.mod_lt (i/P) hk))
  have z := List.all_eq_true.mp hbj _ (List.mem_range.mpr (Nat.mod_lt (j/P) hk))
  dsimp only at z
  rw [←Nat.mod_mul,←Nat.mod_mul] at z
  have hp' : (i%(P*k))%2 ≠ (j%(P*k))%2 := by simpa only [Nat.mod_mod_of_dvd _ even] using hp
  have tests : (ps.all fun p => p.test (i%(P*k)) (j%(P*k))) = true := by
    apply List.all_eq_true.mpr
    exact fun p h => Probe.necessary (List.all_eq_true.mp pv p h) eq
  simpa [hp',tests,List.contains_iff_mem] using z

end LucasDescent

namespace LucasDescent
open OMA.S_oeis_a221471
def base1 : List (ℕ×ℕ) := [(0,0)]
def base12 : List (ℕ×ℕ) := [(0,1), (2,11), (3,2), (3,10), (4,5), (5,0), (5,4), (5,8), (8,5), (10,11), (11,2), (11,10)]
def filters12 : List Probe := [
  ⟨8,12,0x13⟩,
  ⟨5,4,0x13⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem stage12 : validStage 1 12 base1 base12 filters12=true := by decide +kernel
def base24 : List (ℕ×ℕ) := [(0,1), (2,23), (3,2), (3,10), (3,14), (3,22), (4,17), (5,0), (5,4), (5,12), (5,20), (8,5), (11,2), (11,22), (16,5), (17,12), (20,17), (22,23)]
def filters24 : List Probe := [
  ⟨9,24,0x93⟩,
  ⟨16,24,0x213⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem stage24 : validStage 12 2 base12 base24 filters24=true := by decide +kernel
def base48 : List (ℕ×ℕ) := [(0,1), (2,47), (3,2), (3,14), (3,34), (3,46), (4,41), (5,0), (5,4), (5,44), (8,5), (11,2), (11,46), (17,12), (17,36), (27,2), (27,14), (27,34), (27,46), (40,5), (44,41), (46,47)]
def filters48 : List Probe := [
  ⟨23,48,0x5335f⟩,
  ⟨32,48,0x2030213⟩,
  ⟨7,16,0x17⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem stage48 : validStage 24 2 base24 base48 filters48=true := by decide +kernel
def base144 : List (ℕ×ℕ) := [(0,1), (2,143), (3,2), (3,142), (4,137), (5,0), (5,4), (5,140), (8,5), (11,2), (11,46), (11,98), (11,142), (17,12), (17,36), (17,60), (17,84), (17,108), (17,132), (44,137), (46,47), (46,95), (48,1), (50,47), (51,62), (51,82), (52,89), (56,53), (59,50), (59,94), (75,2), (75,142), (88,53), (92,89), (94,47), (96,1), (98,47), (98,95), (100,137), (101,44), (101,100), (123,62), (123,82), (136,5), (140,137), (142,143)]
def filters144 : List Probe := [
  ⟨19,18,0x30af3⟩,
  ⟨107,72,0x27816ea9821633397be6a897e1b⟩,
  ⟨17,36,0x1a317⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem stage144 : validStage 48 3 base48 base144 filters144=true := by decide +kernel
def base720 : List (ℕ×ℕ) := [(0,1), (2,719), (3,2), (3,718), (4,713), (5,0), (5,4), (5,716), (8,5), (11,2), (11,718), (17,12), (17,708), (712,5), (716,713), (718,719)]
def filters720 : List Probe := [
  ⟨41,40,0x1b382b50737⟩,
  ⟨541,90,0x175267de4e15711a690ef22343f3a49f19f7ec4c529fce872a8146d19f2db506a0b00341582b6d3e62d8a055385cfe528c8dfbe63e4973f0b113dc259623aa1c9ef992bb⟩,
  ⟨11,10,0x23b⟩,
  ⟨241,240,0x1fba6a35a231798f24257c4cba0e12fd21c174c8fa9093c67a3116b15977f⟩,
  ⟨181,90,0x1717e2151bcfb266b4947840878a4b59937cf62a11fa3b⟩,
  ⟨61,60,0x1713e6940a59f23b⟩,
  ⟨31,30,0x121d47b7⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem stage720 : validStage 144 5 base144 base720 filters720=true := by decide +kernel
def base5040 : List (ℕ×ℕ) := [(0,1), (2,5039), (3,2), (3,5038), (4,5033), (5,0), (5,4), (5,5036), (8,5), (11,2), (11,5038), (17,12), (17,5028), (5032,5), (5036,5033), (5038,5039)]
def filters5040 : List Probe := [
  ⟨911,70,0x112460c742911b13a211d9256478a031edd494257a7d64d2768606f90dc004f07adf6b335c72158332f8d2ee32830e6097f28d17d5578bad714a2e1554174eb016f98f3eb388b4e0b33e57b1c5332904a1f0dffc4f609f9e91b4d941a15bd6d44873fae1d95b6477ba372776bd1cf9db77f⟩,
  ⟨631,630,0x131f12ba16089f9d4678018593aec7b2716c3a8041178472c25a9cecb16fda4d2b537ca11f9dd1557446077ac1352b4da40972c8c6a5bcb1de177dfea3c971b21c8a365e7fe19d4606ef97a2b70737⟩,
  ⟨503,1008,0x421580736c4156a4b28a1640777399d25da0dc59d123c31503a7f6e1a93c7b21c36a78901a3f573c3b7465c4fa45b4663111fd97aeb2da957dc931fe57bdf⟩,
  ⟨167,336,0x425492235d61d181f63b23907e7479453bb6d5bdf⟩,
  ⟨1009,126,0x1ffaeb37a73938aa64ec3a482b537235e0d6f6c12a71c215637d9929bc203dcfa503c8a6f8a6c11d2665fd4e943418cde068af9e1b09771e3b8125502ace93ff25cd502a920771e3ba4361e7d4581ecc60b0a5cafe9992e20d947d944f0297cef010f65266fb1aa10e39520dbdac1eb13b2b504970dc9954727397b35d7ff⟩,
  ⟨83,168,0x26873a80b1372fea31e9b⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem stage5040 : validStage 720 7 base720 base5040 filters5040=true := by decide +kernel
def base55440 : List (ℕ×ℕ) := [(0,1), (2,55439), (3,2), (3,55438), (4,55433), (5,0), (5,4), (5,55436), (8,5), (11,2), (11,55438), (17,12), (17,55428), (55432,5), (55436,55433), (55438,55439)]
def filters55440 : List Probe := [
  ⟨5281,528,0x1fbf6abcb3777ac23c7cf8a8be63d1757fc1ee83bf1222122eb5a57ed90dad88baab841ab6b2052a2fed5c2065751d6126f769db21cdebf28e1846da779f46062f32732f10c54b3639b72c7514c8723563aef69d9f806001b5dce8985a89a01834a3bca9a75acb39201f838ee77ab86607a44a15c0a38b30f8ff5ba8d1e545f136a96c35f93d67ad1842c59cd32928f07a5a39ed36c1e88d5d97c344a9256d88f17f22a3e9f64e9e1afb1015e501111f3d9e8e93b7524e45da67521e20111a0478d6602e2f93674b60a8da76c72c2f4870551bee406e53a2f5acee377e54f0b515af31c4d73019dac417342a063d3d53ea46eea8de2b2657980fb0dc859efc196da33308b6d12cdebe586bddb0bf32881e14c523d48e0a93c86862083217e810ee749e316f4ea69d2cb2c45ef352439d8b9f49efd07dc0c2624820ccb7ce4202e859ffb96037613fa61efde197f21bb01a77fe685d0109cfb4cc1049190c0ef82fde4be746e7092b3de88d34d2e595cbda31e4b9dc205fa1304118584f2541c4af128ca1e04533f436ef5869f5ecd22db4433316da60fde684ec37c067a99351ec55dd895f2af2f18150b3a08d6e6033ac8e33d6a2b43ca9fbb1dcd6bd1729d809df62a8384bd0d38db96c541b4b9b27d1d019ac7881622011e12b996e89c92bb725c5e6f3e222029ea0237d61e5c9be5f1513fa3c46da92548b0fa6eac45e0db2de7169783c52532ce68d0862d79af27eb0da55b23e8a9e2c576bfc7c3347140ea148978198757b9dc707e012734d6b9654f714b060164568645ceeb6001807e6e5bdd71ab1384ca2b8d3b671b34a8c23d33933d1818be7b96d8861c53f5ece136e5bbd921ae2ba9810eadfd1528135b56087557446d6c26dfa96b5d1211123f705de0ffaba2f19f4547cf8f10d7bbb34f55bf7f⟩,
  ⟨991,198,0x131b439a354b83c90a7235ded10eb08255893f490a23e7e9f25744ec8b549008622790c60ebf3093509c5d1bad3efd87aa0c627f6170fdb481cf6761d655559479190c7ed240f17901b9cfaa1e40834a2745c6f536f3028f9cf61bb9eff6d52ec8dd15b068183baf6d036e55bef28f748453b1af6c3e2d53a63d2737⟩,
  ⟨2311,2310,0x131b029a154997cd163331d6d63aa1a357291a0a4a07e278f33c5ed98d13d81f236e1c86028c45d9218d157fe8186b90ae1e4ab567a8f387c5f2534ee6c147fb484a2df916a0912c0019d0f03026a7924d4785e216727afba99042853d9a82509cfd13ed74cc9e322d3bdcc5fb5f943ee426aa4c234f21e9bd6de013742bfb9a71c534894ce3efd7077d885592161df555504797b655ee411f140838cd6ed35c71a6202bd137f84942687b0d3bcdaa9bd883d605205cc4234bb386ccd1483740c6f5bea6435ebdf66a20a1b197b85e1d4db61a9bf3f0f467ffcb76fa97604baded201d7c988d35b05c1e30ea1952ad878af629e7e801574e7b645dcebf9ec7893b07e4374e6485c330e1b81fadafa76b153a7aa394947333974c166d57a6bf2737⟩,
  ⟨89,44,0x1b3c3b902a6b59502770f37⟩,
  ⟨9901,66,0x1716e21c1a9fb16fa0dcf01486e60855dbf8256957fbb668eb0d0b5ff8ab7764349515ba9b761df236141084971f19f90dc6ed36ac82211555f8c9d356574f6e8678f676a3608499b1c3460bb464138ed75eb77ff6e9aa28e753e453e5f014b6bd313e4d5d66c758cc7dae8adfe2f367762005b869a42696365b361639121d48ba1a10a8061b565d9bc25fadeb2da4e4d2b46f923a0fa990c27f1e2aa2d5ac192306704dd207544116584df4c89b99a94f1626c10f7b33d51f6503fee728930cc13387e7841f2d3325265f0c6a4371e96d2a1130884ca9d865454b9847c74a13121bceeafe3195fb1db49f6bda19f30bd61b61d6960ab75bc5b6f6dff43729a981cae0cbb2b8c9affa1af196664b3071a5942acf7054dd750986cc318e7d5b3827dcc62f0950b79f818bfc55ddf4e7a87e9f0152f51ec899cb9d37349c7aa1b28a93ea0f57fb7921638fbf07772a3ff7a75e24ab283002796cbce085a1a0dcf37c06b31b9e0c3aa2ed560197c7c07632b4465a36fe81504c4f129df8e3c3e9287fe696c4ab004f44ae3ba016c87682878f63ce5e3547b87a0d8b7b9246b51cf3486298cfe3a7d6e8bdea683d99b074ab1e272a763885e0bf6e556e123dcfa693f7dee0c07c0c4d9d100f97f5f2644597a431c63ca0021dc471cea0f502d6adc0230be4d35aa5370db75bb9ddc60224907e61961d17186450563a975788b588b1ebf57c991bac2cd4c6c8d5ad7ca1c84150dae49d57a0b25a0f0b2dd6c3fe43b5cf74a72acd8c394216ff777875665266edb4fe09383ec2b0a80a5466709290bfda00602d6a5e9956f9e232e88211b005fee4a8d1446f6670617446681f01cdba5018f103eae723c94767a40979b8a4f139d5f023c602976ce03e05988ba18399bd88a2c549dfe803621045d311e7daa65e95ad018016ff425243998a94054350df07241fcb6dd99299ab87bbbfda10a70c6cd5394bbceb709ff0daed343c1693417aae49d6c2a084e14fad6ac4d8cacd0d76264fabf5e3446b447aba571a8289863a2e1a619f82491018eee776bb6c3b2956b2c9f43100ed5ad02bc15ce388ee10014f18e3097a688993ebfa7c022e6c8c0f80c1defbf2597cef121daa9dbf41e8471b95391e354b83666f0595ef45daf971fcc65184b3ce2b589277b46c178778ab1e9cf1bc78505b84da01771d48bc803548da59ff8525f0f1c7ee523c8c82a05fdb16988b531b80f8fa601aadd1570c1e7633580fb3cec1616841cf4da790030535491eb97bff153bb83f7c71a127b7fabc15f2545361578e4b3b2e74e644de2bd2a03e5f8579cbeeea8ff4607e7b42a43d18cef90736af9c630cd8642baeca83bcd50a69638334999a63d617fd64c75374c1d4e065653b0bfedbdb68f6bb541a5ae1b61af433e616f5be4b6e37ea631fd5dcf6123214b8f88674a8a986e54c844322152da5e3b0958c3e9929332d3e0879f87320cc324539dff029be2af337bc20d91a3ca5667644cbec869a208ab812ec839831260d6ad1551e3f90c2657c17127d8b52c9c96d35ed7e90f66e9ab6180542161744ae12271a1b369b1a5909658768011bb9b3d1fed45d6f8cc6b8d9aeac9f232f5b4a03e9f289f2b9c51565dbffbb5ebadc72098b7418b0e3664841b15b9bc7985dbcba9ab2e4c7eaaa21104d5b2dd8ec27e63e3a48420a1b13ee1bb6576a2a4b09bbb547feb42c35c59b77faa5a907f6ea8419d84a03cec17da37e560e11da3b⟩,
  ⟨307,88,0x348e2f17f215b9d410f2ac9920290c9eb8fb11a7720e286cf6bfb66cab0f7d46257b0170b8ed3⟩,
  ⟨881,176,0x1b3d2f9823bf1e41356a3ef95eb58159289de2207ab7ba19dba73cde50599b4862425e8ab0207111ab376cba2e301e0b8e7b61e96e82ceb5cd05da5e1b79c741e031d174dbb3562238103545e909184b666829ecf3976e6177b578111ee4526a06b5ea7df15ab209e3f71067d2f37⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem stage55440 : validStage 5040 11 base5040 base55440 filters55440=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem base_sieve {i j : ℕ} {m : ℤ} (hp : i%2≠j%2) (eq : m^2=L i-L j) : (i%55440,j%55440)∈base55440 := by
  have h1 : (i%1,j%1)∈base1 := by simp [base1]; omega
  have h12 := stage_sound (by decide) (by decide) h1 stage12 hp eq
  have h24 := stage_sound (by decide) (by decide) h12 stage24 hp eq
  have h48 := stage_sound (by decide) (by decide) h24 stage48 hp eq
  have h144 := stage_sound (by decide) (by decide) h48 stage144 hp eq
  have h720 := stage_sound (by decide) (by decide) h144 stage720 hp eq
  have h5040 := stage_sound (by decide) (by decide) h720 stage5040 hp eq
  have h55440 := stage_sound (by decide) (by decide) h5040 stage55440 hp eq
  exact h55440
end LucasDescent

namespace LucasDescent
open OMA.S_oeis_a221471 OMA.A221471

abbrev F (n : ℕ) : ℤ := Nat.fib n

def score (c f : ℤ) (n : ℕ) : ℤ := c*L n+5*f*F n

structure Anchor where
  pos : ℕ
  neg : ℕ
  luc : ℤ
  fib : ℤ
deriving DecidableEq

def Anchor.valid (s : Anchor) : Bool :=
  decide (2*L s.pos=score s.luc s.fib s.neg ∧
    2*L (s.pos+1)=score s.luc s.fib (s.neg+1))

theorem score_add_two (c f : ℤ) (n : ℕ) :
    score c f (n+2)=score c f (n+1)+score c f n := by
  simp only [score,F,Nat.fib_add_two,Int.natCast_add]
  rw [show L (n+2)=L (n+1)+L n by rfl]
  ring

theorem Anchor.shift {s : Anchor} (hv : s.valid=true) (n : ℕ) :
    2*L (s.pos+n)=score s.luc s.fib (s.neg+n) := by
  have h := of_decide_eq_true hv
  induction n using Nat.twoStepInduction with
  | zero => exact h.1
  | one => exact h.2
  | more n h0 h1 =>
    rw [show s.pos+(n+2)=(s.pos+n)+2 by omega,
      show s.neg+(n+2)=(s.neg+n)+2 by omega,score_add_two,L,mul_add,h0]
    simpa only [Nat.add_assoc] using congrArg (fun x : ℤ => x + score s.luc s.fib (s.neg+n)) h1

theorem score_shift (c f : ℤ) {w D : ℕ} (hw : Even w) (hd : (D:ℤ)∣L w) (n k : ℕ) :
    score c f (n+2*w*k) ≡ (-1:ℤ)^k * score c f n [ZMOD (D:ℤ)] := by
  have step (a : ℕ) : score c f (a+2*w) ≡ -score c f a [ZMOD (D:ℤ)] := by
    have hl := lucas_trace a w
    have hf := fib_trace a w
    rw [hw.neg_one_pow,one_mul] at hl hf
    have hs : score c f (a+2*w) = L w * score c f (a+w)-score c f a := by
      unfold score F
      linear_combination c*hl+5*f*hf
    rw [hs]
    have hz : L w ≡ 0 [ZMOD (D:ℤ)] := Int.modEq_zero_iff_dvd.mpr hd
    simpa using (hz.mul_right (score c f (a+w))).sub (Int.ModEq.refl (n:=(D:ℤ)) (score c f a))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n+2*w*(k+1)=(n+2*w*k)+2*w by ring,pow_succ]
    convert (step (n+2*w*k)).trans ih.neg using 1; ring

def phaseA (c : ℤ) (k : ℕ) : ℤ :=
  if k%4=0 then c else if k%4=2 then -c else 0

def phaseB (f : ℤ) (k : ℕ) : ℤ :=
  if k%4=1 then f else if k%4=3 then -f else 0

def paritySign (k : ℕ) : ℤ := if k%2=0 then 1 else -1

theorem minus_one_pow (k : ℕ) : (-1:ℤ)^k=paritySign k := by
  rcases Nat.even_or_odd k with h|h
  · rw [h.neg_one_pow]; simp [paritySign,Nat.even_iff.mp h]
  · rw [h.neg_one_pow]; simp [paritySign,Nat.odd_iff.mp h]

theorem phase_two (c f : ℤ) {t D : ℕ} (ht : Even t) (hd : (D:ℤ)∣L t) (k : ℕ) :
    score c f (2*t*k) ≡ 2*(paritySign k*c) [ZMOD (D:ℤ)] := by
  have h := score_shift c f ht hd 0 k
  have h₀ : score c f 0=2*c := by simp [score,F,L]; ring
  rw [zero_add,h₀,minus_one_pow] at h
  convert h using 1; ring

theorem phase_four (c f : ℤ) {t D : ℕ} (hd : (D:ℤ)∣L (2*t)) (k : ℕ) :
    score c f (2*t*k) ≡ 2*phaseA c k + 5*L t*F t*phaseB f k [ZMOD (D:ℤ)] := by
  let g := 2*t
  have hg : Even g := ⟨t,by dsimp [g]; omega⟩
  have z : L g ≡ 0 [ZMOD (D:ℤ)] := Int.modEq_zero_iff_dvd.mpr hd
  have h₀ : score c f 0=2*c := by simp [score,F,L]; ring
  have h₁ : score c f g ≡ 5*L t*F t*f [ZMOD (D:ℤ)] := by
    have h := (z.mul_left c).add (Int.ModEq.refl (n:=(D:ℤ)) (5*f*F g))
    change c*L g+5*f*F g ≡ _ [ZMOD (D:ℤ)]
    convert h using 1
    dsimp [g,F]; rw [fib_lucas_double]; ring
  have per := score_shift c f hg hd (g*(k%4)) (2*(k/4))
  rw [show g*(k%4)+2*g*(2*(k/4))=g*k by
    have h := Nat.mod_add_div k 4
    calc
      _=g*(k%4+4*(k/4)) := by ring
      _=g*k := by rw [h], minus_one_pow] at per
  simp [paritySign] at per
  apply per.trans
  unfold phaseA phaseB
  have hr := Nat.mod_lt k (by decide : 0<4)
  generalize k%4=r at hr ⊢
  interval_cases r
  · simp [h₀]
  · simpa using h₁
  · have h := score_shift c f hg hd 0 1
    simpa [h₀,mul_comm g 2] using h
  · have h := score_shift c f hg hd g 1
    have E : g+2*g=g*3 := by ring
    simp only [mul_one,pow_one,neg_one_mul,E] at h
    simpa using h.trans h₁.neg

end LucasDescent

namespace LucasDescent
open NumberTheorySymbols jacobiSym

def evalJAux (a b : ℕ) (flip : Bool) (ha0 : a > 0) : ℤ :=
  if ha4 : a % 4 = 0 then
    evalJAux (a / 4) b flip
      (Nat.div_pos (Nat.le_of_dvd ha0 (Nat.dvd_of_mod_eq_zero ha4)) (by decide))
  else if ha2 : a % 2 = 0 then
    evalJAux (a / 2) b (xor (b % 8 = 3 ∨ b % 8 = 5) flip)
      (Nat.div_pos (Nat.le_of_dvd ha0 (Nat.dvd_of_mod_eq_zero ha2)) (by decide))
  else if ha1 : a = 1 then
    if flip then -1 else 1
  else if hba : b % a = 0 then
    0
  else
    evalJAux (b % a) a (xor (a % 4 = 3 ∧ b % 4 = 3) flip) (Nat.pos_of_ne_zero hba)
termination_by a
decreasing_by
  · exact a.div_lt_self ha0 (by decide)
  · exact a.div_lt_self ha0 (by decide)
  · exact b.mod_lt ha0

private theorem evalJAux.eq_jacobiSym {a b : ℕ} {flip : Bool} {ha0 : a > 0}
    (hb2 : b % 2 = 1) (hb1 : b > 1) :
    evalJAux a b flip ha0 = if flip then -J(a | b) else J(a | b) := by
  induction a using Nat.strongRecOn generalizing b flip with | ind a IH =>
  unfold evalJAux
  split <;> rename_i ha4
  · rw [IH (a / 4) (a.div_lt_self ha0 (by decide)) hb2 hb1]
    simp only [Int.natCast_ediv, Nat.cast_ofNat, div_four_left (a := a) (mod_cast ha4) hb2]
  split <;> rename_i ha2
  · rw [IH (a / 2) (a.div_lt_self ha0 (by decide)) hb2 hb1]
    simp only [Int.natCast_ediv, Nat.cast_ofNat, ← even_odd (a := a) (mod_cast ha2) hb2]
    by_cases h : b % 8 = 3 ∨ b % 8 = 5 <;> simp [h]; cases flip <;> simp
  split <;> rename_i ha1
  · subst ha1; simp
  split <;> rename_i hba
  · suffices J(a | b) = 0 by simp [this]
    refine eq_zero_iff.mpr ⟨fun h ↦ absurd (h ▸ hb1) (by decide), ?_⟩
    rwa [Int.gcd_natCast_natCast, Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero hba)]
  rw [IH (b % a) (b.mod_lt ha0) (Nat.mod_two_ne_zero.mp ha2) (lt_of_le_of_ne ha0 (Ne.symm ha1))]
  simp only [Int.natCast_mod, ← mod_left]
  rw [← quadratic_reciprocity_if (Nat.mod_two_ne_zero.mp ha2) hb2]
  by_cases h : a % 4 = 3 ∧ b % 4 = 3 <;> simp [h]; cases flip <;> simp

/-- Computes `J(a | b)` by reducing `b` to odd by repeated division and then using
`evalJAux`. -/
def evalJ (a : ℤ) (b : ℕ) : ℤ :=
  if hb0 : b = 0 then
    1
  else if _ : b % 2 = 0 then
    if a % 2 = 0 then
      0
    else
      have : b / 2 < b := b.div_lt_self (Nat.pos_of_ne_zero hb0) one_lt_two
      evalJ a (b / 2)
  else if b = 1 then
    1
  else if hab : a % b = 0 then
    0
  else
    evalJAux (a % b).natAbs b false (Int.natAbs_pos.mpr hab)

theorem evalJ.eq : jacobiSym = evalJ := by
  ext a b
  induction b using Nat.strongRecOn with | ind b IH =>
  unfold evalJ
  split_ifs with hb0 hb2 ha2 hb1 hab
  · rw [hb0, zero_right]
  · refine eq_zero_iff.mpr ⟨hb0, ne_of_gt ?_⟩
    refine Nat.le_of_dvd (Int.gcd_pos_iff.mpr (mod_cast .inr hb0)) ?_
    refine Nat.dvd_gcd (Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero ha2)) ?_
    exact Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero (mod_cast hb2))
  · dsimp only
    rw [← IH (b / 2) (b.div_lt_self (Nat.pos_of_ne_zero hb0) one_lt_two)]
    obtain ⟨b, rfl⟩ := Nat.dvd_of_mod_eq_zero hb2
    rw [mul_right' a (by decide) fun h ↦ hb0 (mul_eq_zero_of_right 2 h),
      b.mul_div_cancel_left (by decide), mod_left a 2, Nat.cast_ofNat,
      Int.emod_two_ne_zero.mp ha2, one_left, one_mul]
  · rw [hb1, one_right]
  · rw [mod_left, hab, zero_left (lt_of_le_of_ne (Nat.pos_of_ne_zero hb0) (Ne.symm hb1))]
  · rw [evalJAux.eq_jacobiSym, if_neg Bool.false_ne_true, mod_left a b,
      Int.natAbs_of_nonneg (a.emod_nonneg (mod_cast hb0))]
    · exact Nat.mod_two_ne_zero.mp hb2
    · exact lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr hb0) (Ne.symm hb1)

/-- Reduce the denominator at the full period of the fixed quadratic character. -/
def atResidue (a : ℤ) (r : ℕ) : ℤ := evalJ a (r % (4*a.natAbs))

theorem residue_eq (a : ℤ) {n r : ℕ} (ho : Odd n)
    (con : n % (4*a.natAbs) = r % (4*a.natAbs)) :
    J(a | n) = atResidue a r := by
  rw [mod_right a ho,con,atResidue,←evalJ.eq]

def qrValue (sg : ℤ) (v dr wr : ℕ) (c s : ℤ) : ℤ :=
  atResidue sg dr * (atResidue 2 dr)^v *
      (if wr%4=3 ∧ dr%4=3 then -1 else 1) * atResidue c wr * atResidue s wr

theorem qr_value {x sg c s : ℤ} {v d w dr wr : ℕ}
    (hd : Odd d) (hw : Odd w) (factorization : x=sg*2^v*(w:ℤ))
    (hs : c*(d:ℤ) ≡ s [ZMOD (w:ℤ)])
    (cd : J(sg | d) = atResidue sg dr) (td : J(2 | d) = atResidue 2 dr)
    (cw : J(c | w) = atResidue c wr) (sw : J(s | w) = atResidue s wr)
    (cn : atResidue c wr ≠ 0)
    (d4 : d%4=dr%4) (w4 : w%4=wr%4) :
    J(x | d)=qrValue sg v dr wr c s := by
  have s1 := jacobiSym.mod_left' hs
  rw [jacobiSym.mul_left] at s1
  have gcd : c.gcd w = 1 := by
    by_contra h
    exact cn (cw.symm.trans (jacobiSym.eq_zero_iff.mpr ⟨by have := Nat.odd_iff.mp hw; omega,h⟩))
  have si := jacobiSym.sq_one gcd
  have small : J((d:ℤ) | w) = atResidue c wr * atResidue s wr := by
    rw [←cw,←sw,←s1,←mul_assoc,←sq,si,one_mul]
  have recipro := (jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hw) (Nat.odd_iff.mp hd)).symm
  rw [factorization,jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.pow_left,cd,td,recipro,small,w4,d4]
  unfold qrValue
  split <;> ring

end LucasDescent

namespace LucasDescent
open NumberTheorySymbols jacobiSym OMA.S_oeis_a221471 OMA.A221471

structure UV where
  l : ℤ
  f : ℤ
deriving DecidableEq

def state (M u : ℕ) : ℕ → UV
  | 0 => ⟨quickL (8*u) % M, (Nat.fastFib (8*u):ℤ) % M⟩
  | n+1 =>
    let x := state M u n
    ⟨(x.l*x.l-2)%M,(x.l*x.f)%M⟩

def index (u n : ℕ) : ℕ := 2^n*(8*u)

theorem index_even (u n : ℕ) : Even (index u n) := by
  exact ⟨2^n*(4*u), by unfold index; ring⟩

theorem state_correct (M u n : ℕ) :
    L (index u n) ≡ (state M u n).l [ZMOD (M:ℤ)] ∧
    F (index u n) ≡ (state M u n).f [ZMOD (M:ℤ)] := by
  induction n with
  | zero => simp [state,index,quickL_eq,Nat.fastFib_eq,F,Int.ModEq]
  | succ n ih =>
    rw [show index u (n+1)=2*index u n by unfold index; rw [pow_succ]; ring]
    rcases ih with ⟨hl,hf⟩
    rw [lucas_double,(index_even u n).neg_one_pow,mul_one]
    change _ ∧ (Nat.fib (2*index u n):ℤ) ≡ _ [ZMOD (M:ℤ)]
    rw [fib_lucas_double]
    constructor
    · simpa only [state,sq,Int.ModEq,Int.emod_emod] using (hl.mul hl).sub (Int.ModEq.refl (n:=(M:ℤ)) 2)
    · simpa only [state,F,Int.ModEq,Int.emod_emod] using hl.mul hf

def splitTwos : ℕ → ℕ → ℕ × ℕ
  | 0,r => (0,r)
  | k+1,r => if r%2=1 then (0,r) else
    let (v,w) := splitTwos k (r/2)
    (v+1,w)

/-- Evaluate the character of a signed linear expression by quadratic reciprocity. -/
def localVal (M : ℕ) (sg r : ℤ) (dr : ℕ) (c s : ℤ) : Option ℤ :=
  let z := ((sg*r) % M).toNat
  let vw := splitTwos 10 z
  let t := 2^vw.1
  let block := M/t
  if z=t*vw.2 ∧ M=t*block ∧ vw.2%2=1 ∧ 4∣block ∧
      4*c.natAbs∣block ∧ 4*s.natAbs∣block ∧ atResidue c vw.2≠0
  then some (qrValue sg vw.1 dr vw.2 c s) else none

theorem right_from_eight {a : ℤ} {d dr : ℕ} (hd : Odd d)
    (p : 4*a.natAbs∣8) (he : d%8=dr%8) : J(a|d)=atResidue a dr := by
  apply residue_eq a hd
  rw [←Nat.mod_mod_of_dvd d p,he,Nat.mod_mod_of_dvd _ p]

theorem localVal_sound {M d dr z : ℕ} {x sg r c s out : ℤ}
    (sgn : sg=1 ∨ sg= -1) (factor : x=sg*(z:ℤ))
    (hx : x ≡ r [ZMOD (M:ℤ)]) (hd : Odd d) (hd8 : d%8=dr%8)
    (rel : c*(d:ℤ) ≡ s [ZMOD x]) (ok : localVal M sg r dr c s=some out) :
    J(x|d)=out := by
  let zr := ((sg*r) % M).toNat
  let v := (splitTwos 10 zr).1
  let w := (splitTwos 10 zr).2
  let t := 2^v
  let B := M/t
  change (if zr=t*w ∧ M=t*B ∧ w%2=1 ∧ 4∣B ∧ 4*c.natAbs∣B ∧ 4*s.natAbs∣B ∧ atResidue c w≠0
    then some (qrValue sg v dr w c s) else none) = some out at ok
  split at ok <;> rename_i checks
  · obtain ⟨hzr,hm,hw,h4,hc,hs,hn⟩ := checks
    obtain rfl := Option.some.inj ok
    have signx : sg*x=(z:ℤ) := by rw [factor]; rcases sgn with rfl|rfl <;> ring
    have hz := hx.mul_left sg
    rw [signx] at hz
    have post : z%M = zr := by
      change (z:ℤ) % (M:ℤ) = (sg*r) % (M:ℤ) at hz
      simpa only [zr,← Int.natCast_emod,Int.toNat_natCast] using congrArg Int.toNat hz
    let W := w + B*(z/M)
    have hz' : z=t*W := by
      calc
        z = z%M+M*(z/M) := (Nat.mod_add_div z M).symm
        _ = t*w+(t*B)*(z/M) := by rw [post,hzr]; nth_rw 1 [hm]
        _ = t*W := by dsimp [W]; ring
    have re {a : ℕ} (ha : a∣B) : W%a=w%a := by
      change (w+B*(z/M))%a=w%a
      obtain ⟨y,hy⟩ := ha
      rw [hy,Nat.mul_assoc,Nat.add_mul_mod_self_left]
    have h2 := re (dvd_trans (by decide : 2∣4) h4)
    have hW : Odd W := Nat.odd_iff.mpr (h2.trans hw)
    have xf : x=sg*2^v*(W:ℤ) := by
      calc
        x = sg*((t*W:ℕ):ℤ) := by rw [←hz',factor]
        _ = _ := by dsimp [t]; ring
    have dw : (W:ℤ) ∣ x := by rw [xf]; exact dvd_mul_left _ _
    apply qr_value hd hW xf (Int.ModEq.of_dvd dw rel)
    · apply right_from_eight hd _ hd8
      rcases sgn with rfl|rfl <;> decide
    · exact right_from_eight hd (by decide) hd8
    · exact residue_eq c hW (re hc)
    · exact residue_eq s hW (re hs)
    · exact hn
    · rw [←Nat.mod_mod_of_dvd d (by decide : 4∣8),hd8,Nat.mod_mod_of_dvd _ (by decide : 4∣8)]
    · exact re h4
  · contradiction

end LucasDescent

namespace LucasDescent
open NumberTheorySymbols jacobiSym OMA.S_oeis_a221471 OMA.A221471

structure DenView where
  e : ℕ
  dr : ℕ
  block : ℕ
deriving DecidableEq

def denominator (M : ℕ) (r : ℤ) : DenView :=
  let z := (r%M).toNat
  let e := if z%2=0 then 2 else 1
  ⟨e,z/e,M/e⟩

def DenView.valid (b : DenView) (M : ℕ) (r : ℤ) : Bool :=
  decide ((b.e=1 ∨ b.e=2) ∧ (r%M).toNat=b.e*b.dr ∧
    M=b.e*b.block ∧ b.dr%2=1 ∧ 8∣b.block)

theorem DenView.exists_actual {b : DenView} {M : ℕ} {x r : ℤ}
    (hn : 0≤x) (hx : x ≡ r [ZMOD (M:ℤ)]) (ok : b.valid M r=true) :
    ∃ d : ℕ, x=(b.e:ℤ)*d ∧ Odd d ∧
      ∀ k:ℕ, k∣b.block → d%k=b.dr%k := by
  obtain ⟨_,hz,hm,hw,h8⟩ := of_decide_eq_true ok
  let a := x.toNat
  have ha : (a:ℤ)=x := Int.toNat_of_nonneg hn
  have hr : a%M=b.e*b.dr := by
    rw [←hz]
    have hh : (a:ℤ)%(M:ℤ)=r%(M:ℤ) := by rw [ha]; exact hx
    simpa only [←Int.natCast_emod,Int.toNat_natCast] using congrArg Int.toNat hh
  let d := b.dr+b.block*(a/M)
  have h : a=b.e*d := by
    calc
      _ = a%M+M*(a/M) := (Nat.mod_add_div a M).symm
      _ = b.e*b.dr+(b.e*b.block)*(a/M) := by rw [hr]; nth_rw 1 [hm]
      _ = _ := by dsimp [d]; ring
  have divs {k : ℕ} (hdiv : k∣b.block) : d%k=b.dr%k := by
    obtain ⟨y,he⟩ := hdiv
    simp only [d,he,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  refine ⟨d,?_,Nat.odd_iff.mpr ((divs (dvd_trans (by decide : 2∣8) h8)).trans hw),fun _ hh => divs hh⟩
  rw [←ha]; exact_mod_cast h

theorem cancel_double {d : ℕ} (ho : Odd d) {x y : ℤ}
    (h : 2*x ≡ 2*y [ZMOD (d:ℤ)]) : x ≡ y [ZMOD (d:ℤ)] := by
  have g : (d:ℤ).gcd 2=1 := by
    change d.gcd 2=1
    exact (Nat.coprime_two_left.mpr ho).symm
  have hh := Int.ModEq.cancel_left_div_gcd (show (0:ℤ)<d by have := Nat.odd_iff.mp ho; omega) h
  simpa only [g,Nat.cast_one,Int.ediv_one] using hh

theorem no_negative_square {m theta : ℤ} {d : ℕ} (h : m^2 ≡ theta [ZMOD (d:ℤ)])
    (neg : J(theta|d)= -1) : False := by
  have eq := jacobiSym.mod_left' h
  rw [jacobiSym.pow_left,neg] at eq
  nlinarith only [eq,sq_nonneg J(m|d)]

theorem two_nonnegative_bounds {U V : ℤ} (p : U^2-5*V^2=4) (hu : 0<U) (hv : 21≤V) :
    0≤U-2*V ∧ 0≤9*V-4*U := by
  constructor
  · by_contra! h
    have hh := sq_le_sq' (show -(2*V)≤U by omega) (show U≤2*V by omega)
    nlinarith only [hh,p,sq_nonneg V]
  · by_contra! h
    have hh := sq_le_sq' (show -(4*U)≤9*V by omega) (show 9*V≤4*U by omega)
    nlinarith only [hh,p,mul_nonneg (show 0≤V-21 by omega) (show 0≤V+21 by omega)]

def coefficientSign (A B : ℤ) : ℤ :=
  if A-2*B < 0 ∨ 4*A-9*B < 0 then -1 else 1

theorem sign_valid {U V A B sg : ℤ} (lo : 0≤U-2*V) (hi : 0≤9*V-4*U)
    (l : 0 ≤ sg * (A-2*B)) (r : 0 ≤ sg * (4*A-9*B)) : 0 ≤ sg * (A*V-B*U) := by
  nlinarith only [mul_nonneg l hi,mul_nonneg r lo]

theorem fib_character_even {d n : ℕ} (hd : Odd d) (ds : d%8=1) (hn : 0<n)
    (even : Even n) (rel : 2*(d:ℤ)=5*(n:ℤ)^2+2) : J((n:ℤ)|d)=1 := by
  obtain ⟨v,w,hw,fac⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n≠0)
  have two : J(2|d)=1 := by
    rw [jacobiSym.mod_right 2 hd]
    change J(2|d%8)=1
    rw [ds,jacobiSym.one_right]
  have hmod : (d:ℤ) ≡ 1 [ZMOD (w:ℤ)] := by
    obtain ⟨k,hk⟩ := even
    have hk' : (n:ℤ)=2*(k:ℤ) := by exact_mod_cast (show n=2*k by omega)
    have hf : (n:ℤ)=(2:ℤ)^v*(w:ℤ) := by exact_mod_cast fac
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-5*(k:ℤ)*2^v,?_⟩
    nlinarith only [rel,show (n:ℤ)^2=(2*(k:ℤ))*((2:ℤ)^v*(w:ℤ)) by rw [←hk',←hf,sq]]
  have recip := jacobiSym.quadratic_reciprocity_one_mod_four' hw (by omega : d%4=1)
  rw [jacobiSym.mod_left' hmod,jacobiSym.one_left] at recip
  rw [fac, Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,jacobiSym.mul_left,jacobiSym.pow_left,two,one_pow,recip,mul_one]

end LucasDescent

namespace LucasDescent
open NumberTheorySymbols jacobiSym OMA.S_oeis_a221471 OMA.A221471

def checkTwo (M : ℕ) (c : ℤ) (z : UV) : Bool :=
  let b := denominator M z.l
  b.valid M z.l && decide (4*c.natAbs ∣ b.block ∧ atResidue c b.dr = -1)

theorem checkTwo_sound {M : ℕ} {c U : ℤ} {z : UV} (hu : 0≤U)
    (hl : U ≡ z.l [ZMOD (M:ℤ)]) (ok : checkTwo M c z=true) :
    ∃ d : ℕ, (d:ℤ)∣U ∧ Odd d ∧ J(c|d)= -1 := by
  let b := denominator M z.l
  change (b.valid M z.l && decide _) =true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with ⟨vb,hc,neg⟩
  obtain ⟨d,eq,ho,hmod⟩ := DenView.exists_actual hu hl vb
  exact ⟨d,eq ▸ dvd_mul_left _ _,ho,(residue_eq c ho (hmod _ hc)).trans neg⟩

def valV (M : ℕ) (z : UV) (b : DenView) : Option ℤ :=
  if b.e=1 then localVal M 1 z.f b.dr 1 2 else
  if z.f%2=0 ∧ b.dr%8=1 then some 1 else none

def checkFour (M : ℕ) (A B : ℤ) (z : UV) : Bool :=
  let r := z.l*z.l-2
  let b := denominator M r
  let sg := coefficientSign A B
  let c := (b.e:ℤ)*(A*A-5*B*B)
  let s := 2*(A*A+5*B*B)
  b.valid M r && decide (0 ≤ sg * (A-2*B) ∧ 0 ≤ sg * (4*A-9*B)) &&
    match localVal M sg (A*z.f-B*z.l) b.dr c s, valV M z b with
    | some x, some y => decide (x*y= -1)
    | _,_ => false

theorem checkFour_sound {M n : ℕ} {A B U : ℤ} {z : UV} (hu : 0<U) (hn : 21≤n)
    (pell : U^2-5*(n:ℤ)^2=4)
    (hl : U ≡ z.l [ZMOD (M:ℤ)]) (hf : (n:ℤ) ≡ z.f [ZMOD (M:ℤ)])
    (ok : checkFour M A B z=true) :
    ∃ d : ℕ, (d:ℤ)∣U^2-2 ∧ Odd d ∧ J(A*(n:ℤ)-B*U|d)*J((n:ℤ)|d)= -1 := by
  let r := z.l*z.l-2
  let b := denominator M r
  let sg := coefficientSign A B
  let c := (b.e:ℤ)*(A*A-5*B*B)
  let s := 2*(A*A+5*B*B)
  let K := A*(n:ℤ)-B*U
  change (b.valid M r && decide (0 ≤ sg * (A-2*B) ∧ 0 ≤ sg * (4*A-9*B)) && _) =true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with ⟨⟨vb,ls,rs⟩,vals⟩
  have hR : U^2-2 ≡ r [ZMOD (M:ℤ)] := by simpa only [r,sq] using (hl.mul hl).sub (Int.ModEq.refl (n:=(M:ℤ)) 2)
  have up : 0≤U^2-2 := by nlinarith only [pell,sq_nonneg (n:ℤ)]
  obtain ⟨d,he,hd,mods⟩ := DenView.exists_actual up hR vb
  obtain ⟨et,_,hm,_,h8⟩ := of_decide_eq_true vb
  have md8 := mods 8 h8
  have dm : 2 ∣ M := hm ▸ dvd_mul_of_dvd_right (dvd_trans (by decide : 2∣8) h8) b.e
  have relV : (b.e:ℤ)*d=5*(n:ℤ)^2+2 := by linarith only [he,pell]
  have relK : c*(d:ℤ) ≡ s [ZMOD K] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-5*(A*(n:ℤ)+B*U),?_⟩
    dsimp [c,s,K]
    linear_combination (A*A-5*B*B)*he - A*A*pell
  have ⟨lob,hib⟩ := two_nonnegative_bounds pell hu (by exact_mod_cast hn)
  have sign : sg=1 ∨ sg= -1 := by dsimp [sg,coefficientSign]; split <;> simp
  have nonneg := sign_valid lob hib ls rs
  have fk : K=sg*((sg*K).toNat:ℤ) := by
    rw [Int.toNat_of_nonneg nonneg]; rcases sign with h|h <;> rw [h] <;> ring
  have kmod : K ≡ A*z.f-B*z.l [ZMOD (M:ℤ)] := (hf.mul_left A).sub (hl.mul_left B)
  cases ck : localVal M sg (A*z.f-B*z.l) b.dr c s with
  | none => change (match localVal M sg (A*z.f-B*z.l) b.dr c s, valV M z b with
                    | some x,some y => decide (x*y= -1) | _,_ => false)=true at vals
            simp [ck] at vals
  | some x =>
    have hx := localVal_sound sign fk kmod hd md8 relK ck
    cases cv : valV M z b with
    | none =>
      change (match localVal M sg (A*z.f-B*z.l) b.dr c s, valV M z b with
              | some x,some y => decide (x*y= -1) | _,_ => false)=true at vals
      simp [ck,cv] at vals
    | some y =>
      have hy : J((n:ℤ)|d)=y := by
        unfold valV at cv
        split at cv <;> rename_i em
        · rw [em,Nat.cast_one,one_mul] at relV
          have vrel : (1:ℤ)*d ≡ 2 [ZMOD (n:ℤ)] := by
            rw [one_mul,relV]; apply Int.modEq_iff_dvd.mpr
            exact ⟨-5*(n:ℤ), by ring⟩
          exact localVal_sound (Or.inl rfl) (one_mul _).symm hf hd md8 vrel cv
        · split at cv <;> rename_i evenish
          · obtain rfl := Option.some.inj cv
            have e2 : b.e=2 := et.resolve_left em
            rw [e2] at relV
            have z2 := Int.ModEq.of_dvd (by exact_mod_cast dm : (2:ℤ)∣(M:ℤ)) hf
            have even : Even n := by
              apply Nat.even_iff.mpr
              change (n:ℤ)%2=z.f%2 at z2
              have h2 : (n:ℤ)%2=0 := Eq.trans z2 evenish.1
              omega
            exact fib_character_even hd (md8.trans evenish.2) (by omega) even relV
          · contradiction
      refine ⟨d,he ▸ dvd_mul_left _ _,hd,?_⟩
      change J(K|d)*J((n:ℤ)|d)= -1
      rw [hx,hy]
      change (match localVal M sg (A*z.f-B*z.l) b.dr c s, valV M z b with
              | some x,some y => decide (x*y= -1) | _,_ => false)=true at vals
      simpa [ck,cv] using vals

end LucasDescent

namespace LucasDescent
open NumberTheorySymbols jacobiSym OMA.S_oeis_a221471 OMA.A221471

def eighthHigh (k : ℕ) : Bool := decide (k%8=1 ∨ k%8=5)
def eighthSign (k : ℕ) : ℤ := if k%8=1 ∨ k%8=3 then -1 else 1
def eighthIndex (k t : ℕ) : ℕ := if eighthHigh k then 2*t+1 else 2*t-1

theorem lucas_plus (n : ℕ) : 2*L (n+1)=L n+5*F n := by
  have h := Anchor.shift (s:=⟨1,0,1,1⟩) (by decide) n
  simpa [score,Nat.add_comm 1] using h

theorem lucas_minus (n : ℕ) (hn : 0<n) : 2*L (n-1)=5*F n-L n := by
  have h := Anchor.shift (s:=⟨0,1,-1,1⟩) (by decide) (n-1)
  change 2*L (0+(n-1)) = -1*L (1+(n-1))+5*1*F (1+(n-1)) at h
  rw [zero_add,show 1+(n-1)=n by omega] at h
  linarith only [h]

theorem neighbors {t : ℕ} (ht : 0<t) :
    L (4*t)-3=L (2*t-1)*L (2*t+1) := by
  have h := lucas_trace 2 (2*t-1)
  have od : Odd (2*t-1) := ⟨t-1,by omega⟩
  rw [show 2+2*(2*t-1)=4*t by omega,show 2+(2*t-1)=2*t+1 by omega,od.neg_one_pow,
    show L 2=3 by decide] at h
  linarith only [h]

def checkEight (M k : ℕ) (z : UV) : Bool :=
  let w := z.l*z.l-2
  let rr := w*w-2
  let b := denominator M rr
  let raw := 5*z.l*z.f + (if eighthHigh k then w else -w)
  b.valid M rr && decide (raw=2*(raw/2)) &&
    match localVal M 1 (raw/2) b.dr b.e 3 with
    | some y => decide (atResidue (eighthSign k) b.dr*y= -1)
    | none => false

theorem checkEight_sound {M k t : ℕ} {z : UV} (ht : Even t) (hp : 0<t)
    (hl : L t ≡ z.l [ZMOD (2*(M:ℤ))]) (hf : F t ≡ z.f [ZMOD (2*(M:ℤ))])
    (ok : checkEight M k z=true) :
    ∃ d : ℕ, (d:ℤ)∣L (4*t) ∧ Odd d ∧ J(eighthSign k*L (eighthIndex k t)|d) = -1 := by
  let w := z.l*z.l-2
  let rr := w*w-2
  let b := denominator M rr
  let raw := 5*z.l*z.f+(if eighthHigh k then w else -w)
  let W := L (eighthIndex k t)
  change ((b.valid M rr && decide (raw=2*(raw/2))) && _) =true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨vb,ev⟩,vr⟩ := ok
  have hW : L (2*t) ≡ w [ZMOD (2*(M:ℤ))] := by
    rw [lucas_double,ht.neg_one_pow,mul_one]
    simpa only [sq,w] using (hl.mul hl).sub (Int.ModEq.refl (n:=2*(M:ℤ)) 2)
  have hR : L (4*t) ≡ rr [ZMOD (M:ℤ)] := by
    have h := (hW.mul hW).sub (Int.ModEq.refl (n:=2*(M:ℤ)) 2)
    rw [show 4*t=2*(2*t) by ring,lucas_double,(show Even (2*t) from ⟨t,by omega⟩).neg_one_pow,mul_one,sq]
    exact Int.ModEq.of_dvd (dvd_mul_left _ _) h
  obtain ⟨d,he,hd,mods⟩ := DenView.exists_actual (lucas_pos _).le hR vb
  obtain ⟨_,_,_,_,h8⟩ := of_decide_eq_true vb
  have hd8 := mods 8 h8
  have fn : F (2*t) ≡ z.l*z.f [ZMOD (2*(M:ℤ))] := by
    change (Nat.fib (2*t):ℤ) ≡ _ [ZMOD _]
    rw [fib_lucas_double]; exact hl.mul hf
  have h2 : 2*W ≡ raw [ZMOD (2*(M:ℤ))] := by
    dsimp [W,eighthIndex,raw]
    split
    · rw [lucas_plus]
      convert hW.add (fn.mul_left 5) using 1; ring
    · rw [lucas_minus _ (by omega)]
      convert (fn.mul_left 5).sub hW using 1; ring
  have wr : W ≡ raw/2 [ZMOD (M:ℤ)] := Int.ModEq.mul_left_cancel' (by decide : (2:ℤ)≠0) (ev ▸ h2)
  have rel : (b.e:ℤ)*d ≡ 3 [ZMOD W] := by
    rw [←he]
    apply Int.modEq_iff_dvd.mpr
    have h := neighbors hp
    dsimp [W,eighthIndex]
    split
    · exact ⟨-L (2*t-1), by linarith only [h]⟩
    · exact ⟨-L (2*t+1), by linarith only [h]⟩
  cases cv : localVal M 1 (raw/2) b.dr b.e 3 with
  | none =>
    change (match localVal M 1 (raw/2) b.dr b.e 3 with
      | some y => decide (atResidue (eighthSign k) b.dr*y= -1) | none => false)=true at vr
    simp [cv] at vr
  | some y =>
    have fac : W=1*(W.toNat:ℤ) := by rw [one_mul,Int.toNat_of_nonneg (lucas_pos _).le]
    have sy := localVal_sound (Or.inl rfl) fac wr hd hd8 rel cv
    have ss : J(eighthSign k|d)=atResidue (eighthSign k) b.dr := by
      apply right_from_eight hd _ hd8
      unfold eighthSign; split <;> decide
    refine ⟨d,he ▸ dvd_mul_left _ _,hd,?_⟩
    change J(eighthSign k*W|d)= -1
    rw [jacobiSym.mul_left,ss,sy]
    change (match localVal M 1 (raw/2) b.dr b.e 3 with
      | some y => decide (atResidue (eighthSign k) b.dr*y= -1) | none => false)=true at vr
    simpa [cv] using vr

end LucasDescent

namespace LucasDescent
open NumberTheorySymbols jacobiSym OMA.S_oeis_a221471 OMA.A221471

abbrev Q : ℕ := 3465
def twist (q : ℕ) (b : ℤ) : ℤ := if q%4=1 then b else -b

inductive Row where
  | two (c : ℤ)
  | four (a b : ℤ)
  | eight (k : ℕ)
deriving DecidableEq

def Row.modulus : Row → ℕ → ℕ
  | .eight _,m => 2*m
  | _,m => m

def Row.test (row : Row) (m u : ℕ) (z : UV) : Bool :=
  match row with
  | .two c => checkTwo m c z
  | .four a b => checkFour m a (twist (Q/u) b) z
  | .eight k => checkEight m (k*(Q/u)) z

def Row.claim (row : Row) (u n d : ℕ) : Prop :=
  let t := index u n
  match row with
  | .two c => (d:ℤ)∣L t ∧ J(c|d)= -1
  | .four a b => (d:ℤ)∣L (2*t) ∧
      J(a*F t-twist (Q/u) b*L t|d)*J(F t|d)= -1
  | .eight k => (d:ℤ)∣L (4*t) ∧
      J(eighthSign (k*(Q/u))*L (eighthIndex (k*(Q/u)) t)|d)= -1

def Row.proved (row : Row) : Prop := ∀ n : ℕ,
  ∃ u d : ℕ, 0<u ∧ u∣Q ∧ (Q/u)%2=1 ∧ Odd d ∧ row.claim u n d

structure Cert where
  row : Row
  mod : ℕ
  start : ℕ
  period : ℕ
  us : List ℕ

def Cert.states (c : Cert) (n : ℕ) : List (ℕ × UV) :=
  c.us.map fun u => (u,state (c.row.modulus c.mod) u n)

def Cert.pass (c : Cert) (s : List (ℕ × UV)) : Bool :=
  s.any fun p => c.row.test c.mod p.1 p.2

def Cert.valid (c : Cert) : Bool :=
  decide (0<c.period) && c.us.all (fun u => decide (0<u ∧ u∣Q ∧ (Q/u)%2=1)) &&
    decide (c.states (c.start+c.period)=c.states c.start) &&
    (List.range (c.start+c.period)).all (fun n => c.pass (c.states n))

theorem Cert.next (c : Cert) (n : ℕ) : c.states (n+1) =
    (c.states n).map (fun p =>
      let M := c.row.modulus c.mod
      (p.1,⟨(p.2.l*p.2.l-2)%M,p.2.l*p.2.f%M⟩)) := by
  simp [Cert.states,List.map_map,Function.comp_def,state]

theorem repeat_forever {α : Type} (s : ℕ→α) (next : α→α) (step : ∀ n,s (n+1)=next (s n))
    {pre per : ℕ} (hp : 0<per) (cycle : s (pre+per)=s pre)
    {good : α→Prop} (initial : ∀ n, n<pre+per → good (s n)) (n : ℕ) : good (s n) := by
  have same (k : ℕ) : s ((pre+per)+k)=s (pre+k) := by
    induction k with
    | zero => simpa using cycle
    | succ k ih => simp only [←Nat.add_assoc,step,ih]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<pre+per
    · exact initial _ small
    · have h1 : (pre+per)+(n-(pre+per))=n := by omega
      have h2 : pre+(n-(pre+per))=n-per := by omega
      have eq := same (n-(pre+per))
      rw [h1,h2] at eq
      rw [eq]; exact ih _ (by omega)

theorem Cert.sound {c : Cert} (ok : c.valid=true) : c.row.proved := by
  simp only [Cert.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨per,us⟩,cycle⟩,passes⟩ := ok
  intro n
  have hn := repeat_forever c.states _ c.next per cycle
    (good:=fun s => c.pass s=true)
    (fun m hm => List.all_eq_true.mp passes m (List.mem_range.mpr hm)) n
  obtain ⟨p,hp,ht⟩ := List.any_eq_true.mp hn
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  obtain ⟨hup,dv,od⟩ := of_decide_eq_true (List.all_eq_true.mp us _ hu)
  let t := index u n
  have hpos : 8≤t := by
    dsimp [t,index]; have := Nat.one_le_two_pow (n:=n)
    nlinarith only [Nat.mul_le_mul (show 1≤2^n from this) (show 8≤8*u by omega)]
  have step := state_correct (c.row.modulus c.mod) u n
  change c.row.test c.mod u (state (c.row.modulus c.mod) u n)=true at ht
  cases hc : c.row with
  | two v =>
    rw [hc] at step ht
    obtain ⟨d,dv',hd,z⟩ := checkTwo_sound (lucas_pos t).le step.1 ht
    exact ⟨u,d,hup,dv,od,hd,dv',z⟩
  | four a b =>
    rw [hc] at step ht
    have fmin : 21≤Nat.fib t := Nat.fib_mono hpos
    have hpell := fib_lucas_pell t
    rw [(index_even u n).neg_one_pow,mul_one] at hpell
    obtain ⟨d,dv',hd,z⟩ := checkFour_sound (lucas_pos t) fmin hpell step.1 step.2 ht
    have he : L (2*t)=L t^2-2 := by rw [lucas_double,(index_even u n).neg_one_pow,mul_one]
    exact ⟨u,d,hup,dv,od,hd,he.symm ▸ dv',z⟩
  | eight k =>
    rw [hc] at step ht
    have x := step.1
    have y := step.2
    change L t ≡ _ [ZMOD ((2*c.mod:ℕ):ℤ)] at x
    change F t ≡ _ [ZMOD ((2*c.mod:ℕ):ℤ)] at y
    push_cast at x y
    obtain ⟨d,dv',hd,z⟩ := checkEight_sound (index_even u n) (show 0<t by omega) x y ht
    exact ⟨u,d,hup,dv,od,hd,dv',z⟩

end LucasDescent

namespace LucasDescent
def certificate_two_m3893 : Cert := ⟨.two (-3893),62288,0,18,[3, 7]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m3893_checked : certificate_two_m3893.valid=true := by decide +kernel
def certificate_two_m3249 : Cert := ⟨.two (-3249),51984,0,18,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m3249_checked : certificate_two_m3249.valid=true := by decide +kernel
def certificate_two_m202 : Cert := ⟨.two (-202),1616,0,4,[5]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m202_checked : certificate_two_m202.valid=true := by decide +kernel
def certificate_two_m196 : Cert := ⟨.two (-196),1568,1,6,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m196_checked : certificate_two_m196.valid=true := by decide +kernel
def certificate_two_m58 : Cert := ⟨.two (-58),464,0,6,[1, 3, 5]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m58_checked : certificate_two_m58.valid=true := by decide +kernel
def certificate_two_m36 : Cert := ⟨.two (-36),288,1,2,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m36_checked : certificate_two_m36.valid=true := by decide +kernel
def certificate_two_m22 : Cert := ⟨.two (-22),176,0,2,[5]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m22_checked : certificate_two_m22.valid=true := by decide +kernel
def certificate_two_m18 : Cert := ⟨.two (-18),144,0,2,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m18_checked : certificate_two_m18.valid=true := by decide +kernel
def certificate_two_m13 : Cert := ⟨.two (-13),208,0,6,[1, 3, 5]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m13_checked : certificate_two_m13.valid=true := by decide +kernel
def certificate_two_m9 : Cert := ⟨.two (-9),144,0,2,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m9_checked : certificate_two_m9.valid=true := by decide +kernel
def certificate_two_m4 : Cert := ⟨.two (-4),32,1,2,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m4_checked : certificate_two_m4.valid=true := by decide +kernel
def certificate_two_m3 : Cert := ⟨.two (-3),48,0,2,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m3_checked : certificate_two_m3.valid=true := by decide +kernel
def certificate_two_m2 : Cert := ⟨.two (-2),16,0,2,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m2_checked : certificate_two_m2.valid=true := by decide +kernel
def certificate_two_m1 : Cert := ⟨.two (-1),16,0,2,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m1_checked : certificate_two_m1.valid=true := by decide +kernel
def certificate_two_7 : Cert := ⟨.two 7,112,1,2,[1, 3]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_7_checked : certificate_two_7.valid=true := by decide +kernel
def certificate_two_13 : Cert := ⟨.two 13,208,0,2,[7]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_13_checked : certificate_two_13.valid=true := by decide +kernel
def certificate_two_22 : Cert := ⟨.two 22,176,0,4,[1, 3]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_22_checked : certificate_two_22.valid=true := by decide +kernel
def certificate_two_58 : Cert := ⟨.two 58,464,0,2,[7]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_58_checked : certificate_two_58.valid=true := by decide +kernel
def certificate_two_202 : Cert := ⟨.two 202,1616,0,4,[15]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_202_checked : certificate_two_202.valid=true := by decide +kernel
def certificate_two_3893 : Cert := ⟨.two 3893,62288,0,18,[1, 15]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_3893_checked : certificate_two_3893.valid=true := by decide +kernel
def certificate_four_m11_m3 : Cert := ⟨.four (-11) (-3),25837568,10,6,[1, 5]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_m11_m3_checked : certificate_four_m11_m3.valid=true := by decide +kernel
def certificate_four_m11_3 : Cert := ⟨.four (-11) 3,25837568,9,6,[3, 9]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_m11_3_checked : certificate_four_m11_3.valid=true := by decide +kernel
def certificate_four_m3_m2 : Cert := ⟨.four (-3) (-2),2613248,8,12,[3, 9]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_m3_m2_checked : certificate_four_m3_m2.valid=true := by decide +kernel
def certificate_four_m3_m1 : Cert := ⟨.four (-3) (-1),114688,10,2,[1, 5]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_m3_m1_checked : certificate_four_m3_m1.valid=true := by decide +kernel
def certificate_four_m3_1 : Cert := ⟨.four (-3) 1,114688,10,2,[1, 5]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_m3_1_checked : certificate_four_m3_1.valid=true := by decide +kernel
def certificate_four_m3_2 : Cert := ⟨.four (-3) 2,2613248,8,12,[9, 15]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_m3_2_checked : certificate_four_m3_2.valid=true := by decide +kernel
def certificate_four_2_m1 : Cert := ⟨.four 2 (-1),73728,9,2,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_2_m1_checked : certificate_four_2_m1.valid=true := by decide +kernel
def certificate_four_2_1 : Cert := ⟨.four 2 1,73728,9,2,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_2_1_checked : certificate_four_2_1.valid=true := by decide +kernel
def certificate_four_3_m2 : Cert := ⟨.four 3 (-2),2613248,8,12,[9, 15]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_3_m2_checked : certificate_four_3_m2.valid=true := by decide +kernel
def certificate_four_3_m1 : Cert := ⟨.four 3 (-1),114688,10,2,[1, 5]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_3_m1_checked : certificate_four_3_m1.valid=true := by decide +kernel
def certificate_four_3_1 : Cert := ⟨.four 3 1,114688,10,2,[1, 5]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_3_1_checked : certificate_four_3_1.valid=true := by decide +kernel
def certificate_four_3_2 : Cert := ⟨.four 3 2,2613248,8,12,[3, 9]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_3_2_checked : certificate_four_3_2.valid=true := by decide +kernel
def certificate_four_11_m3 : Cert := ⟨.four 11 (-3),25837568,10,6,[7]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_11_m3_checked : certificate_four_11_m3.valid=true := by decide +kernel
def certificate_four_11_3 : Cert := ⟨.four 11 3,25837568,10,6,[7]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_11_3_checked : certificate_four_11_3.valid=true := by decide +kernel
def certificate_eight_1 : Cert := ⟨.eight 1,768,5,2,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_eight_1_checked : certificate_eight_1.valid=true := by decide +kernel
def certificate_eight_3 : Cert := ⟨.eight 3,768,5,2,[5]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_eight_3_checked : certificate_eight_3.valid=true := by decide +kernel
def certificate_eight_5 : Cert := ⟨.eight 5,768,5,2,[5]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_eight_5_checked : certificate_eight_5.valid=true := by decide +kernel
def certificate_eight_7 : Cert := ⟨.eight 7,768,5,2,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_eight_7_checked : certificate_eight_7.valid=true := by decide +kernel
def knownRows : List Row := [.two (-3893),
  .two (-3249),
  .two (-202),
  .two (-196),
  .two (-58),
  .two (-36),
  .two (-22),
  .two (-18),
  .two (-13),
  .two (-9),
  .two (-4),
  .two (-3),
  .two (-2),
  .two (-1),
  .two 7,
  .two 13,
  .two 22,
  .two 58,
  .two 202,
  .two 3893,
  .four (-11) (-3),
  .four (-11) 3,
  .four (-3) (-2),
  .four (-3) (-1),
  .four (-3) 1,
  .four (-3) 2,
  .four 2 (-1),
  .four 2 1,
  .four 3 (-2),
  .four 3 (-1),
  .four 3 1,
  .four 3 2,
  .four 11 (-3),
  .four 11 3,
  .eight 1,
  .eight 3,
  .eight 5,
  .eight 7]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem knownRows_sound {r : Row} (hr : r∈knownRows) : r.proved := by
  simp only [knownRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Cert.sound certificate_two_m3893_checked
  · exact Cert.sound certificate_two_m3249_checked
  · exact Cert.sound certificate_two_m202_checked
  · exact Cert.sound certificate_two_m196_checked
  · exact Cert.sound certificate_two_m58_checked
  · exact Cert.sound certificate_two_m36_checked
  · exact Cert.sound certificate_two_m22_checked
  · exact Cert.sound certificate_two_m18_checked
  · exact Cert.sound certificate_two_m13_checked
  · exact Cert.sound certificate_two_m9_checked
  · exact Cert.sound certificate_two_m4_checked
  · exact Cert.sound certificate_two_m3_checked
  · exact Cert.sound certificate_two_m2_checked
  · exact Cert.sound certificate_two_m1_checked
  · exact Cert.sound certificate_two_7_checked
  · exact Cert.sound certificate_two_13_checked
  · exact Cert.sound certificate_two_22_checked
  · exact Cert.sound certificate_two_58_checked
  · exact Cert.sound certificate_two_202_checked
  · exact Cert.sound certificate_two_3893_checked
  · exact Cert.sound certificate_four_m11_m3_checked
  · exact Cert.sound certificate_four_m11_3_checked
  · exact Cert.sound certificate_four_m3_m2_checked
  · exact Cert.sound certificate_four_m3_m1_checked
  · exact Cert.sound certificate_four_m3_1_checked
  · exact Cert.sound certificate_four_m3_2_checked
  · exact Cert.sound certificate_four_2_m1_checked
  · exact Cert.sound certificate_four_2_1_checked
  · exact Cert.sound certificate_four_3_m2_checked
  · exact Cert.sound certificate_four_3_m1_checked
  · exact Cert.sound certificate_four_3_1_checked
  · exact Cert.sound certificate_four_3_2_checked
  · exact Cert.sound certificate_four_11_m3_checked
  · exact Cert.sound certificate_four_11_3_checked
  · exact Cert.sound certificate_eight_1_checked
  · exact Cert.sound certificate_eight_3_checked
  · exact Cert.sound certificate_eight_5_checked
  · exact Cert.sound certificate_eight_7_checked
end LucasDescent

namespace LucasDescent
open OMA.S_oeis_a221471
def signedAnchors : List (Anchor×Anchor) := [(⟨0,0,2,0⟩,⟨1,0,1,1⟩),
  (⟨2,0,3,1⟩,⟨0,1,-1,1⟩),
  (⟨3,0,4,2⟩,⟨2,0,3,1⟩),
  (⟨3,0,4,2⟩,⟨0,2,3,-1⟩),
  (⟨4,0,7,3⟩,⟨0,7,-29,13⟩),
  (⟨5,0,11,5⟩,⟨0,0,2,0⟩),
  (⟨5,0,11,5⟩,⟨4,0,7,3⟩),
  (⟨5,0,11,5⟩,⟨0,4,7,-3⟩),
  (⟨8,0,47,21⟩,⟨5,0,11,5⟩),
  (⟨11,0,199,89⟩,⟨2,0,3,1⟩),
  (⟨11,0,199,89⟩,⟨0,2,3,-1⟩),
  (⟨17,0,3571,1597⟩,⟨12,0,322,144⟩),
  (⟨17,0,3571,1597⟩,⟨0,12,322,-144⟩),
  (⟨0,8,47,-21⟩,⟨5,0,11,5⟩),
  (⟨0,4,7,-3⟩,⟨0,7,-29,13⟩),
  (⟨0,2,3,-1⟩,⟨0,1,-1,1⟩)]

def Covers (p : Anchor×Anchor) (a b : ℕ) : Prop :=
  Row.two (paritySign a*p.1.luc-paritySign b*p.2.luc) ∈ knownRows ∨
  Row.four (phaseA p.1.luc a-phaseA p.2.luc b) (phaseB p.1.fib a-phaseB p.2.fib b) ∈ knownRows ∨
  (p.1.luc=2 ∧ p.1.fib=0 ∧ p.2.luc=1 ∧ p.2.fib=1 ∧
    a%4=2 ∧ b%2=1 ∧ Row.eight b∈knownRows)

instance (p : Anchor×Anchor) (a b : ℕ) : Decidable (Covers p a b) := by
  unfold Covers; infer_instance

def anchorFacts (p : Anchor×Anchor) : Prop :=
  p.1.valid=true ∧ p.2.valid=true ∧ p.1.pos≤17 ∧
    ∀ a b : Fin 8, (a.val%2≠0 ∨ b.val%2≠0) → Covers p a.val b.val

instance (p : Anchor×Anchor) : Decidable (anchorFacts p) := by
  unfold anchorFacts; infer_instance

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem anchor_facts {p : Anchor×Anchor} (h : p∈signedAnchors) : anchorFacts p := by
  have checked : signedAnchors.all (fun p => decide (anchorFacts p))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked p h)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem initial_anchor {i j : ℕ} {m : ℤ} (par : i%2≠j%2) (eq : m^2=L i-L j) :
    ∃ p ∈ signedAnchors, p.1.pos ≤ i ∧ p.2.pos ≤ j ∧
      55440 ∣ (i-p.1.pos+p.1.neg) ∧ 55440 ∣ (j-p.2.pos+p.2.neg) := by
  have h := base_sieve par eq
  simp only [base55440,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · refine ⟨(⟨0,0,2,0⟩,⟨1,0,1,1⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨2,0,3,1⟩,⟨0,1,-1,1⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨3,0,4,2⟩,⟨2,0,3,1⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨3,0,4,2⟩,⟨0,2,3,-1⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨4,0,7,3⟩,⟨0,7,-29,13⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨5,0,11,5⟩,⟨0,0,2,0⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨5,0,11,5⟩,⟨4,0,7,3⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨5,0,11,5⟩,⟨0,4,7,-3⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨8,0,47,21⟩,⟨5,0,11,5⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨11,0,199,89⟩,⟨2,0,3,1⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨11,0,199,89⟩,⟨0,2,3,-1⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨17,0,3571,1597⟩,⟨12,0,322,144⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨17,0,3571,1597⟩,⟨0,12,322,-144⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨0,8,47,-21⟩,⟨5,0,11,5⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨0,4,7,-3⟩,⟨0,7,-29,13⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨0,2,3,-1⟩,⟨0,1,-1,1⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
end LucasDescent

namespace LucasDescent
open NumberTheorySymbols jacobiSym OMA.S_oeis_a221471 OMA.A221471

def level (n : ℕ) : ℕ := 55440 * 2^n

theorem level_factor {u n : ℕ} (h : u∣Q) : level n=2*index u n*(Q/u) := by
  have fq : u*(Q/u)=Q := Nat.mul_div_cancel' h
  calc
    level n = 16*2^n*Q := by dsimp [level,Q]; ring
    _ = 16*2^n*(u*(Q/u)) := by rw [fq]
    _ = _ := by unfold index; ring

theorem sign_product {q : ℕ} (ho : q%2=1) (a : ℕ) :
    paritySign (a*q)=paritySign a := by simp [paritySign,Nat.mul_mod,ho]

theorem phase_product (x : ℤ) {q : ℕ} (ho : q%2=1) (a : ℕ) :
    phaseA x (a*q)=phaseA x a ∧ phaseB x (a*q)=twist q (phaseB x a) := by
  have p : q%4=1 ∨ q%4=3 := by omega
  have ha := Nat.mod_lt a (by decide : 0<4)
  unfold phaseA phaseB twist
  rw [Nat.mul_mod]
  generalize a%4=r at ha ⊢
  interval_cases r <;> rcases p with h|h <;> simp [h]

theorem twist_sub (q : ℕ) (a b : ℤ) : twist q a-twist q b=twist q (a-b) := by
  unfold twist; split <;> ring

theorem exclude_two {c f e g m : ℤ} {n a b : ℕ}
    (eq : 2*m^2 = score c f (level n*a)-score e g (level n*b))
    (hr : (Row.two (paritySign a*c-paritySign b*e)).proved) : False := by
  obtain ⟨u,d,_,div,od,hodd,dv,neg⟩ := hr n
  let t := index u n
  have ht := index_even u n
  have p := (phase_two c f ht dv (a*(Q/u))).sub (phase_two e g ht dv (b*(Q/u)))
  rw [sign_product od,sign_product od] at p
  rw [show 2*t*(a*(Q/u))=level n*a by rw [level_factor div]; dsimp [t]; ring,
      show 2*t*(b*(Q/u))=level n*b by rw [level_factor div]; dsimp [t]; ring,←eq,←mul_sub] at p
  exact no_negative_square (cancel_double hodd p) neg

theorem exclude_four {c f e g m : ℤ} {n a b : ℕ}
    (eq : 2*m^2 = score c f (level n*a)-score e g (level n*b))
    (hr : (Row.four (phaseA c a-phaseA e b) (phaseB f a-phaseB g b)).proved) : False := by
  obtain ⟨u,d,_,div,od,hodd,dv,neg⟩ := hr n
  let t := index u n
  let U := L t
  let V := F t
  let A := phaseA c a-phaseA e b
  let B := twist (Q/u) (phaseB f a-phaseB g b)
  change J(A*V-B*U|d)*J(V|d)= -1 at neg
  have pa := phase_four c f dv (a*(Q/u))
  have pb := phase_four e g dv (b*(Q/u))
  rw [(phase_product c od a).1,(phase_product f od a).2,
      show 2*t*(a*(Q/u))=level n*a by rw [level_factor div]; dsimp [t]; ring] at pa
  rw [(phase_product e od b).1,(phase_product g od b).2,
      show 2*t*(b*(Q/u))=level n*b by rw [level_factor div]; dsimp [t]; ring] at pb
  have p := pa.sub pb
  rw [←eq] at p
  have p0 : 2*m^2 ≡ 2*A+5*U*V*B [ZMOD (d:ℤ)] := by
    convert p using 1
    dsimp only [A,B,U,V,t]
    rw [←twist_sub]; ring
  have ht := index_even u n
  have pell := fib_lucas_pell t
  rw [ht.neg_one_pow,mul_one] at pell
  have hdouble := lucas_double t
  rw [ht.neg_one_pow,mul_one] at hdouble
  have hh : 5*V^2+2=L (2*t) := by dsimp [V,F]; linarith only [pell,hdouble]
  have zz : 5*V^2 ≡ -2 [ZMOD (d:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show -2-5*V^2= -L (2*t) by linarith only [hh]]
    exact dvd_neg.mpr dv
  have pf := p0.mul_right V
  rw [show (2*A+5*U*V*B)*V=(2*A)*V+(5*V^2)*(U*B) by ring] at pf
  have hcon := pf.trans ((Int.ModEq.refl (n:=(d:ℤ)) ((2*A)*V)).add (zz.mul_right (U*B)))
  have con : 2*(V*m^2) ≡ 2*(A*V-B*U) [ZMOD (d:ℤ)] := by convert hcon using 1 <;> ring
  have h := jacobiSym.mod_left' (cancel_double hodd con)
  rw [jacobiSym.mul_left,jacobiSym.pow_left] at h
  rw [←h] at neg
  nlinarith only [neg,sq_nonneg (J(V|d)*J(m|d))]

theorem lum_shift {w d : ℕ} (hw : Even w) (dv : (d:ℤ)∣L w) (n k : ℕ) :
    L (n+2*w*k) ≡ paritySign k*L n [ZMOD (d:ℤ)] := by
  have h := lucas_shift n w k
  rw [hw.neg_one_pow,minus_one_pow] at h
  exact Int.ModEq.of_dvd dv h

theorem eighth_upper {t d a : ℕ} (dv : (d:ℤ)∣L (4*t)) (ha : a%4=2) :
    L (2*t*a) ≡ 0 [ZMOD (d:ℤ)] := by
  have h := lum_shift (show Even (4*t) from ⟨2*t,by omega⟩) dv (4*t) (a/4)
  have he : 4*t+2*(4*t)*(a/4)=2*t*a := by
    have hh := Nat.mod_add_div a 4
    rw [ha] at hh
    calc
      _=2*t*(2+4*(a/4)) := by ring
      _=_ := by rw [hh]
  rw [he] at h
  have z : L (4*t) ≡ 0 [ZMOD (d:ℤ)] := Int.modEq_zero_iff_dvd.mpr dv
  simpa using h.trans (z.mul_left (paritySign (a/4)))

theorem eighth_lower {t d k : ℕ} (ht : 0<t) (dv : (d:ℤ)∣L (4*t)) (hk : k%2=1) :
    -L (1+2*t*k) ≡ eighthSign k*L (eighthIndex k t) [ZMOD (d:ℤ)] := by
  have h := lum_shift (show Even (4*t) from ⟨2*t,by omega⟩) dv (1+2*t*(k%4)) (k/4)
  rw [show 1+2*t*(k%4)+2*(4*t)*(k/4)=1+2*t*k by
    calc
      _=1+2*t*(k%4+4*(k/4)) := by ring
      _=_ := by rw [Nat.mod_add_div]] at h
  have od : Odd (2*t+1) := ⟨t,by omega⟩
  have tr := lucas_trace (2*t-1) (2*t+1)
  rw [show 2*t-1+2*(2*t+1)=1+2*t*3 by omega,
    show 2*t-1+(2*t+1)=4*t by omega,od.neg_one_pow] at tr
  have reflect : L (1+2*t*3) ≡ L (2*t-1) [ZMOD (d:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show L (2*t-1)-L (1+2*t*3)=-(L (2*t+1)*L (4*t)) by linarith only [tr]]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right dv _)
  have hr : k%8=1 ∨ k%8=3 ∨ k%8=5 ∨ k%8=7 := by omega
  rcases hr with q|q|q|q
  all_goals
    first | have r : k%4=1 := by omega | have r : k%4=3 := by omega
    first | have s : k/4%2=0 := by omega | have s : k/4%2=1 := by omega
    rw [r] at h
    simp only [paritySign,s,if_true,if_false,one_ne_zero,one_mul,neg_one_mul,mul_one] at h
    simp [eighthSign,eighthIndex,eighthHigh,q]
    have hn := h.neg
    try simp only [neg_neg] at hn
    first | simpa [Nat.add_comm 1] using hn
          | simpa using hn.trans reflect.neg
          | simpa using hn.trans reflect

theorem exclude_eight {m : ℤ} {n a b : ℕ} (ha : a%4=2) (hb : b%2=1)
    (eq : m^2=L (level n*a)-L (1+level n*b))
    (hr : (Row.eight (b%8)).proved) : False := by
  obtain ⟨u,d,hup,div,od,hodd,dv,neg⟩ := hr n
  let t := index u n
  let q := Q/u
  have hu' : 0<t := by dsimp [t,index]; positivity
  have aq : (a*q)%4=2 := by
    have h : q%4=1 ∨ q%4=3 := by change q%2=1 at od; omega
    rw [Nat.mul_mod,ha]; rcases h with h|h <;> rw [h]
  have bq : (b*q)%2=1 := by rw [Nat.mul_mod,hb,show q%2=1 from od]
  have upper := eighth_upper dv aq
  have lower := eighth_lower hu' dv bq
  have eA : level n*a=2*t*(a*q) := by rw [level_factor div]; dsimp [q,t]; ring
  have eB : level n*b=2*t*(b*q) := by rw [level_factor div]; dsimp [q,t]; ring
  rw [eA,eB] at eq
  have hbig := upper.sub (Int.ModEq.refl (n:=(d:ℤ)) (L (1+2*t*(b*q))))
  rw [←eq,zero_sub] at hbig
  have con := hbig.trans lower
  have mod8 : (b*q)%8=((b%8)*q)%8 := by simp [Nat.mul_mod]
  have signs : eighthSign (b*q)=eighthSign ((b%8)*q) := by simp only [eighthSign,mod8]
  have inds : eighthIndex (b*q) t=eighthIndex ((b%8)*q) t := by
    unfold eighthIndex eighthHigh; rw [mod8]
  rw [signs,inds] at con
  exact no_negative_square con neg

end LucasDescent

namespace LucasDescent
open OMA.S_oeis_a221471

theorem even_lifts {p : Anchor×Anchor} (hp : p∈signedAnchors) {n a b : ℕ} {m : ℤ}
    (eq : 2*m^2=score p.1.luc p.1.fib (level n*a)-score p.2.luc p.2.fib (level n*b)) :
    a%2=0 ∧ b%2=0 := by
  by_contra h
  have ha : (a%8)%2=a%2 := Nat.mod_mod_of_dvd _ (by decide)
  have hb : (b%8)%2=b%2 := Nat.mod_mod_of_dvd _ (by decide)
  have ha4 : (a%8)%4=a%4 := Nat.mod_mod_of_dvd _ (by decide)
  have hb4 : (b%8)%4=b%4 := Nat.mod_mod_of_dvd _ (by decide)
  have hc := (anchor_facts hp).2.2.2 ⟨a%8,Nat.mod_lt _ (by decide)⟩
    ⟨b%8,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  change Covers p (a%8) (b%8) at hc
  unfold Covers at hc
  rcases hc with htwo|hfour|⟨c1,f1,c2,f2,ap,bp,height⟩
  · apply exclude_two eq
    apply knownRows_sound
    simpa only [paritySign,ha,hb] using htwo
  · apply exclude_four eq
    apply knownRows_sound
    simpa only [phaseA,phaseB,ha4,hb4] using hfour
  · have le := lucas_plus (level n*b)
    have actual : m^2=L (level n*a)-L (1+level n*b) := by
      rw [c1,f1,c2,f2] at eq
      simp only [score,mul_zero,zero_mul,add_zero,one_mul,mul_one] at eq
      rw [Nat.add_comm 1]; linarith only [eq,le]
    exact exclude_eight (ha4 ▸ ap) (hb ▸ bp) actual (knownRows_sound height)

theorem opposite_small {i j : ℕ} {m : ℤ} (par : i%2≠j%2) (hm : m^2=L i-L j) : i≤17 := by
  obtain ⟨p,hp,hi,hj,dx,dy⟩ := initial_anchor par hm
  let X := i-p.1.pos+p.1.neg
  let Y := j-p.2.pos+p.2.neg
  have ⟨ok1,ok2,bound,_⟩ := anchor_facts hp
  have hu := Anchor.shift ok1 (i-p.1.pos)
  have hv := Anchor.shift ok2 (j-p.2.pos)
  rw [show p.1.pos+(i-p.1.pos)=i by omega,show p.1.neg+(i-p.1.pos)=X by dsimp [X]; omega] at hu
  rw [show p.2.pos+(j-p.2.pos)=j by omega,show p.2.neg+(j-p.2.pos)=Y by dsimp [Y]; omega] at hv
  have eq : 2*m^2=score p.1.luc p.1.fib X-score p.2.luc p.2.fib Y := by linarith only [hm,hu,hv]
  have tower (n : ℕ) : level n ∣ X ∧ level n ∣ Y := by
    induction n with
    | zero => simpa only [level,pow_zero,mul_one] using And.intro dx dy
    | succ n ih =>
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ih
      rw [ha,hb] at eq
      obtain ⟨aa,bb⟩ := even_lifts hp eq
      have va := Nat.dvd_of_mod_eq_zero aa
      have vb := Nat.dvd_of_mod_eq_zero bb
      obtain ⟨a',hea⟩ := va
      obtain ⟨b',heb⟩ := vb
      rw [ha,hb,hea,heb]
      exact ⟨⟨a',by unfold level; rw [pow_succ]; ring⟩,⟨b',by unfold level; rw [pow_succ]; ring⟩⟩
  have zero : X=0 := by
    by_contra hn
    have lo := Nat.le_of_dvd (by omega : 0<X) (tower X).1
    have big : X<2^X := Nat.lt_two_pow_self
    unfold level at lo
    omega
  dsimp [X] at zero
  omega

end LucasDescent

-- Step proof (proverF2s for @YevhenDiachenko0): opposite parities, so the copied lemma
-- LucasDescent.opposite_small bounds the larger index by 17, against 9 <= k; the step is vacuous.
theorem OMA.solution : OMA.R_oeis_a221471_R2.H2 := by
  intro k j m hk hj
  intros
  rename_i hm
  have := LucasDescent.opposite_small (by omega) hm
  omega
