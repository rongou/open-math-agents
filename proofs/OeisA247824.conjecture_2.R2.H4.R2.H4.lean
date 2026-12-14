import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R2

/-!
# Relative prime counts at large endpoints

The interval and Lucas certificates are due to @VestigeClub (PR 30070).
The sieve uses products of distinct primes since coprimality is independent
of their multiplicities in a factorial.
-/
-- Credit: @gearashi
namespace WindowRanks
open Nat

def remPower (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%p
  | f+1, e =>
    let v := remPower p a f (e/2)
    (v^2*(if e%2=1 then a else 1))%p

private theorem rem_bound (p a f e : ℕ) (hp : 0 < p) : remPower p a f e < p := by
  cases f <;> exact Nat.mod_lt _ hp

private theorem rem_cast (p a f e : ℕ) (bound : e < 2^f) :
    ((remPower p a f e : ℕ) : ZMod p) = (a:ZMod p)^e := by
  induction f generalizing e with
  | zero =>
    have eq : e=0 := by simpa using bound
    subst e
    simp [remPower,ZMod.natCast_mod]
  | succ f ih =>
    have half : e/2 < 2^f := by rw [pow_succ] at bound; omega
    rw [remPower,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,ih _ half,←pow_mul]
    by_cases bit : e%2=1
    · rw [if_pos bit,←pow_succ]
      congr 1
      omega
    · rw [if_neg bit,Nat.cast_one,mul_one]
      congr 1
      omega

private theorem rem_one (p a f e : ℕ) (hp : 1 < p) (h : e < 2^f) :
    (a:ZMod p)^e=1 ↔ remPower p a f e=1 := by
  rw [←rem_cast p a f e h]
  simpa only [Nat.cast_one,Nat.mod_eq_of_lt (rem_bound p a f e (by omega)),Nat.mod_eq_of_lt hp]
    using ZMod.natCast_eq_natCast_iff' (remPower p a f e) 1 p

def factorProduct (fs : List (ℕ×ℕ)) : ℕ := (fs.map fun v => v.1^v.2).prod

private theorem prime_factor_mem (q : ℕ) (hq : q.Prime) (fs : List (ℕ×ℕ))
    (primes : ∀ n ∈ fs.map Prod.fst, n.Prime) (h : q ∣ factorProduct fs) :
    q ∈ fs.map Prod.fst := by
  induction fs with
  | nil => simp [factorProduct,hq.not_dvd_one] at h
  | cons v tail ih =>
    change q ∣ v.1^v.2*factorProduct tail at h
    rcases hq.dvd_mul.mp h with left|right
    · have he := Nat.prime_eq_prime_of_dvd_pow hq (primes _ (by simp)) left
      simp [he]
    · exact List.mem_cons_of_mem _ (ih (fun p h => primes p (List.mem_cons_of_mem _ h)) right)

def primeData (p a : ℕ) (fs : List (ℕ×ℕ)) : Bool :=
  decide (1 < p ∧ p < 2^46 ∧ factorProduct fs = p-1 ∧ remPower p a 46 (p-1)=1) &&
    fs.all (fun v => remPower p a 46 ((p-1)/v.1) != 1)

theorem lucasData (p a : ℕ) (fs : List (ℕ×ℕ))
    (primes : ∀ q ∈ fs.map Prod.fst, q.Prime) (data : primeData p a fs=true) : p.Prime := by
  simp only [primeData,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at data
  obtain ⟨⟨hp,cap,hf,main⟩,rest⟩ := data
  apply lucas_primality p (a:ZMod p)
  · exact (rem_one _ _ _ _ hp (by omega)).mpr main
  · intro q hq hd
    have memb := prime_factor_mem q hq fs primes (hf ▸ hd)
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp memb
    subst q
    have nz := rest v hv
    have small := Nat.div_le_self (p-1) v.1
    intro eq
    have no : remPower p a 46 ((p-1)/v.1) ≠ 1 := by simpa using nz
    exact no ((rem_one p a 46 _ hp (by omega)).mp eq)

inductive CertTree where
  | leaf
  | node (n witness : ℕ) (factors : List (ℕ×ℕ)) (left right : CertTree)

def known (n : ℕ) : CertTree → Bool
  | .leaf => false
  | .node p _ _ l r => if n=p then true else if n<p then known n l else known n r

private def lowWheel : ℕ := 0x1bc0946e5bb173bc25c4b8131ab1026
private def highWheel : ℕ := 0x1dcf29f2b1860c4bea4dfa821fc7e38f0beed4d59b3408ff58c66bb21b2c758c7f7e2075a5011bd8244e7e056f5a74c244cbbd11a995980395503d3b2f143911e6c9573e8c385322a64ba44059905202ab85661ec426b084b4353d3f9cd3f69d5039256a9e18dd4ee79144d354c0f3552577defab15b11ab1b1b1b2e354d97d433ef6b5b658a6f67093fe0d07594b978c0a3feb900816da9117b72fcf798114365311acba13bd5e3b4b0727bb0b1af41cae11777e2dd1999fda0e9963a42a43566e4e51988673942a699a1d28f910c105b2e8554da9a54a07bc691fc5a5a073dee773d30645958644cc509ba78c6f3ecc4214e6871728f26ba5f9815d57acac2ea80c90ddcb85a7623dcfb9de3f86f52a254fcc35bc590b60d7b7c042fc18d706124b19e9ce36350140758df8781b499fa96fb415fa9bb07d3bb3f9f403bf615a9b872b25648d19cdea9fc929d9f4a56914496d5c8629c969b468e8ac6d196fcfe1286f8877afd579d6aa3a4f8cf056a8158753578a21a49a4af92df820233831b6fe2b14e765c863c0de31f7f9343bc80c8c4a2f0b81c8d1a0f300c3b2cb1e60771d93a6066a3e953afe74c13e2bce8c81a90e26f8c02fd62e97cb6d6aee8368a0160cc430d4f06ad38f72d213b2d0571f6b6d0536de7c96906784213ccc29fd7f66c09518def64216d08aa9233495148ec6aa35d6be8e03dae39a7cbc3fdf18dad8254f0e30c3c6bd950e1348ca870d0892f3307a1ebd0bf5203f1408327e7ac7ef60e9eafb6b06c4049f76028af618d0996c27d24bff070059ea2601751ef26219e6692754d23f8a2689bfc16b49ac73b5cdbc3a7e5b75f0b035b187541f960b0362196b2d4087b8d2dad1210b042abdc00c098274ef91e3061c78af54081c6d619515c68e0f1db37ecdaba44b6a8381014f7b9dd2215c907a2428e85fe558f8a88a4bd8a89ca70398cc1192326717eb51056b18c4e6b1136a5e439e1e160e8138326d57608edae1d3625d80a4f66848b71a7f54c626efd2a725aaa977fb6d597c563901bcb577bca18f7521f96cf30343e46cd0e98f561d17981117223dd110136530b3c1676cf144ad6e70dcf14cc1c5ff8b89978b54d394d77e42d8301415c650c53d7d897488d5364dfdae96a73907dcaa3650b36e75f6932f9b674202ea6a6ab3cc40e883aea56d4dcd31d5ee368da9bca70b27d1b94ede3971c446950bf80e6504a9de7dd826f6d2be7c121910724fbc8ece9633bb916252089ce7201db5ba954623ecdab08ddf5e9950544514254918dc2a49c567b42db698ea7c2494e1b321851eac1618642d5d02d54729393824355f2b44193ff173ebd181ebae4646d033a00ce65fcadaefee0d621ea9af6d0ee374bed57d3c2924b8887008a4d4b04890079044cb932dce5b079845f2d6e9a3ecdc42602d5a25ce9268b32c8541fa322a8d8bf5a76795a72f29b8dd9d34b0c0cee332ac9115831264b59dbbd32a087df61f085f4cfad765341410e11d5bce76a4430a6a789facc1bfb46dc5412e1fad589c491e0ba4be2f295685af2afcd6d8d49f804aa8bb585dc3d34da2f9d5857134567438d0ab4e62f254c40eab21274931344e6d31c608a4060ef2b6da6e0966ff163b5d26f1f69bea023ac2c1607879baddb116e92ea6cd4ff9376b42ff09c3110f8f7893eb5def1e9cfa8e688070c78178fdb719774d00287afb693ac06596162b41a5bec947ebb13fe1f54fa2c8212d73b46ec39987fa5269a2ce5132fc10a42a75c799499c9590503c00939c305f3fa0e744071dfad63e01c66ee82921f91dd0abaa60bb95507ce8b777053578f392b02d4f8bea970907ab229152dc98112840808c16a27140cb2dc9544ea2fc015c6e99c3fe31b76a218932958fff4e35df3590fb4086ce054c212a4c4f521428fc79b877268490dd1b5f833561ecd9b623723d4f30b488bd1908e81cf571484d7e9c28c472c15d8144efe1332c5beb3f5e10d573e8c0fd15ea1fde15f728ff39f92af4c6e56520f5d45cff480f07b430574813a8cab73d8608a962a8b48e71bc6a0059cff41f1438524da8beb07b0ed4e07ab32e3b00f362d2991f6b7db8c6029f07bb62728391310bb906e2feff20b67612c444f1ec641f42477d4f12a3f87042f00262ef637a96c465c1d32951cf44349a794f66395ebcbc46ec40381f8f3a8605741f3c7849d469e51983a9d09e9dca379d7f4105abb2906342d3fbb7b3a68fa4d6db0ff83efac965af7720b7949c3eb52dd2654165f1430955a0f540dc7b79d3dc2112af74004a7a856ee3d854446f3a4d594ec22486745cd1fbc9f4e36827b491bd9452971d780dc37a8590f2efb03619f7df79497aeb8ef8d1d7af0f576758004d9aa573a5d6571a57097741d4e552c46dec2a4ef0660b7471957fc4da8a780ab3e401eeac9e79a4ef2f72098f16129affdd72db08e38af3a2ee0fcca56242b11d5cf8a76bc1b9ac4c518dde57fb8c53680e0099eb459196197104a4d2649ecf35166

private theorem wheel_covers (b w f : ℕ) (hf : b < 2^f)
    (hz : remPower b.factorial w f b = 0) {p : ℕ} (hp : p.Prime) (hpb : p ≤ b) :
    p ∣ w := by
  have hcast : ((w^b : ℕ) : ZMod b.factorial) = 0 := by
    rw [Nat.cast_pow, ← rem_cast _ _ _ _ hf, hz, Nat.cast_zero]
  exact hp.dvd_of_dvd_pow ((Nat.dvd_factorial hp.pos hpb).trans
    ((ZMod.natCast_eq_zero_iff _ _).mp hcast))

private theorem low_value {p : ℕ} (hp : p.Prime) (h : p ≤ 100) : p ∣ lowWheel :=
  wheel_covers 100 lowWheel 7 (by decide) (by decide +kernel) hp h

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3000000 in
private theorem high_value {p : ℕ} (hp : p.Prime) (h : p ≤ 10000) : p ∣ highWheel :=
  wheel_covers 10000 highWheel 14 (by decide) (by decide +kernel) hp h

private theorem wheel_prime (n b w : ℕ) (hn : 1 < n) (cap : n < (b+1)^2)
    (value : ∀ {p : ℕ}, p.Prime → p ≤ b → p ∣ w) (coprime : n.gcd w=1) : n.Prime := by
  by_contra comp
  have np := Nat.minFac_prime (show n≠1 by omega)
  have sq := Nat.minFac_sq_le_self (show 0 < n by omega) comp
  have small : n.minFac ≤ b := by
    by_contra! large
    have h := Nat.mul_le_mul large large
    nlinarith only [cap,sq,h]
  have fac := value np small
  have divides := Nat.dvd_gcd (Nat.minFac_dvd n) fac
  rw [coprime] at divides
  exact np.not_dvd_one divides

private def quick (n : ℕ) : Bool :=
  if n≤100 then decide n.Prime else
  if n≤10000 then n.gcd lowWheel == 1 else n.gcd highWheel == 1

private theorem quick_sound (n : ℕ) (cap : n ≤ 100000000) (h : quick n=true) : n.Prime := by
  unfold quick at h
  split_ifs at h with tiny small
  · simpa using h
  · exact wheel_prime n 100 lowWheel (by omega) (by norm_num; omega) low_value (by simpa using h)
  · exact wheel_prime n 10000 highWheel (by omega) (by norm_num; omega) high_value (by simpa using h)

private def trusted (n : ℕ) (t : CertTree) : Bool :=
  if n≤100000000 then quick n else known n t

def rowOK (all : CertTree) (n a : ℕ) (fs : List (ℕ×ℕ)) : Bool :=
  primeData n a fs && fs.all (fun v => decide (v.1 < n) && trusted v.1 all)

def treeOK (all : CertTree) : CertTree → Bool
  | .leaf => true
  | .node n a fs l r => rowOK all n a fs && treeOK all l && treeOK all r

theorem joined (all : CertTree) (n a : ℕ) (fs : List (ℕ×ℕ)) (l r : CertTree)
    (own : rowOK all n a fs=true) (low : treeOK all l=true) (high : treeOK all r=true) :
    treeOK all (.node n a fs l r)=true := by simp only [treeOK,own,low,high,Bool.and_self]

private theorem row_present (all t : CertTree) (valid : treeOK all t=true)
    (n : ℕ) (found : known n t=true) : ∃ a fs, rowOK all n a fs=true := by
  induction t with
  | leaf => simp [known] at found
  | node p a fs l r il ir =>
    simp only [treeOK,Bool.and_eq_true] at valid
    by_cases hit : n=p
    · exact ⟨a,fs,hit ▸ valid.1.1⟩
    · by_cases lt : n<p
      · exact il valid.1.2 (by simpa only [known,if_neg hit,if_pos lt] using found)
      · exact ir valid.2 (by simpa only [known,if_neg hit,if_neg lt] using found)

theorem certified (all : CertTree) (check : treeOK all all=true) (n : ℕ)
    (found : trusted n all=true) : n.Prime := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n≤100000000
    · exact quick_sound n small (by simpa only [trusted,if_pos small] using found)
    · have seen : known n all=true := by simpa only [trusted,if_neg small] using found
      obtain ⟨a,fs,ok⟩ := row_present all all check n seen
      simp only [rowOK,Bool.and_eq_true,List.all_eq_true] at ok
      apply lucasData n a fs _ ok.1
      intro q hq
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
      have smaller := ok.2 v hv
      simp only [decide_eq_true_eq] at smaller
      exact ih _ smaller.1 smaller.2

def flags (t : CertTree) : ℕ → List ℕ → Bool
  | _, [] => true
  | base, f::fs =>
    (if f=0 then trusted (base+1) t else decide (1 < f ∧ f < base+1 ∧ (base+1)%f=0)) &&
      flags t (base+1) fs

def primeSlots : List ℕ → ℕ
  | [] => 0
  | f::fs => (if f=0 then 1 else 0)+primeSlots fs

theorem relative (t : CertTree) (good : treeOK t t=true) (base : ℕ) (fs : List ℕ)
    (checked : flags t base fs=true) :
    Nat.primeCounting (base+fs.length) = Nat.primeCounting base + primeSlots fs := by
  induction fs generalizing base with
  | nil => simp [primeSlots]
  | cons f fs ih =>
    simp only [flags,Bool.and_eq_true] at checked
    obtain ⟨first,rest⟩ := checked
    have step : Nat.primeCounting (base+1) = Nat.primeCounting base +
        if (base+1).Prime then 1 else 0 := Nat.count_succ Nat.Prime (base+1)
    have primeFlag : (base+1).Prime ↔ f=0 := by
      by_cases empty : f=0
      · rw [if_pos empty] at first
        exact iff_of_true (certified t good _ first) empty
      · simp only [if_neg empty,decide_eq_true_eq] at first
        have comp : ¬(base+1).Prime := by
          intro isprime
          have div := Nat.dvd_of_mod_eq_zero first.2.2
          rcases (Nat.dvd_prime isprime).mp div with h|h <;> omega
        exact iff_of_false comp empty
    rw [show base+(f::fs).length=(base+1)+fs.length by simp;omega,ih (base+1) rest,step]
    simp only [primeSlots,primeFlag]
    omega

theorem extend (t : CertTree) (check : treeOK t t=true)
    (base lo hi prev total : ℕ) (fs : List ℕ)
    (old : Nat.primeCounting lo=Nat.primeCounting base+prev)
    (ok : flags t lo fs=true) (endpt : lo+fs.length=hi) (sum : prev+primeSlots fs=total) :
    Nat.primeCounting hi=Nat.primeCounting base+total := by
  have h := relative t check lo fs ok
  rw [endpt] at h
  omega

private def tree0_18 : CertTree := (.node 115758817 7 [(2,5),(3,1),(23,1),(103,1),(509,1)] (.node 105157469 3 [(2,2),(13,1),(547,1),(3697,1)] (.node 102579023 5 [(2,1),(7,1),(13,1),(37,1),(15233,1)] (.node 101454253 2 [(2,2),(3,1),(241,1),(35081,1)] (.node 100536671 7 [(2,1),(5,1),(13,1),(191,1),(4049,1)] .leaf .leaf) .leaf) (.node 103300643 2 [(2,1),(47,1),(313,1),(3511,1)] .leaf .leaf)) (.node 110381437 2 [(2,2),(3,2),(11,1),(278741,1)] (.node 109250747 2 [(2,1),(11,1),(4965943,1)] (.node 107676871 3 [(2,1),(3,1),(5,1),(7,1),(512747,1)] .leaf .leaf) .leaf) (.node 111271717 2 [(2,2),(3,2),(89,1),(34729,1)] .leaf .leaf))) (.node 120481511 17 [(2,1),(5,1),(12048151,1)] (.node 118542373 2 [(2,2),(3,1),(13,1),(29,1),(26203,1)] (.node 118472521 7 [(2,3),(3,1),(5,1),(37,1),(26683,1)] (.node 116591089 7 [(2,4),(3,1),(71,1),(34211,1)] .leaf .leaf) .leaf) (.node 120356009 3 [(2,3),(1621,1),(9281,1)] .leaf .leaf)) (.node 123442061 3 [(2,2),(5,1),(7,1),(881729,1)] (.node 120899111 7 [(2,1),(5,1),(2267,1),(5333,1)] .leaf .leaf) (.node 124091131 2 [(2,1),(3,1),(5,1),(97,1),(42643,1)] .leaf .leaf))))

private def tree19_36 : CertTree := (.node 148936903 3 [(2,1),(3,1),(419,1),(59243,1)] (.node 137178703 3 [(2,1),(3,2),(41,1),(269,1),(691,1)] (.node 131624657 3 [(2,4),(8226541,1)] (.node 127826921 3 [(2,3),(5,1),(13,1),(245821,1)] (.node 127141219 7 [(2,1),(3,3),(2354467,1)] .leaf .leaf) .leaf) (.node 133661287 3 [(2,1),(3,3),(11,1),(43,1),(5233,1)] .leaf .leaf)) (.node 147559723 2 [(2,1),(3,1),(3923,1),(6269,1)] (.node 140732971 2 [(2,1),(3,1),(5,1),(7,1),(17,1),(79,1),(499,1)] .leaf .leaf) (.node 147560053 6 [(2,2),(3,1),(1171,1),(10501,1)] .leaf .leaf))) (.node 181384253 2 [(2,2),(7,1),(6478009,1)] (.node 170358007 5 [(2,1),(3,1),(7,2),(13,1),(29,2),(53,1)] (.node 164272531 11 [(2,1),(3,1),(5,1),(17,1),(29,2),(383,1)] (.node 155135401 13 [(2,3),(3,1),(5,2),(7,1),(43,1),(859,1)] .leaf .leaf) .leaf) (.node 173759683 2 [(2,1),(3,1),(28959947,1)] .leaf .leaf)) (.node 186171077 2 [(2,2),(7,1),(13,2),(39343,1)] (.node 182098927 3 [(2,1),(3,2),(19,1),(532453,1)] .leaf .leaf) (.node 187162693 6 [(2,2),(3,1),(19,1),(79,1),(10391,1)] .leaf .leaf))))

private def tree0_36 : CertTree := .node 124712989 2 [(2,2),(3,1),(1879,1),(5531,1)] tree0_18 tree19_36

private def tree37_54 : CertTree := (.node 231508621 6 [(2,2),(3,2),(5,1),(7,1),(31,1),(5927,1)] (.node 217199569 13 [(2,4),(3,1),(4524991,1)] (.node 207668873 3 [(2,3),(17,1),(1526977,1)] (.node 205260917 2 [(2,2),(7,1),(7330747,1)] (.node 199245731 2 [(2,1),(5,1),(101,1),(197273,1)] .leaf .leaf) .leaf) (.node 208511621 2 [(2,2),(5,1),(883,1),(11807,1)] .leaf .leaf)) (.node 226643041 17 [(2,5),(3,2),(5,1),(13,1),(12107,1)] (.node 222169007 5 [(2,1),(23,1),(4829761,1)] .leaf .leaf) (.node 231315697 10 [(2,4),(3,3),(367,1),(1459,1)] .leaf .leaf))) (.node 278990093 2 [(2,2),(23,1),(29,1),(53,1),(1973,1)] (.node 248228161 14 [(2,6),(3,1),(5,1),(19,1),(31,1),(439,1)] (.node 240712019 2 [(2,1),(120356009,1)] (.node 232771129 7 [(2,3),(3,1),(19,1),(510463,1)] .leaf .leaf) .leaf) (.node 270871333 5 [(2,2),(3,1),(1259,1),(17929,1)] .leaf .leaf)) (.node 286003811 7 [(2,1),(5,1),(28600381,1)] (.node 281694683 2 [(2,1),(41,1),(53,1),(64817,1)] .leaf .leaf) (.node 289599521 6 [(2,5),(5,1),(7,1),(19,1),(31,1),(439,1)] .leaf .leaf))))

private def tree55_72 : CertTree := (.node 325069159 3 [(2,1),(3,1),(239,1),(397,1),(571,1)] (.node 295119959 7 [(2,1),(7,1),(21079997,1)] (.node 295119833 5 [(2,3),(7,1),(709,1),(7433,1)] (.node 295119641 3 [(2,3),(5,1),(41,1),(179951,1)] (.node 295119059 2 [(2,1),(13,1),(19,1),(597407,1)] .leaf .leaf) .leaf) (.node 295119893 2 [(2,2),(29,1),(2544137,1)] .leaf .leaf)) (.node 306634717 6 [(2,2),(3,2),(8517631,1)] (.node 302927113 7 [(2,3),(3,2),(23,1),(182927,1)] .leaf .leaf) (.node 310270799 11 [(2,1),(19,1),(53,1),(154057,1)] .leaf .leaf))) (.node 361256183 5 [(2,1),(7,1),(107,1),(349,1),(691,1)] (.node 355581517 2 [(2,2),(3,1),(727,1),(40759,1)] (.node 350569211 6 [(2,1),(5,1),(1033,1),(33937,1)] (.node 347519309 2 [(2,2),(107,1),(811961,1)] .leaf .leaf) .leaf) (.node 358361651 6 [(2,1),(5,2),(37,1),(97,1),(1997,1)] .leaf .leaf)) (.node 367674683 2 [(2,1),(43,1),(4275287,1)] (.node 366799267 7 [(2,1),(3,8),(27953,1)] .leaf .leaf) (.node 372089593 5 [(2,3),(3,3),(7,1),(67,1),(3673,1)] .leaf .leaf))))

private def tree37_72 : CertTree := .node 295118951 7 [(2,1),(5,2),(7,1),(83,1),(10159,1)] tree37_54 tree55_72

private def tree0_72 : CertTree := .node 193066319 17 [(2,1),(47,1),(2053897,1)] tree0_36 tree37_72

private def tree73_90 : CertTree := (.node 433450951 3 [(2,1),(3,1),(5,2),(271,1),(10663,1)] (.node 406151953 5 [(2,4),(3,1),(263,1),(32173,1)] (.node 387480257 3 [(2,6),(6054379,1)] (.node 384711773 2 [(2,2),(19,1),(1223,1),(4139,1)] (.node 379499447 5 [(2,1),(59,1),(397,1),(8101,1)] .leaf .leaf) .leaf) (.node 400983887 5 [(2,1),(23,1),(8717041,1)] .leaf .leaf)) (.node 411180673 13 [(2,7),(3,1),(7,1),(19,1),(83,1),(97,1)] (.node 406509193 5 [(2,3),(3,4),(627329,1)] .leaf .leaf) (.node 421140931 7 [(2,1),(3,1),(5,1),(7,1),(41,2),(1193,1)] .leaf .leaf))) (.node 478929613 6 [(2,2),(3,1),(7,1),(1789,1),(3187,1)] (.node 458840483 2 [(2,1),(71,1),(491,1),(6581,1)] (.node 451997141 2 [(2,2),(5,1),(7,1),(1693,1),(1907,1)] (.node 434399153 5 [(2,4),(11,1),(823,1),(2999,1)] .leaf .leaf) .leaf) (.node 473889979 2 [(2,1),(3,2),(1039,1),(25339,1)] .leaf .leaf)) (.node 517979261 2 [(2,2),(5,1),(599,1),(43237,1)] (.node 504381103 3 [(2,1),(3,1),(84063517,1)] .leaf .leaf) (.node 521279137 5 [(2,5),(3,2),(7,1),(19,1),(31,1),(439,1)] .leaf .leaf))))

private def tree91_108 : CertTree := (.node 590237827 2 [(2,1),(3,1),(98372971,1)] (.node 581708089 33 [(2,3),(3,3),(13,1),(23,1),(9007,1)] (.node 579035803 2 [(2,1),(3,1),(96505967,1)] (.node 572875211 2 [(2,1),(5,1),(97,1),(590593,1)] (.node 541602043 2 [(2,1),(3,1),(61,1),(167,1),(8861,1)] .leaf .leaf) .leaf) (.node 579198881 3 [(2,5),(5,1),(13,1),(23,1),(12107,1)] .leaf .leaf)) (.node 590237789 2 [(2,2),(7,1),(3209,1),(6569,1)] (.node 590237771 2 [(2,1),(5,1),(59,1),(1000403,1)] .leaf .leaf) (.node 590237803 2 [(2,1),(3,2),(7,1),(11,1),(425857,1)] .leaf .leaf))) (.node 590238007 5 [(2,1),(3,1),(23,1),(59,1),(72493,1)] (.node 590237911 3 [(2,1),(3,2),(5,1),(71,1),(92369,1)] (.node 590237903 5 [(2,1),(295118951,1)] (.node 590237867 2 [(2,1),(43,1),(1171,1),(5861,1)] .leaf .leaf) .leaf) (.node 590237969 3 [(2,4),(41,1),(899753,1)] .leaf .leaf)) (.node 590238037 5 [(2,2),(3,3),(1279,1),(4273,1)] (.node 590238017 3 [(2,6),(31,1),(97,1),(3067,1)] .leaf .leaf) (.node 590238049 13 [(2,5),(3,1),(6148313,1)] .leaf .leaf))))

private def tree73_108 : CertTree := .node 525438647 5 [(2,1),(29,1),(9059287,1)] tree73_90 tree91_108

private def tree109_126 : CertTree := (.node 590238193 15 [(2,4),(3,1),(19,1),(311,1),(2081,1)] (.node 590238133 18 [(2,2),(3,1),(11,1),(41,1),(191,1),(571,1)] (.node 590238119 7 [(2,1),(295119059,1)] (.node 590238083 2 [(2,1),(7,1),(2213,1),(19051,1)] (.node 590238071 11 [(2,1),(5,1),(59023807,1)] .leaf .leaf) .leaf) (.node 590238127 13 [(2,1),(3,2),(47,1),(697681,1)] .leaf .leaf)) (.node 590238139 2 [(2,1),(3,1),(7,1),(443,1),(31723,1)] (.node 590238137 3 [(2,3),(227,1),(325021,1)] .leaf .leaf) (.node 590238169 7 [(2,3),(3,1),(13,1),(1891789,1)] .leaf .leaf))) (.node 590238269 2 [(2,2),(19,1),(7766293,1)] (.node 590238241 13 [(2,5),(3,1),(5,1),(1229663,1)] (.node 590238227 2 [(2,1),(5039,1),(58567,1)] (.node 590238217 11 [(2,3),(3,2),(8197753,1)] .leaf .leaf) .leaf) (.node 590238251 2 [(2,1),(5,3),(7,1),(337279,1)] .leaf .leaf)) (.node 590238343 6 [(2,1),(3,2),(127,1),(258197,1)] (.node 590238289 19 [(2,4),(3,2),(73,1),(56149,1)] .leaf .leaf) (.node 590238349 2 [(2,2),(3,1),(7,1),(7026647,1)] .leaf .leaf))))

private def tree127_144 : CertTree := (.node 590238547 2 [(2,1),(3,1),(79,1),(101,1),(12329,1)] (.node 590238431 17 [(2,1),(5,1),(37,1),(1595239,1)] (.node 590238373 2 [(2,2),(3,1),(5189,1),(9479,1)] (.node 590238371 2 [(2,1),(5,1),(1433,1),(41189,1)] (.node 590238367 3 [(2,1),(3,1),(98373061,1)] .leaf .leaf) .leaf) (.node 590238377 5 [(2,3),(7,1),(13,1),(67,1),(12101,1)] .leaf .leaf)) (.node 590238499 3 [(2,1),(3,1),(313,1),(467,1),(673,1)] (.node 590238461 2 [(2,2),(5,1),(7,1),(41,1),(102829,1)] .leaf .leaf) (.node 590238527 5 [(2,1),(4639,1),(63617,1)] .leaf .leaf))) (.node 590238631 6 [(2,1),(3,3),(5,1),(223,1),(9803,1)] (.node 590238611 2 [(2,1),(5,1),(13,1),(19,2),(12577,1)] (.node 590238601 19 [(2,3),(3,1),(5,2),(7,1),(140533,1)] (.node 590238599 11 [(2,1),(97,1),(3042467,1)] .leaf .leaf) .leaf) (.node 590238613 2 [(2,2),(3,2),(1663,1),(9859,1)] .leaf .leaf)) (.node 590238679 6 [(2,1),(3,1),(98373113,1)] (.node 590238641 3 [(2,4),(5,1),(17,1),(43,1),(10093,1)] .leaf .leaf) (.node 590238707 2 [(2,1),(41,1),(109,1),(66037,1)] .leaf .leaf))))

private def tree109_144 : CertTree := .node 590238353 3 [(2,4),(11,1),(3353627,1)] tree109_126 tree127_144

private def tree73_144 : CertTree := .node 590238053 2 [(2,2),(23,1),(71,1),(109,1),(829,1)] tree73_108 tree109_144

private def tree0_144 : CertTree := .node 372342169 14 [(2,3),(3,2),(11,2),(79,1),(541,1)] tree0_72 tree73_144

private def tree145_163 : CertTree := (.node 590238863 5 [(2,1),(79,1),(233,1),(16033,1)] (.node 590238767 5 [(2,1),(13,1),(149,1),(151,1),(1009,1)] (.node 590238749 2 [(2,2),(11,1),(101,1),(132817,1)] (.node 590238739 2 [(2,1),(3,5),(1214483,1)] (.node 590238731 2 [(2,1),(5,1),(83,1),(711131,1)] .leaf .leaf) .leaf) (.node 590238751 3 [(2,1),(3,1),(5,4),(107,1),(1471,1)] .leaf .leaf)) (.node 590238821 2 [(2,2),(5,1),(29511941,1)] (.node 590238809 3 [(2,3),(73779851,1)] (.node 590238797 2 [(2,2),(7,1),(3559,1),(5923,1)] .leaf .leaf) .leaf) (.node 590238851 2 [(2,1),(5,2),(127,1),(92951,1)] .leaf .leaf))) (.node 590238923 2 [(2,1),(7,1),(13,2),(89,1),(2803,1)] (.node 590238893 2 [(2,2),(147559723,1)] (.node 590238877 2 [(2,2),(3,1),(19,1),(2588767,1)] (.node 590238871 15 [(2,1),(3,1),(5,1),(13,1),(41,1),(36913,1)] .leaf .leaf) .leaf) (.node 590238907 5 [(2,1),(3,1),(98373151,1)] .leaf .leaf)) (.node 590238953 3 [(2,3),(19,1),(41,1),(53,1),(1787,1)] (.node 590238937 5 [(2,3),(3,2),(7,1),(1171109,1)] .leaf .leaf) (.node 590238967 5 [(2,1),(3,1),(98373161,1)] .leaf .leaf))))

private def tree164_181 : CertTree := (.node 590239109 2 [(2,2),(9341,1),(15797,1)] (.node 590239021 14 [(2,2),(3,1),(5,1),(7,1),(79,1),(17789,1)] (.node 590239003 2 [(2,1),(3,1),(113,1),(383,1),(2273,1)] (.node 590238991 3 [(2,1),(3,2),(5,1),(11,1),(19,1),(31379,1)] (.node 590238983 5 [(2,1),(787,1),(374993,1)] .leaf .leaf) .leaf) (.node 590239007 5 [(2,1),(7,2),(6022847,1)] .leaf .leaf)) (.node 590239073 3 [(2,5),(797,1),(23143,1)] (.node 590239057 10 [(2,4),(3,1),(11,1),(1117877,1)] .leaf .leaf) (.node 590239103 5 [(2,1),(131,1),(2252821,1)] .leaf .leaf))) (.node 590239193 3 [(2,3),(4889,1),(15091,1)] (.node 590239147 2 [(2,1),(3,1),(7,1),(29,1),(484597,1)] (.node 590239141 10 [(2,2),(3,1),(5,1),(823,1),(11953,1)] (.node 590239129 22 [(2,3),(3,1),(479,1),(51343,1)] .leaf .leaf) .leaf) (.node 590239183 3 [(2,1),(3,1),(13,1),(7567169,1)] .leaf .leaf)) (.node 590239229 2 [(2,2),(83,1),(113,1),(15733,1)] (.node 590239211 2 [(2,1),(5,1),(11,2),(641,1),(761,1)] .leaf .leaf) (.node 590239241 3 [(2,3),(5,1),(14755981,1)] .leaf .leaf))))

private def tree145_181 : CertTree := .node 590238973 2 [(2,2),(3,2),(23,1),(29,1),(47,1),(523,1)] tree145_163 tree164_181

private def tree182_199 : CertTree := (.node 590239399 3 [(2,1),(3,1),(7,2),(2007617,1)] (.node 590239327 3 [(2,1),(3,1),(98373221,1)] (.node 590239297 5 [(2,6),(3,2),(1024721,1)] (.node 590239283 2 [(2,1),(295119641,1)] (.node 590239261 6 [(2,2),(3,2),(5,1),(13,2),(19403,1)] .leaf .leaf) .leaf) (.node 590239319 13 [(2,1),(31,1),(37,1),(257297,1)] .leaf .leaf)) (.node 590239369 7 [(2,3),(3,2),(1223,1),(6703,1)] (.node 590239343 7 [(2,1),(7,1),(11,1),(3832723,1)] .leaf .leaf) (.node 590239379 2 [(2,1),(29,1),(10176541,1)] .leaf .leaf))) (.node 590239613 2 [(2,2),(127,1),(179,1),(6491,1)] (.node 590239549 2 [(2,2),(3,4),(193,1),(9439,1)] (.node 590239537 7 [(2,4),(3,1),(47,1),(261631,1)] (.node 590239423 3 [(2,1),(3,2),(17,1),(59,1),(32693,1)] .leaf .leaf) .leaf) (.node 590239603 2 [(2,1),(3,3),(73,1),(149731,1)] .leaf .leaf)) (.node 590239627 2 [(2,1),(3,1),(17,1),(131,1),(163,1),(271,1)] (.node 590239621 10 [(2,2),(3,2),(5,1),(433,1),(7573,1)] .leaf .leaf) (.node 590239631 7 [(2,1),(5,1),(47,1),(1255829,1)] .leaf .leaf))))

private def tree200_217 : CertTree := (.node 590239879 6 [(2,1),(3,1),(7219,1),(13627,1)] (.node 590239787 2 [(2,1),(295119893,1)] (.node 590239759 3 [(2,1),(3,1),(43,1),(101,1),(22651,1)] (.node 590239751 17 [(2,1),(5,3),(19,1),(313,1),(397,1)] (.node 590239669 7 [(2,2),(3,1),(29,1),(727,1),(2333,1)] .leaf .leaf) .leaf) (.node 590239763 2 [(2,1),(7,1),(17,1),(37,1),(97,1),(691,1)] .leaf .leaf)) (.node 590239831 6 [(2,1),(3,1),(5,1),(17,1),(1157333,1)] (.node 590239829 2 [(2,2),(971,1),(151967,1)] .leaf .leaf) (.node 590239849 35 [(2,3),(3,1),(11,1),(241,1),(9277,1)] .leaf .leaf))) (.node 590239999 6 [(2,1),(3,2),(337,1),(97303,1)] (.node 590239931 2 [(2,1),(5,1),(7,1),(43,1),(157,1),(1249,1)] (.node 590239919 11 [(2,1),(295119959,1)] (.node 590239891 2 [(2,1),(3,2),(5,1),(439,1),(14939,1)] .leaf .leaf) .leaf) (.node 590239933 5 [(2,2),(3,1),(17,1),(1483,1),(1951,1)] .leaf .leaf)) (.node 590240023 5 [(2,1),(3,1),(619,1),(158923,1)] (.node 590240011 10 [(2,1),(3,1),(5,1),(19674667,1)] .leaf .leaf) (.node 590240033 3 [(2,5),(18445001,1)] .leaf .leaf))))

private def tree182_217 : CertTree := .node 590239667 2 [(2,1),(295119833,1)] tree182_199 tree200_217

private def tree145_217 : CertTree := .node 590239249 7 [(2,4),(3,1),(23,1),(534637,1)] tree145_181 tree182_217

private def tree218_235 : CertTree := (.node 590240269 2 [(2,2),(3,2),(16395563,1)] (.node 590240207 5 [(2,1),(19,1),(37,1),(419801,1)] (.node 590240159 11 [(2,1),(2029,1),(145451,1)] (.node 590240143 3 [(2,1),(3,3),(10930373,1)] (.node 590240129 3 [(2,7),(4611251,1)] .leaf .leaf) .leaf) (.node 590240177 3 [(2,4),(2551,1),(14461,1)] .leaf .leaf)) (.node 590240239 6 [(2,1),(3,1),(7,1),(17,1),(826667,1)] (.node 590240213 2 [(2,2),(147560053,1)] .leaf .leaf) (.node 590240267 6 [(2,1),(7,1),(11,1),(3832729,1)] .leaf .leaf))) (.node 643958267 5 [(2,1),(7,1),(17,1),(103,1),(109,1),(241,1)] (.node 612141823 5 [(2,1),(3,2),(89,1),(139,1),(2749,1)] (.node 603154423 3 [(2,1),(3,2),(13,1),(2577583,1)] (.node 597694247 5 [(2,1),(179,1),(1669537,1)] .leaf .leaf) .leaf) (.node 635791003 2 [(2,1),(3,1),(7,1),(11,1),(1376171,1)] .leaf .leaf)) (.node 660901991 7 [(2,1),(5,1),(7,1),(9441457,1)] (.node 660238681 26 [(2,3),(3,1),(5,1),(5501989,1)] .leaf .leaf) (.node 662209543 3 [(2,1),(3,2),(36789419,1)] .leaf .leaf))))

private def tree236_253 : CertTree := (.node 804352579 2 [(2,1),(3,1),(9601,1),(13963,1)] (.node 758439733 2 [(2,2),(3,1),(67,1),(239,1),(3947,1)] (.node 716723303 5 [(2,1),(358361651,1)] (.node 715428911 7 [(2,1),(5,1),(7,2),(1460059,1)] (.node 706677487 3 [(2,1),(3,1),(271,1),(434611,1)] .leaf .leaf) .leaf) (.node 744684443 2 [(2,1),(19,1),(19596959,1)] .leaf .leaf)) (.node 789354529 7 [(2,5),(3,1),(89,1),(92387,1)] (.node 762966697 5 [(2,3),(3,1),(5501,1),(5779,1)] .leaf .leaf) (.node 792739411 2 [(2,1),(3,1),(5,1),(17,1),(1554391,1)] .leaf .leaf))) (.node 868798439 11 [(2,1),(149,1),(2915431,1)] (.node 843498847 37 [(2,1),(3,4),(5206783,1)] (.node 834613231 14 [(2,1),(3,1),(5,1),(11,2),(43,1),(5347,1)] (.node 816429401 3 [(2,3),(5,2),(4082147,1)] .leaf .leaf) .leaf) (.node 868798429 2 [(2,2),(3,1),(72399869,1)] .leaf .leaf)) (.node 904436549 2 [(2,2),(41,1),(557,1),(9901,1)] (.node 894516923 2 [(2,1),(13,1),(19,1),(1019,1),(1777,1)] .leaf .leaf) (.node 930812401 11 [(2,4),(3,2),(5,2),(7,1),(43,1),(859,1)] .leaf .leaf))))

private def tree218_253 : CertTree := .node 682595759 17 [(2,1),(13,1),(31,1),(37,1),(47,1),(487,1)] tree218_235 tree236_253

private def tree254_271 : CertTree := (.node 1737470213 2 [(2,2),(43,1),(2917,1),(3463,1)] (.node 1445778133 2 [(2,2),(3,1),(120481511,1)] (.node 1303197677 2 [(2,2),(11,1),(1217,1),(24337,1)] (.node 1296067901 3 [(2,2),(5,2),(19,1),(682141,1)] (.node 1013756083 2 [(2,1),(3,1),(11933,1),(14159,1)] .leaf .leaf) .leaf) (.node 1303197827 2 [(2,1),(7,2),(13297937,1)] .leaf .leaf)) (.node 1606141013 2 [(2,2),(7,2),(8194597,1)] (.node 1566668057 3 [(2,3),(41,1),(839,1),(5693,1)] .leaf .leaf) (.node 1644722693 2 [(2,2),(411180673,1)] .leaf .leaf))) (.node 1892834443 2 [(2,1),(3,2),(105157469,1)] (.node 1759519327 5 [(2,1),(3,1),(2003,1),(146407,1)] (.node 1737597083 2 [(2,1),(13,1),(19,1),(59,1),(59617,1)] (.node 1737596621 2 [(2,2),(5,1),(443,1),(196117,1)] .leaf .leaf) .leaf) (.node 1862325359 11 [(2,1),(931162679,1)] .leaf .leaf)) (.node 1925696153 3 [(2,3),(240712019,1)] (.node 1899316753 5 [(2,4),(3,1),(1051,1),(37649,1)] .leaf .leaf) (.node 2002890907 2 [(2,1),(3,2),(111271717,1)] .leaf .leaf))))

private def tree272_289 : CertTree := (.node 2410258549 2 [(2,2),(3,1),(199,1),(1009321,1)] (.node 2137188793 7 [(2,3),(3,1),(89049533,1)] (.node 2086533077 2 [(2,2),(1571,1),(332039,1)] (.node 2074048213 5 [(2,2),(3,1),(17,1),(1237,1),(8219,1)] (.node 2031503633 3 [(2,4),(109,1),(1164853,1)] .leaf .leaf) .leaf) (.node 2133111751 12 [(2,1),(3,1),(5,3),(7,1),(11,1),(43,1),(859,1)] .leaf .leaf)) (.node 2346025771 2 [(2,1),(3,2),(5,1),(11,1),(67,1),(113,1),(313,1)] (.node 2313156971 2 [(2,1),(5,1),(231315697,1)] .leaf .leaf) (.node 2351995301 2 [(2,2),(5,2),(61,1),(385573,1)] .leaf .leaf))) (.node 2606395009 37 [(2,7),(3,1),(7,1),(969641,1)] (.node 2606394853 2 [(2,2),(3,2),(233,1),(310729,1)] (.node 2570174413 5 [(2,2),(3,1),(13,1),(31,1),(131,1),(4057,1)] (.node 2448567293 2 [(2,2),(612141823,1)] .leaf .leaf) .leaf) (.node 2606394883 5 [(2,1),(3,1),(7,1),(13,1),(17,1),(19,1),(14779,1)] .leaf .leaf)) (.node 2801012587 2 [(2,1),(3,1),(67,1),(113,1),(197,1),(313,1)] (.node 2606395399 3 [(2,1),(3,1),(113,1),(3844241,1)] .leaf .leaf) (.node 2879545649 3 [(2,4),(7,1),(25710229,1)] .leaf .leaf))))

private def tree254_289 : CertTree := .node 2007634583 5 [(2,1),(19,1),(52832489,1)] tree254_271 tree272_289

private def tree218_289 : CertTree := .node 931162679 13 [(2,1),(19,2),(43,1),(89,1),(337,1)] tree218_253 tree254_289

private def tree145_289 : CertTree := .node 590240041 11 [(2,3),(3,1),(5,1),(13,1),(71,1),(73,2)] tree145_217 tree218_289

private def tree0_289 : CertTree := .node 590238713 3 [(2,3),(7,2),(1505711,1)] tree0_144 tree145_289

private def tree290_308 : CertTree := (.node 3724650719 11 [(2,1),(1862325359,1)] (.node 3293352089 3 [(2,3),(13,1),(31666847,1)] (.node 3023713039 6 [(2,1),(3,1),(37,2),(368117,1)] (.node 2994603089 3 [(2,4),(187162693,1)] (.node 2967364859 2 [(2,1),(17,1),(113,1),(772349,1)] .leaf .leaf) .leaf) (.node 3209493587 2 [(2,1),(13,1),(123442061,1)] .leaf .leaf)) (.node 3656763013 2 [(2,2),(3,1),(7,1),(73,1),(596341,1)] (.node 3412978799 23 [(2,1),(137,1),(421,1),(29587,1)] (.node 3361215103 3 [(2,1),(3,1),(7,1),(19,1),(179,1),(23531,1)] .leaf .leaf) .leaf) (.node 3685053103 3 [(2,1),(3,1),(467,1),(1315151,1)] .leaf .leaf))) (.node 4089974131 2 [(2,1),(3,2),(5,1),(11,1),(67,1),(197,1),(313,1)] (.node 3989931599 11 [(2,1),(1619,1),(1232221,1)] (.node 3979663553 5 [(2,6),(17,1),(79,1),(46301,1)] (.node 3742243537 10 [(2,4),(3,1),(77963407,1)] .leaf .leaf) .leaf) (.node 3992804119 3 [(2,1),(3,4),(24646939,1)] .leaf .leaf)) (.node 4267309303 3 [(2,1),(3,2),(1723,1),(137593,1)] (.node 4095574577 3 [(2,4),(53,1),(83,1),(58189,1)] .leaf .leaf) (.node 4412096197 2 [(2,2),(3,1),(367674683,1)] .leaf .leaf))))

private def tree309_326 : CertTree := (.node 5723431289 3 [(2,3),(715428911,1)] (.node 5212791371 2 [(2,1),(5,1),(521279137,1)] (.node 5212790021 2 [(2,2),(5,1),(29,1),(41,1),(223,1),(983,1)] (.node 5212789691 2 [(2,1),(5,1),(23,1),(22664303,1)] (.node 5140348819 2 [(2,1),(3,1),(11,1),(983,1),(79231,1)] .leaf .leaf) .leaf) (.node 5212790993 3 [(2,4),(101,1),(3225737,1)] .leaf .leaf)) (.node 5336783843 2 [(2,1),(13,1),(205260917,1)] (.node 5212791491 2 [(2,1),(5,1),(11833,1),(44053,1)] .leaf .leaf) (.node 5705766379 2 [(2,1),(3,2),(13,1),(24383617,1)] .leaf .leaf))) (.node 7394673227 2 [(2,1),(17,1),(31,1),(7015819,1)] (.node 6128182231 3 [(2,1),(3,1),(5,1),(163,1),(643,1),(1949,1)] (.node 6021720869 2 [(2,2),(1217,1),(1237001,1)] (.node 5868788273 3 [(2,4),(366799267,1)] .leaf .leaf) .leaf) (.node 6880899401 3 [(2,3),(5,2),(19,1),(1019,1),(1777,1)] .leaf .leaf)) (.node 8403037759 3 [(2,1),(3,2),(67,1),(113,1),(197,1),(313,1)] (.node 8002893103 5 [(2,1),(3,1),(23,1),(31,1),(1870709,1)] .leaf .leaf) (.node 8638636949 2 [(2,2),(31,1),(269,1),(258983,1)] .leaf .leaf))))

private def tree290_326 : CertTree := .node 4814240383 3 [(2,1),(3,2),(7,1),(1823,1),(20959,1)] tree290_308 tree309_326

private def tree327_344 : CertTree := (.node 10425579337 7 [(2,3),(3,4),(3767,1),(4271,1)] (.node 10425579289 14 [(2,3),(3,1),(23,1),(1811,1),(10429,1)] (.node 10280697653 2 [(2,2),(2570174413,1)] (.node 9974828993 3 [(2,6),(41,1),(443,1),(8581,1)] (.node 9868336157 2 [(2,2),(7,1),(37,1),(149,1),(63929,1)] .leaf .leaf) .leaf) (.node 10425579271 3 [(2,1),(3,1),(5,1),(347519309,1)] .leaf .leaf)) (.node 10425579313 5 [(2,4),(3,1),(217199569,1)] (.node 10425579301 2 [(2,2),(3,2),(5,2),(19,1),(609683,1)] .leaf .leaf) (.node 10425579331 3 [(2,1),(3,1),(5,1),(4657,1),(74623,1)] .leaf .leaf))) (.node 10425579397 5 [(2,2),(3,1),(12413,1),(69991,1)] (.node 10425579383 5 [(2,1),(5212789691,1)] (.node 10425579379 2 [(2,1),(3,1),(193,1),(1123,1),(8017,1)] (.node 10425579377 3 [(2,4),(19,1),(34294669,1)] .leaf .leaf) .leaf) (.node 10425579391 3 [(2,1),(3,3),(5,1),(2557,1),(15101,1)] .leaf .leaf)) (.node 10425579413 2 [(2,2),(2606394853,1)] (.node 10425579401 6 [(2,3),(5,2),(97,1),(537401,1)] .leaf .leaf) (.node 10425579427 2 [(2,1),(3,2),(17,1),(23,1),(599,1),(2473,1)] .leaf .leaf))))

private def tree345_362 : CertTree := (.node 10425579673 7 [(2,3),(3,1),(434399153,1)] (.node 10425579551 7 [(2,1),(5,2),(2153,1),(96847,1)] (.node 10425579533 2 [(2,2),(2606394883,1)] (.node 10425579529 22 [(2,3),(3,1),(7,1),(13,1),(17,1),(19,1),(14779,1)] (.node 10425579473 3 [(2,4),(7,2),(11,1),(23,1),(52561,1)] .leaf .leaf) .leaf) (.node 10425579539 2 [(2,1),(11,1),(473889979,1)] .leaf .leaf)) (.node 10425579599 7 [(2,1),(7,1),(79,1),(9426383,1)] (.node 10425579559 6 [(2,1),(3,1),(31,2),(113,1),(16001,1)] .leaf .leaf) (.node 10425579611 2 [(2,1),(5,1),(23,2),(1970809,1)] .leaf .leaf))) (.node 10425579781 6 [(2,2),(3,1),(5,1),(7,1),(11,1),(2256619,1)] (.node 10425579727 3 [(2,1),(3,1),(1737596621,1)] (.node 10425579709 2 [(2,2),(3,1),(359,1),(2420051,1)] (.node 10425579683 2 [(2,1),(7,1),(31,1),(397,1),(60509,1)] .leaf .leaf) .leaf) (.node 10425579767 5 [(2,1),(7,2),(17,1),(149,1),(41999,1)] .leaf .leaf)) (.node 10425579803 2 [(2,1),(11,1),(7817,1),(60623,1)] (.node 10425579793 13 [(2,4),(3,1),(43,1),(71,1),(71143,1)] .leaf .leaf) (.node 10425579821 3 [(2,2),(5,1),(331,1),(947,1),(1663,1)] .leaf .leaf))))

private def tree327_362 : CertTree := .node 10425579457 5 [(2,6),(3,1),(131,1),(414503,1)] tree327_344 tree345_362

private def tree290_362 : CertTree := .node 9308124061 2 [(2,2),(3,1),(5,1),(155135401,1)] tree290_326 tree327_362

private def tree363_380 : CertTree := (.node 10425580031 11 [(2,1),(5,1),(2351,1),(443453,1)] (.node 10425579959 7 [(2,1),(41,1),(127141219,1)] (.node 10425579911 23 [(2,1),(5,1),(37,1),(521,1),(54083,1)] (.node 10425579887 5 [(2,1),(23,1),(226643041,1)] (.node 10425579869 2 [(2,2),(11,1),(17,1),(31,1),(83,1),(5417,1)] .leaf .leaf) .leaf) (.node 10425579937 5 [(2,5),(3,1),(17,1),(2381,1),(2683,1)] .leaf .leaf)) (.node 10425579977 3 [(2,3),(7,1),(151,1),(157,1),(7853,1)] (.node 10425579973 5 [(2,2),(3,1),(73,1),(89,1),(133723,1)] .leaf .leaf) (.node 10425579991 3 [(2,1),(3,1),(5,1),(7,1),(49645619,1)] .leaf .leaf))) (.node 10425580097 3 [(2,6),(107,1),(1522427,1)] (.node 10425580051 2 [(2,1),(3,1),(5,2),(43,1),(1087,1),(1487,1)] (.node 10425580043 2 [(2,1),(5212790021,1)] (.node 10425580037 2 [(2,2),(2606395009,1)] .leaf .leaf) .leaf) (.node 10425580057 5 [(2,3),(3,2),(179,1),(808937,1)] .leaf .leaf)) (.node 10425580177 5 [(2,4),(3,1),(11,1),(97,1),(251,1),(811,1)] (.node 10425580159 3 [(2,1),(3,1),(7,2),(67,1),(529271,1)] .leaf .leaf) (.node 10425580189 2 [(2,2),(3,1),(383,1),(2268403,1)] .leaf .leaf))))

private def tree381_398 : CertTree := (.node 10425580397 2 [(2,2),(7,1),(11,1),(641,1),(52807,1)] (.node 10425580367 5 [(2,1),(83,1),(353,1),(177917,1)] (.node 10425580313 5 [(2,3),(7,1),(186171077,1)] (.node 10425580303 3 [(2,1),(3,1),(31,1),(457,1),(122651,1)] (.node 10425580223 5 [(2,1),(43,1),(1823,1),(66499,1)] .leaf .leaf) .leaf) (.node 10425580357 5 [(2,2),(3,1),(1109,1),(783407,1)] .leaf .leaf)) (.node 10425580387 2 [(2,1),(3,1),(13,1),(133661287,1)] (.node 10425580379 2 [(2,1),(17,1),(306634717,1)] .leaf .leaf) (.node 10425580393 11 [(2,3),(3,1),(23,1),(53,1),(367,1),(971,1)] .leaf .leaf))) (.node 10425580513 5 [(2,5),(3,1),(379,1),(286543,1)] (.node 10425580441 7 [(2,3),(3,1),(5,1),(11,1),(19,1),(593,1),(701,1)] (.node 10425580439 7 [(2,1),(7,1),(13,1),(23,1),(2490583,1)] (.node 10425580411 3 [(2,1),(3,1),(5,1),(7,1),(73,1),(680077,1)] .leaf .leaf) .leaf) (.node 10425580489 23 [(2,3),(3,2),(31,1),(4670959,1)] .leaf .leaf)) (.node 10425580549 2 [(2,2),(3,1),(17,1),(199,1),(256813,1)] (.node 10425580547 2 [(2,1),(79,1),(4259,1),(15493,1)] .leaf .leaf) (.node 10425580597 2 [(2,2),(3,2),(6203,1),(46687,1)] .leaf .leaf))))

private def tree363_398 : CertTree := .node 10425580201 31 [(2,3),(3,3),(5,2),(7,1),(83,1),(3323,1)] tree363_380 tree381_398

private def tree399_416 : CertTree := (.node 10425580889 3 [(2,3),(17,1),(76658683,1)] (.node 10425580853 2 [(2,2),(23,1),(29,1),(277,1),(14107,1)] (.node 10425580811 2 [(2,1),(5,1),(137,1),(197,1),(38629,1)] (.node 10425580733 2 [(2,2),(7,1),(372342169,1)] (.node 10425580723 2 [(2,1),(3,2),(59,1),(647,1),(15173,1)] .leaf .leaf) .leaf) (.node 10425580817 5 [(2,4),(7,1),(53,1),(1756331,1)] .leaf .leaf)) (.node 10425580861 6 [(2,2),(3,1),(5,1),(31,1),(41,1),(136711,1)] (.node 10425580859 2 [(2,1),(7,1),(11,1),(19,1),(3563083,1)] .leaf .leaf) (.node 10425580883 2 [(2,1),(61,1),(151,1),(433,1),(1307,1)] .leaf .leaf))) (.node 10425580993 15 [(2,6),(3,2),(18099967,1)] (.node 10425580969 7 [(2,3),(3,1),(11,1),(29,2),(46957,1)] (.node 10425580933 2 [(2,2),(3,1),(13,2),(223,1),(23053,1)] (.node 10425580927 3 [(2,1),(3,1),(2063,1),(842267,1)] .leaf .leaf) .leaf) (.node 10425580981 6 [(2,2),(3,1),(5,1),(173759683,1)] .leaf .leaf)) (.node 10425581011 2 [(2,1),(3,3),(5,1),(13,1),(19,1),(156329,1)] (.node 10425581009 3 [(2,4),(6121,1),(106453,1)] .leaf .leaf) (.node 10425581051 6 [(2,1),(5,2),(208511621,1)] .leaf .leaf))))

private def tree417_434 : CertTree := (.node 10425581227 2 [(2,1),(3,3),(193066319,1)] (.node 10425581149 6 [(2,2),(3,1),(868798429,1)] (.node 10425581119 3 [(2,1),(3,5),(21451813,1)] (.node 10425581071 6 [(2,1),(3,1),(5,1),(71,1),(4894639,1)] (.node 10425581069 2 [(2,2),(7,1),(487,1),(764563,1)] .leaf .leaf) .leaf) (.node 10425581123 2 [(2,1),(11,1),(21563,1),(21977,1)] .leaf .leaf)) (.node 10425581203 5 [(2,1),(3,1),(463,1),(3752909,1)] (.node 10425581183 5 [(2,1),(34501,1),(151091,1)] .leaf .leaf) (.node 10425581207 5 [(2,1),(109,1),(47823767,1)] .leaf .leaf))) (.node 10425581303 5 [(2,1),(509,1),(10241239,1)] (.node 10425581267 2 [(2,1),(23,1),(47,1),(4822193,1)] (.node 10425581251 2 [(2,1),(3,1),(5,5),(7,1),(79433,1)] (.node 10425581237 2 [(2,2),(7,2),(307,1),(173263,1)] .leaf .leaf) .leaf) (.node 10425581269 6 [(2,2),(3,1),(868798439,1)] .leaf .leaf)) (.node 10425581417 3 [(2,3),(1303197677,1)] (.node 10425581321 3 [(2,3),(5,1),(7,1),(11,1),(3384929,1)] .leaf .leaf) (.node 10425581423 5 [(2,1),(263,1),(19820497,1)] .leaf .leaf))))

private def tree399_434 : CertTree := .node 10425581063 5 [(2,1),(13,1),(400983887,1)] tree399_416 tree417_434

private def tree363_434 : CertTree := .node 10425580703 5 [(2,1),(47,1),(73,1),(607,1),(2503,1)] tree363_398 tree399_434

private def tree290_434 : CertTree := .node 10425579859 2 [(2,1),(3,2),(579198881,1)] tree290_362 tree363_434

private def tree435_453 : CertTree := (.node 10425581753 3 [(2,3),(89,1),(2593,1),(5647,1)] (.node 10425581597 2 [(2,2),(2606395399,1)] (.node 10425581539 2 [(2,1),(3,1),(37,1),(181,1),(259459,1)] (.node 10425581513 3 [(2,3),(43,1),(2713,1),(11171,1)] (.node 10425581497 10 [(2,3),(3,3),(11,1),(23,1),(71,1),(2687,1)] .leaf .leaf) .leaf) (.node 10425581587 2 [(2,1),(3,2),(7,1),(5419,1),(15269,1)] .leaf .leaf)) (.node 10425581737 5 [(2,3),(3,1),(47,1),(61,1),(151517,1)] (.node 10425581729 3 [(2,5),(31,1),(97,1),(108347,1)] (.node 10425581671 3 [(2,1),(3,1),(5,1),(7,1),(17,1),(293,1),(9967,1)] .leaf .leaf) .leaf) (.node 10425581743 5 [(2,1),(3,1),(199,1),(8731643,1)] .leaf .leaf))) (.node 10425581849 3 [(2,3),(11,1),(118472521,1)] (.node 10425581807 5 [(2,1),(17,1),(331,1),(926389,1)] (.node 10425581801 6 [(2,3),(5,2),(839,1),(62131,1)] (.node 10425581791 6 [(2,1),(3,1),(5,1),(13,1),(31,1),(862331,1)] .leaf .leaf) .leaf) (.node 10425581819 2 [(2,1),(23,1),(113,1),(191,1),(10501,1)] .leaf .leaf)) (.node 10425581863 3 [(2,1),(3,1),(359,1),(4840103,1)] (.node 10425581861 3 [(2,2),(5,1),(83,1),(109,1),(157,1),(367,1)] .leaf .leaf) (.node 10425581879 11 [(2,1),(167,1),(31214317,1)] .leaf .leaf))))

private def tree454_471 : CertTree := (.node 10425582151 17 [(2,1),(3,1),(5,2),(19,1),(149,1),(24551,1)] (.node 10425581987 2 [(2,1),(5212790993,1)] (.node 10425581953 5 [(2,7),(3,1),(27149953,1)] (.node 10425581923 2 [(2,1),(3,1),(7,2),(19,1),(71,1),(97,1),(271,1)] (.node 10425581921 3 [(2,5),(5,1),(13,1),(5012299,1)] .leaf .leaf) .leaf) (.node 10425581977 11 [(2,3),(3,1),(17,1),(31,1),(824287,1)] .leaf .leaf)) (.node 10425582121 7 [(2,3),(3,1),(5,1),(86879851,1)] (.node 10425582107 2 [(2,1),(2383,1),(2187491,1)] .leaf .leaf) (.node 10425582127 3 [(2,1),(3,2),(79,1),(7331633,1)] .leaf .leaf))) (.node 10425582217 5 [(2,3),(3,2),(7,2),(2955097,1)] (.node 10425582199 6 [(2,1),(3,3),(1181,1),(163477,1)] (.node 10425582173 2 [(2,2),(41,2),(1550503,1)] (.node 10425582161 3 [(2,4),(5,1),(7,1),(569,1),(32719,1)] .leaf .leaf) .leaf) (.node 10425582203 2 [(2,1),(7,1),(744684443,1)] .leaf .leaf)) (.node 10425582239 7 [(2,1),(18979,1),(274661,1)] (.node 10425582229 6 [(2,2),(3,1),(4957,1),(175267,1)] .leaf .leaf) (.node 10425582259 2 [(2,1),(3,1),(7,1),(13,1),(19094473,1)] .leaf .leaf))))

private def tree435_471 : CertTree := .node 10425581917 6 [(2,2),(3,1),(241,1),(607,1),(5939,1)] tree435_453 tree454_471

private def tree472_489 : CertTree := (.node 10425582599 11 [(2,1),(409,1),(2339,1),(5449,1)] (.node 10425582487 3 [(2,1),(3,2),(11,1),(17,1),(383,1),(8087,1)] (.node 10425582467 2 [(2,1),(13,1),(193,1),(2077637,1)] (.node 10425582413 2 [(2,2),(7,3),(503,1),(15107,1)] (.node 10425582361 7 [(2,3),(3,3),(5,1),(29,1),(332873,1)] .leaf .leaf) .leaf) (.node 10425582481 7 [(2,4),(3,1),(5,1),(43439927,1)] .leaf .leaf)) (.node 10425582509 2 [(2,2),(11,1),(23,1),(10301959,1)] (.node 10425582499 3 [(2,1),(3,1),(1737597083,1)] .leaf .leaf) (.node 10425582539 2 [(2,1),(7,1),(199,1),(3742133,1)] .leaf .leaf))) (.node 10425582649 17 [(2,3),(3,2),(13,1),(37,1),(301039,1)] (.node 10425582631 3 [(2,1),(3,3),(5,1),(43,1),(897983,1)] (.node 10425582617 3 [(2,3),(1303197827,1)] (.node 10425582613 6 [(2,2),(3,2),(2027,1),(142871,1)] .leaf .leaf) .leaf) (.node 10425582641 6 [(2,4),(5,1),(11,2),(1077023,1)] .leaf .leaf)) (.node 10425582677 2 [(2,2),(47,1),(55455227,1)] (.node 10425582653 2 [(2,2),(757,1),(3443059,1)] .leaf .leaf) (.node 10425582709 6 [(2,2),(3,1),(29,1),(29958571,1)] .leaf .leaf))))

private def tree490_507 : CertTree := (.node 10425582917 2 [(2,2),(7,1),(71,1),(79,1),(66383,1)] (.node 10425582857 3 [(2,3),(13,1),(83,1),(967,1),(1249,1)] (.node 10425582763 12 [(2,1),(3,1),(7,1),(248228161,1)] (.node 10425582757 2 [(2,2),(3,2),(289599521,1)] (.node 10425582749 2 [(2,2),(7,1),(5407,1),(68863,1)] .leaf .leaf) .leaf) (.node 10425582847 3 [(2,1),(3,3),(7,1),(59,1),(467473,1)] .leaf .leaf)) (.node 10425582887 5 [(2,1),(15649,1),(333107,1)] (.node 10425582863 5 [(2,1),(131,1),(39792301,1)] .leaf .leaf) (.node 10425582901 2 [(2,2),(3,4),(5,2),(1287109,1)] .leaf .leaf))) (.node 10425582971 10 [(2,1),(5,1),(11,1),(94778027,1)] (.node 10425582949 6 [(2,2),(3,1),(11,1),(19,1),(113,1),(36787,1)] (.node 10425582941 2 [(2,2),(5,1),(29,1),(823,1),(21841,1)] (.node 10425582919 6 [(2,1),(3,2),(19801,1),(29251,1)] .leaf .leaf) .leaf) (.node 10425582953 3 [(2,3),(2003,1),(650623,1)] .leaf .leaf)) (.node 10425583079 7 [(2,1),(61,1),(173,1),(307,1),(1609,1)] (.node 10425582983 5 [(2,1),(5212791491,1)] .leaf .leaf) (.node 10425583127 5 [(2,1),(7,1),(4409,1),(168901,1)] .leaf .leaf))))

private def tree472_507 : CertTree := .node 10425582743 5 [(2,1),(5212791371,1)] tree472_489 tree490_507

private def tree435_507 : CertTree := .node 10425582337 5 [(2,8),(3,1),(13,1),(41,1),(25469,1)] tree435_471 tree472_507

private def tree508_525 : CertTree := (.node 12082799387 2 [(2,1),(7,1),(47,1),(18362917,1)] (.node 10874519449 7 [(2,3),(3,1),(13,1),(149,1),(233921,1)] (.node 10425583213 2 [(2,2),(3,1),(11,1),(2789,1),(28319,1)] (.node 10425583211 2 [(2,1),(5,1),(7,1),(148936903,1)] (.node 10425583187 2 [(2,1),(55631,1),(93703,1)] .leaf .leaf) .leaf) (.node 10784432107 5 [(2,1),(3,2),(7,1),(37,1),(547,1),(4229,1)] .leaf .leaf)) (.node 11272367723 2 [(2,1),(7,1),(11,1),(73197193,1)] (.node 11045537213 2 [(2,2),(31,1),(89076913,1)] .leaf .leaf) (.node 11725168963 5 [(2,1),(3,1),(13,2),(11563283,1)] .leaf .leaf))) (.node 12769353029 2 [(2,2),(19,1),(1217,1),(138059,1)] (.node 12297128429 2 [(2,2),(13,1),(109,1),(2169571,1)] (.node 12189021799 6 [(2,1),(3,1),(2031503633,1)] (.node 12121632223 3 [(2,1),(3,1),(7,1),(29,1),(491,1),(20269,1)] .leaf .leaf) .leaf) (.node 12749436599 7 [(2,1),(2887,1),(2208077,1)] .leaf .leaf)) (.node 13396147151 7 [(2,1),(5,2),(167,1),(1604329,1)] (.node 12798670567 3 [(2,1),(3,1),(11,1),(11083,1),(17497,1)] .leaf .leaf) (.node 13626547717 6 [(2,2),(3,1),(239,1),(4751237,1)] .leaf .leaf))))

private def tree526_543 : CertTree := (.node 17064893959 3 [(2,1),(3,1),(7,2),(389,1),(149213,1)] (.node 14627052053 2 [(2,2),(3656763013,1)] (.node 14627051969 3 [(2,6),(283,1),(443,1),(1823,1)] (.node 14220525439 3 [(2,1),(3,2),(7,1),(3011,1),(37483,1)] (.node 13969785689 3 [(2,3),(31,1),(67,1),(840743,1)] .leaf .leaf) .leaf) (.node 14627051993 3 [(2,3),(7,1),(673,1),(388109,1)] .leaf .leaf)) (.node 16311779179 2 [(2,1),(3,1),(11161,1),(243583,1)] (.node 15535027789 6 [(2,2),(3,1),(7,1),(17,1),(43,1),(431,1),(587,1)] .leaf .leaf) (.node 16328166853 5 [(2,2),(3,1),(41,1),(33187331,1)] .leaf .leaf))) (.node 19666684117 2 [(2,2),(3,3),(182098927,1)] (.node 17385595361 3 [(2,5),(5,1),(7,1),(17,1),(61,1),(14969,1)] (.node 17348677267 2 [(2,1),(3,1),(127,1),(22767293,1)] (.node 17064894059 2 [(2,1),(139,1),(709,1),(86579,1)] .leaf .leaf) .leaf) (.node 18863962321 19 [(2,4),(3,1),(5,1),(7,1),(1489,1),(7541,1)] .leaf .leaf)) (.node 20771554003 2 [(2,1),(3,1),(2287,1),(1513741,1)] (.node 20477872783 5 [(2,1),(3,2),(19,1),(59876821,1)] .leaf .leaf) (.node 21167957719 6 [(2,1),(3,3),(4261,1),(91997,1)] .leaf .leaf))))

private def tree508_543 : CertTree := .node 13761798803 2 [(2,1),(6880899401,1)] tree508_525 tree526_543

private def tree544_561 : CertTree := (.node 32623558339 3 [(2,1),(3,1),(7,1),(15173,1),(51193,1)] (.node 27186298627 2 [(2,1),(3,1),(57947,1),(78193,1)] (.node 24648910757 2 [(2,2),(23,1),(167,1),(1604329,1)] (.node 24204288137 3 [(2,3),(7,2),(61745633,1)] (.node 21920968061 2 [(2,2),(5,1),(599,1),(1829797,1)] .leaf .leaf) .leaf) (.node 25915910837 2 [(2,2),(23,1),(281694683,1)] .leaf .leaf)) (.node 29812014299 2 [(2,1),(11,1),(907,1),(1494037,1)] (.node 27757883623 5 [(2,1),(3,1),(7,1),(660901991,1)] .leaf .leaf) (.node 30842092927 3 [(2,1),(3,3),(23,1),(24832603,1)] .leaf .leaf))) (.node 36728509421 2 [(2,2),(5,1),(11159,1),(164569,1)] (.node 35551313591 17 [(2,1),(5,1),(13,1),(5683,1),(48121,1)] (.node 34129788167 5 [(2,1),(17,1),(367,1),(2735197,1)] (.node 34129788037 2 [(2,2),(3,1),(307,1),(9264329,1)] .leaf .leaf) .leaf) (.node 35780676901 2 [(2,2),(3,1),(5,2),(17,1),(7015819,1)] .leaf .leaf)) (.node 38513923061 2 [(2,2),(5,1),(1925696153,1)] (.node 36973366139 2 [(2,1),(41,1),(373,1),(1208833,1)] .leaf .leaf) (.node 42992286199 3 [(2,1),(3,1),(367,1),(19524199,1)] .leaf .leaf))))

private def tree562_579 : CertTree := (.node 81558895867 2 [(2,1),(3,1),(7,1),(191,1),(1237,1),(8219,1)] (.node 66023868101 2 [(2,2),(5,2),(660238681,1)] (.node 55460049179 2 [(2,1),(17,1),(23,1),(70920779,1)] (.node 53326970371 2 [(2,1),(3,2),(5,1),(17,1),(149,1),(233921,1)] (.node 50880779069 2 [(2,2),(7,1),(17,1),(1171,1),(91283,1)] .leaf .leaf) .leaf) (.node 60282662179 3 [(2,1),(3,1),(26141,1),(384343,1)] .leaf .leaf)) (.node 71102627173 6 [(2,2),(3,6),(24383617,1)] (.node 69325061479 6 [(2,1),(3,1),(41,1),(59,1),(839,1),(5693,1)] .leaf .leaf) (.node 80376882907 3 [(2,1),(3,1),(13396147151,1)] .leaf .leaf))) (.node 100836453101 2 [(2,2),(5,2),(22349,1),(45119,1)] (.node 95620774519 3 [(2,1),(3,2),(4219,1),(1259129,1)] (.node 95620774481 6 [(2,4),(5,1),(7,1),(11,1),(17,1),(61,1),(14969,1)] (.node 92526278807 5 [(2,1),(13,2),(37,1),(797,1),(9283,1)] .leaf .leaf) .leaf) (.node 100836453077 2 [(2,2),(23,1),(599,1),(1829797,1)] .leaf .leaf)) (.node 102389364221 2 [(2,2),(5,1),(11,1),(13,1),(35800477,1)] (.node 102389364089 3 [(2,3),(11,1),(67,1),(103,1),(168601,1)] .leaf .leaf) (.node 110920098427 3 [(2,1),(3,1),(37,1),(353,1),(1415411,1)] .leaf .leaf))))

private def tree544_579 : CertTree := .node 44541618997 11 [(2,2),(3,1),(7,1),(83,1),(313,1),(20411,1)] tree544_561 tree562_579

private def tree508_579 : CertTree := .node 21664081721 6 [(2,3),(5,1),(541602043,1)] tree508_543 tree544_579

private def tree435_579 : CertTree := .node 10425583177 10 [(2,3),(3,1),(19,1),(89,1),(256889,1)] tree435_507 tree508_579

private def tree290_579 : CertTree := .node 10425581429 2 [(2,2),(19,1),(137178703,1)] tree290_434 tree435_579

private def tree0_579 : CertTree := .node 2906711173 6 [(2,2),(3,2),(80741977,1)] tree0_289 tree290_579

private def tree580_598 : CertTree := (.node 178903384601 6 [(2,3),(5,2),(894516923,1)] (.node 145947497953 7 [(2,5),(3,1),(41,1),(2753,1),(13469,1)] (.node 138789418249 17 [(2,3),(3,4),(13,1),(31,1),(131,1),(4057,1)] (.node 132047736253 2 [(2,2),(3,1),(23,1),(787,1),(607921,1)] (.node 132047736239 11 [(2,1),(11,1),(241,1),(24905269,1)] .leaf .leaf) .leaf) (.node 138789418267 3 [(2,1),(3,2),(5279,1),(1460603,1)] .leaf .leaf)) (.node 168060755131 3 [(2,1),(3,1),(5,1),(751,1),(7459421,1)] (.node 168060755101 6 [(2,2),(3,1),(5,2),(7,1),(19,1),(179,1),(23531,1)] (.node 163117791761 3 [(2,4),(5,1),(7,1),(11,1),(29,1),(61,1),(14969,1)] .leaf .leaf) .leaf) (.node 178903384511 11 [(2,1),(5,1),(809,1),(22114139,1)] .leaf .leaf))) (.node 204778727443 2 [(2,1),(3,2),(89,1),(127826921,1)] (.node 204778727341 2 [(2,2),(3,1),(5,1),(11,1),(310270799,1)] (.node 198071604281 3 [(2,3),(5,1),(11,1),(17,1),(29,1),(61,1),(14969,1)] (.node 179226990727 3 [(2,1),(3,1),(7,1),(4267309303,1)] .leaf .leaf) .leaf) (.node 204778727407 5 [(2,1),(3,2),(11,1),(7673,1),(134789,1)] .leaf .leaf)) (.node 204778727473 5 [(2,4),(3,1),(11,1),(83,1),(1091,1),(4283,1)] (.node 204778727467 2 [(2,1),(3,1),(17,1),(2007634583,1)] .leaf .leaf) (.node 204778727509 2 [(2,2),(3,1),(17064893959,1)] .leaf .leaf))))

private def tree599_616 : CertTree := (.node 204778727701 6 [(2,2),(3,1),(5,2),(682595759,1)] (.node 204778727627 2 [(2,1),(11,1),(619,1),(15037357,1)] (.node 204778727579 2 [(2,1),(42473,1),(2410693,1)] (.node 204778727567 5 [(2,1),(7,1),(14627051969,1)] (.node 204778727561 6 [(2,3),(5,1),(11,1),(1361,1),(341959,1)] .leaf .leaf) .leaf) (.node 204778727623 5 [(2,1),(3,2),(7,1),(37,1),(43925081,1)] .leaf .leaf)) (.node 204778727651 2 [(2,1),(5,2),(7,1),(73,1),(439,1),(18257,1)] (.node 204778727639 13 [(2,1),(83,1),(31567,1),(39079,1)] .leaf .leaf) (.node 204778727677 2 [(2,2),(3,2),(15269,1),(372539,1)] .leaf .leaf))) (.node 204778727831 19 [(2,1),(5,1),(20477872783,1)] (.node 204778727819 2 [(2,1),(7,1),(29,1),(504381103,1)] (.node 204778727749 2 [(2,2),(3,3),(7,1),(270871333,1)] (.node 204778727737 7 [(2,3),(3,1),(11,1),(373,1),(2079563,1)] .leaf .leaf) .leaf) (.node 204778727821 2 [(2,2),(3,2),(5,1),(19,1),(59876821,1)] .leaf .leaf)) (.node 204778727893 2 [(2,2),(3,2),(11887,1),(478531,1)] (.node 204778727863 3 [(2,1),(3,1),(139,1),(2467,1),(99529,1)] .leaf .leaf) (.node 204778727903 7 [(2,1),(7,1),(14627051993,1)] .leaf .leaf))))

private def tree580_616 : CertTree := .node 204778727513 3 [(2,3),(1423,1),(2549,1),(7057,1)] tree580_598 tree599_616

private def tree617_634 : CertTree := (.node 204778728127 7 [(2,1),(3,4),(7,1),(23,1),(7851343,1)] (.node 204778728023 5 [(2,1),(11,2),(521,1),(1624171,1)] (.node 204778727977 5 [(2,3),(3,1),(17,1),(89,1),(167,1),(33769,1)] (.node 204778727941 2 [(2,2),(3,1),(5,1),(3412978799,1)] (.node 204778727939 2 [(2,1),(821,1),(124712989,1)] .leaf .leaf) .leaf) (.node 204778728019 2 [(2,1),(3,3),(227,1),(16705721,1)] .leaf .leaf)) (.node 204778728097 5 [(2,5),(3,1),(2133111751,1)] (.node 204778728083 2 [(2,1),(31,1),(281,1),(941,1),(12491,1)] .leaf .leaf) (.node 204778728107 2 [(2,1),(241,1),(10531,1),(40343,1)] .leaf .leaf))) (.node 204778728233 3 [(2,3),(13,1),(33409,1),(58937,1)] (.node 204778728221 2 [(2,2),(5,1),(11,1),(930812401,1)] (.node 204778728211 3 [(2,1),(3,1),(5,1),(7,1),(197,1),(463,1),(10691,1)] (.node 204778728179 2 [(2,1),(102389364089,1)] .leaf .leaf) .leaf) (.node 204778728223 3 [(2,1),(3,1),(34129788037,1)] .leaf .leaf)) (.node 204778728359 7 [(2,1),(79,1),(1296067901,1)] (.node 204778728263 5 [(2,1),(367,1),(278990093,1)] .leaf .leaf) (.node 204778728389 2 [(2,2),(13,2),(302927113,1)] .leaf .leaf))))

private def tree635_652 : CertTree := (.node 204778728587 2 [(2,1),(23,1),(457,1),(9741163,1)] (.node 204778728509 2 [(2,2),(251,1),(613,1),(332729,1)] (.node 204778728467 5 [(2,1),(13,1),(19,1),(677,1),(612307,1)] (.node 204778728443 2 [(2,1),(102389364221,1)] (.node 204778728439 3 [(2,1),(3,1),(443,1),(77042411,1)] .leaf .leaf) .leaf) (.node 204778728493 2 [(2,2),(3,1),(13,1),(7129,1),(184133,1)] .leaf .leaf)) (.node 204778728529 13 [(2,4),(3,1),(11,1),(47,1),(439,1),(18797,1)] (.node 204778728521 7 [(2,3),(5,1),(17,1),(151,1),(1994339,1)] .leaf .leaf) (.node 204778728577 5 [(2,7),(3,2),(41,1),(4335593,1)] .leaf .leaf))) (.node 204778728703 6 [(2,1),(3,2),(31,1),(137,1),(2678737,1)] (.node 204778728653 2 [(2,2),(577,1),(88725619,1)] (.node 204778728611 7 [(2,1),(5,1),(10903,1),(1878187,1)] (.node 204778728589 2 [(2,2),(3,1),(7,1),(17,1),(53,1),(103,1),(109,1),(241,1)] .leaf .leaf) .leaf) (.node 204778728677 2 [(2,2),(179,1),(286003811,1)] .leaf .leaf)) (.node 204778728719 11 [(2,1),(337,1),(7717,1),(39371,1)] (.node 204778728709 2 [(2,2),(3,1),(17064894059,1)] .leaf .leaf) (.node 204778728743 5 [(2,1),(7,1),(14627052053,1)] .leaf .leaf))))

private def tree617_652 : CertTree := .node 204778728403 2 [(2,1),(3,1),(23,1),(22447,1),(66107,1)] tree617_634 tree635_652

private def tree580_652 : CertTree := .node 204778727911 3 [(2,1),(3,3),(5,1),(758439733,1)] tree580_616 tree617_652

private def tree653_670 : CertTree := (.node 204778729003 2 [(2,1),(3,1),(34129788167,1)] (.node 204778728887 5 [(2,1),(271,1),(397,1),(951689,1)] (.node 204778728851 2 [(2,1),(5,2),(4095574577,1)] (.node 204778728823 3 [(2,1),(3,1),(41,1),(151,1),(1123,1),(4909,1)] (.node 204778728773 2 [(2,2),(137483,1),(372371,1)] .leaf .leaf) .leaf) (.node 204778728871 3 [(2,1),(3,1),(5,1),(11059,1),(617231,1)] .leaf .leaf)) (.node 204778728953 3 [(2,3),(7,1),(691,1),(5291987,1)] (.node 204778728907 7 [(2,1),(3,1),(53,1),(643958267,1)] .leaf .leaf) (.node 204778728971 2 [(2,1),(5,1),(433,1),(4561,1),(10369,1)] .leaf .leaf))) (.node 204778729189 2 [(2,2),(3,2),(11,1),(19,1),(3373,1),(8069,1)] (.node 204778729073 3 [(2,4),(12798670567,1)] (.node 204778729031 7 [(2,1),(5,1),(17,1),(277,1),(4348667,1)] (.node 204778729019 2 [(2,1),(36451,1),(2808959,1)] .leaf .leaf) .leaf) (.node 204778729079 7 [(2,1),(7,1),(11,1),(15607,1),(85201,1)] .leaf .leaf)) (.node 204778729249 7 [(2,5),(3,1),(67,1),(31837489,1)] (.node 204778729237 2 [(2,2),(3,1),(10133,1),(1684091,1)] .leaf .leaf) (.node 204778729301 2 [(2,2),(5,2),(107,1),(1619,1),(11821,1)] .leaf .leaf))))

private def tree671_688 : CertTree := (.node 277578836231 7 [(2,1),(5,1),(27757883623,1)] (.node 213307881529 11 [(2,3),(3,1),(7,2),(181384253,1)] (.node 204778729367 5 [(2,1),(311,1),(661,1),(498073,1)] (.node 204778729357 5 [(2,2),(3,1),(92399,1),(184687,1)] (.node 204778729343 10 [(2,1),(11,1),(9308124061,1)] .leaf .leaf) .leaf) (.node 204778729427 2 [(2,1),(151,1),(23063,1),(29401,1)] .leaf .leaf)) (.node 231083538401 3 [(2,5),(5,2),(11,1),(13,1),(601,1),(3361,1)] (.node 224702495837 2 [(2,2),(7,1),(13,1),(23,1),(37,1),(725399,1)] .leaf .leaf) (.node 264095472469 2 [(2,2),(3,1),(1453,1),(15146563,1)] .leaf .leaf))) (.node 462167076499 2 [(2,1),(3,1),(109,1),(706677487,1)] (.node 277578836471 19 [(2,1),(5,1),(13,1),(109,1),(347,1),(56453,1)] (.node 277578836351 11 [(2,1),(5,2),(929,1),(5975863,1)] (.node 277578836273 3 [(2,4),(17348677267,1)] .leaf .leaf) .leaf) (.node 369733661431 3 [(2,1),(3,1),(5,1),(7,1),(2293,1),(767831,1)] .leaf .leaf)) (.node 462167076797 2 [(2,2),(991,1),(116591089,1)] (.node 462167076517 2 [(2,2),(3,1),(37,1),(151,1),(809,1),(8521,1)] .leaf .leaf) (.node 462167076817 7 [(2,4),(3,2),(61,1),(52614649,1)] .leaf .leaf))))

private def tree653_688 : CertTree := .node 204778729303 6 [(2,1),(3,1),(7,1),(17,2),(19,1),(887941,1)] tree653_670 tree671_688

private def tree689_706 : CertTree := (.node 555157672439 13 [(2,1),(23,1),(19681,1),(613213,1)] (.node 555157672357 6 [(2,2),(3,1),(7,1),(17,2),(22868581,1)] (.node 555157672309 2 [(2,2),(3,2),(78283,1),(196991,1)] (.node 554600492183 5 [(2,1),(11,2),(101,1),(22690471,1)] (.node 554600491877 2 [(2,2),(73,1),(1899316753,1)] .leaf .leaf) .leaf) (.node 555157672331 2 [(2,1),(5,1),(2143,1),(3557,1),(7283,1)] .leaf .leaf)) (.node 555157672417 7 [(2,5),(3,2),(19,1),(101454253,1)] (.node 555157672367 5 [(2,1),(11,1),(59,1),(71,1),(1787,1),(3371,1)] .leaf .leaf) (.node 555157672423 6 [(2,1),(3,1),(13469,1),(6869573,1)] .leaf .leaf))) (.node 555157672627 2 [(2,1),(3,1),(431,1),(2797,1),(76753,1)] (.node 555157672477 2 [(2,2),(3,1),(11,1),(41,1),(102579023,1)] (.node 555157672463 5 [(2,1),(277578836231,1)] (.node 555157672453 5 [(2,2),(3,3),(5140348819,1)] .leaf .leaf) .leaf) (.node 555157672547 2 [(2,1),(277578836273,1)] .leaf .leaf)) (.node 555157672669 6 [(2,2),(3,5),(23,1),(24832603,1)] (.node 555157672637 2 [(2,2),(7,1),(8423,1),(2353919,1)] .leaf .leaf) (.node 555157672673 5 [(2,5),(47,1),(97,1),(3805369,1)] .leaf .leaf))))

private def tree707_724 : CertTree := (.node 555157672997 2 [(2,2),(138789418249,1)] (.node 555157672793 3 [(2,3),(71,1),(521,1),(1875989,1)] (.node 555157672723 3 [(2,1),(3,3),(41,1),(109,1),(2300447,1)] (.node 555157672717 2 [(2,2),(3,1),(1181,1),(39172853,1)] (.node 555157672703 5 [(2,1),(277578836351,1)] .leaf .leaf) .leaf) (.node 555157672757 2 [(2,2),(373,1),(372089593,1)] .leaf .leaf)) (.node 555157672903 3 [(2,1),(3,2),(7,1),(757,1),(5820361,1)] (.node 555157672843 2 [(2,1),(3,1),(92526278807,1)] .leaf .leaf) (.node 555157672943 5 [(2,1),(277578836471,1)] .leaf .leaf))) (.node 555157673099 2 [(2,1),(7,1),(751,1),(2113,1),(24989,1)] (.node 555157673041 7 [(2,4),(3,1),(5,1),(2313156971,1)] (.node 555157673033 3 [(2,3),(220889,1),(314161,1)] (.node 555157673003 5 [(2,1),(17,1),(16328166853,1)] .leaf .leaf) .leaf) (.node 555157673069 2 [(2,2),(138789418267,1)] .leaf .leaf)) (.node 555157673137 5 [(2,4),(3,2),(11,1),(73,1),(587,1),(8179,1)] (.node 555157673113 10 [(2,3),(3,1),(7,1),(83,1),(39813373,1)] .leaf .leaf) (.node 555157673141 10 [(2,2),(5,1),(7,1),(67,1),(761,1),(77773,1)] .leaf .leaf))))

private def tree689_724 : CertTree := .node 555157672687 5 [(2,1),(3,2),(30842092927,1)] tree689_706 tree707_724

private def tree653_724 : CertTree := .node 504182265451 7 [(2,1),(3,1),(5,2),(3361215103,1)] tree653_688 tree689_724

private def tree580_724 : CertTree := .node 204778728767 5 [(2,1),(101,1),(1013756083,1)] tree580_652 tree653_724

private def tree725_743 : CertTree := (.node 792286417367 5 [(2,1),(191,1),(2074048213,1)] (.node 693250615051 2 [(2,1),(3,1),(5,2),(7,1),(660238681,1)] (.node 555157673263 3 [(2,1),(3,3),(10280697653,1)] (.node 555157673237 2 [(2,2),(47,1),(359,1),(8225533,1)] (.node 555157673227 14 [(2,1),(3,2),(13,1),(101,1),(23489789,1)] .leaf .leaf) .leaf) (.node 616222768919 7 [(2,1),(7211,1),(42727969,1)] .leaf .leaf)) (.node 792286416953 3 [(2,3),(2351,1),(42124969,1)] (.node 693250615273 7 [(2,3),(3,1),(19,1),(41,1),(2753,1),(13469,1)] (.node 693250615153 11 [(2,4),(3,2),(4814240383,1)] .leaf .leaf) .leaf) (.node 792286416989 2 [(2,2),(11,2),(1733,1),(944579,1)] .leaf .leaf))) (.node 1386501229439 7 [(2,1),(13,1),(29,1),(3049,1),(603103,1)] (.node 1109200983799 21 [(2,1),(3,1),(17,1),(10874519449,1)] (.node 924334153091 13 [(2,1),(5,1),(193,1),(478929613,1)] (.node 792286417529 3 [(2,3),(17,1),(42499,1),(137077,1)] .leaf .leaf) .leaf) (.node 1109200984501 6 [(2,2),(3,1),(5,3),(7,1),(727,1),(145307,1)] .leaf .leaf)) (.node 1848668306113 5 [(2,6),(3,2),(3209493587,1)] (.node 1848668305997 2 [(2,2),(462167076499,1)] .leaf .leaf) (.node 1848668306887 3 [(2,1),(3,2),(73,1),(233,1),(6038203,1)] .leaf .leaf))))

private def tree744_761 : CertTree := (.node 5546004917573 2 [(2,2),(7,2),(9239,1),(3062663,1)] (.node 2773002460369 13 [(2,4),(3,1),(7,1),(9203,1),(896771,1)] (.node 2773002459187 2 [(2,1),(3,2),(419,1),(367674683,1)] (.node 2773002458939 2 [(2,1),(421,1),(3293352089,1)] (.node 1848668307491 2 [(2,1),(5,1),(1597,1),(115758817,1)] .leaf .leaf) .leaf) (.node 2773002459847 3 [(2,1),(3,1),(16369,1),(28234289,1)] .leaf .leaf)) (.node 2773002460783 3 [(2,1),(3,1),(462167076797,1)] (.node 2773002460693 2 [(2,2),(3,1),(2237,1),(103300643,1)] .leaf .leaf) (.node 5018355740323 17 [(2,1),(3,2),(23,1),(12121632223,1)] .leaf .leaf))) (.node 5546004918563 2 [(2,1),(37,1),(38183,1),(1962811,1)] (.node 5546004918413 2 [(2,2),(7,1),(17,1),(109,1),(1171,1),(91283,1)] (.node 5546004917879 17 [(2,1),(2773002458939,1)] (.node 5546004917861 3 [(2,2),(5,1),(11,1),(1297,1),(19436479,1)] .leaf .leaf) .leaf) (.node 5546004918449 3 [(2,4),(29,1),(131,1),(91241197,1)] .leaf .leaf)) (.node 5546004920861 2 [(2,2),(5,1),(17,1),(16311779179,1)] (.node 5546004920201 3 [(2,3),(5,2),(19,1),(2017,1),(723587,1)] .leaf .leaf) (.node 5546004921053 2 [(2,2),(53,1),(2633,1),(9935587,1)] .leaf .leaf))))

private def tree725_761 : CertTree := .node 1848668307301 2 [(2,2),(3,2),(5,2),(53,1),(107,1),(109,1),(3323,1)] tree725_743 tree744_761

private def tree762_779 : CertTree := (.node 11092009835233 5 [(2,5),(3,2),(19,1),(23,1),(409,1),(215483,1)] (.node 11092009835147 2 [(2,1),(5546004917573,1)] (.node 11092009835119 3 [(2,1),(3,1),(19,1),(2609,1),(5189,1),(7187,1)] (.node 7527533610673 5 [(2,4),(3,4),(42443,1),(136849,1)] (.node 5546004922379 2 [(2,1),(131,1),(21167957719,1)] .leaf .leaf) .leaf) (.node 11092009835131 3 [(2,1),(3,1),(5,1),(7,1),(4027,1),(13116239,1)] .leaf .leaf)) (.node 11092009835191 3 [(2,1),(3,1),(5,1),(167,1),(439,1),(1723,1),(2927,1)] (.node 11092009835177 3 [(2,3),(151,1),(991,1),(9265517,1)] .leaf .leaf) (.node 11092009835219 6 [(2,1),(13,1),(31,1),(13761798803,1)] .leaf .leaf))) (.node 11092009835363 2 [(2,1),(17,1),(113,1),(45403,1),(63587,1)] (.node 11092009835299 2 [(2,1),(3,1),(7,1),(71,1),(109,1),(1277,1),(26723,1)] (.node 11092009835281 13 [(2,4),(3,1),(5,1),(11,1),(31,1),(137,1),(311,1),(3181,1)] (.node 11092009835261 3 [(2,2),(5,1),(17,1),(32623558339,1)] .leaf .leaf) .leaf) (.node 11092009835317 2 [(2,2),(3,1),(241,1),(2797,1),(1371259,1)] .leaf .leaf)) (.node 11092009835411 2 [(2,1),(5,1),(7,1),(61,1),(79,1),(281,1),(117017,1)] (.node 11092009835383 5 [(2,1),(3,1),(7,1),(461,1),(572875211,1)] .leaf .leaf) (.node 11092009835443 3 [(2,1),(3,1),(36947,1),(50035681,1)] .leaf .leaf))))

private def tree780_797 : CertTree := (.node 11092009835689 7 [(2,3),(3,1),(19,1),(23197,1),(1048609,1)] (.node 11092009835579 2 [(2,1),(7,1),(41,1),(13757,1),(1404671,1)] (.node 11092009835527 3 [(2,1),(3,1),(179,1),(61613,1),(167623,1)] (.node 11092009835519 7 [(2,1),(550969,1),(10065911,1)] (.node 11092009835513 3 [(2,3),(1386501229439,1)] .leaf .leaf) .leaf) (.node 11092009835567 5 [(2,1),(11,1),(17,1),(239,1),(124091131,1)] .leaf .leaf)) (.node 11092009835611 2 [(2,1),(3,2),(5,1),(11,1),(26633,1),(420683,1)] (.node 11092009835603 2 [(2,1),(67,1),(10007,1),(8271829,1)] .leaf .leaf) (.node 11092009835671 3 [(2,1),(3,1),(5,1),(173,1),(2137188793,1)] .leaf .leaf))) (.node 11092009835779 2 [(2,1),(3,1),(1151,1),(1606141013,1)] (.node 11092009835759 13 [(2,1),(5546004917879,1)] (.node 11092009835723 2 [(2,1),(5546004917861,1)] (.node 11092009835693 2 [(2,2),(23,1),(15671,1),(7693531,1)] .leaf .leaf) .leaf) (.node 11092009835771 2 [(2,1),(5,1),(17,1),(383,1),(170358007,1)] .leaf .leaf)) (.node 11092009835827 2 [(2,1),(3,2),(1031,1),(597694247,1)] (.node 11092009835801 3 [(2,3),(5,2),(55460049179,1)] .leaf .leaf) (.node 11092009835839 3 [(2,1),(3,1),(17,1),(31,1),(337,1),(1049,1),(9923,1)] .leaf .leaf))))

private def tree762_797 : CertTree := .node 11092009835453 2 [(2,2),(7,1),(13,1),(283,1),(107676871,1)] tree762_779 tree780_797

private def tree725_797 : CertTree := .node 5546004922103 5 [(2,1),(29,1),(95620774519,1)] tree725_761 tree762_797

private def tree798_815 : CertTree := (.node 11092009836097 5 [(2,6),(3,2),(7,1),(107,1),(25710229,1)] (.node 11092009836041 3 [(2,3),(5,1),(7,1),(113,1),(350569211,1)] (.node 11092009835983 5 [(2,1),(3,1),(1848668305997,1)] (.node 11092009835981 2 [(2,2),(5,1),(293,1),(1892834443,1)] (.node 11092009835971 3 [(2,1),(3,3),(5,1),(7,1),(5868788273,1)] .leaf .leaf) .leaf) (.node 11092009836007 3 [(2,1),(3,2),(11,1),(1867,1),(30005491,1)] .leaf .leaf)) (.node 11092009836053 2 [(2,2),(103,1),(8419,1),(3197809,1)] (.node 11092009836043 2 [(2,1),(3,2),(17,1),(79,1),(458840483,1)] .leaf .leaf) (.node 11092009836091 2 [(2,1),(3,1),(5,1),(853,1),(433450951,1)] .leaf .leaf))) (.node 11092009836191 7 [(2,1),(5,1),(233,1),(887,1),(5366989,1)] (.node 11092009836157 2 [(2,2),(3,1),(211,1),(1321,1),(3316223,1)] (.node 11092009836151 6 [(2,1),(3,2),(5,2),(71,1),(563,1),(616639,1)] (.node 11092009836101 2 [(2,2),(5,2),(463,1),(659,1),(363533,1)] .leaf .leaf) .leaf) (.node 11092009836169 7 [(2,3),(3,2),(53,1),(2906711173,1)] .leaf .leaf)) (.node 11092009836227 2 [(2,1),(11,1),(197,1),(12799,1),(199961,1)] (.node 11092009836211 2 [(2,1),(3,1),(5,1),(31,1),(709,1),(16822133,1)] .leaf .leaf) (.node 11092009836247 6 [(2,1),(3,1),(17,1),(43,2),(353,1),(166609,1)] .leaf .leaf))))

private def tree816_833 : CertTree := (.node 11092009836641 3 [(2,5),(5,1),(69325061479,1)] (.node 11092009836409 13 [(2,3),(3,1),(462167076517,1)] (.node 11092009836377 5 [(2,3),(7,1),(137,1),(1445778133,1)] (.node 11092009836371 2 [(2,1),(5,1),(277,1),(6451,1),(620731,1)] (.node 11092009836343 3 [(2,1),(3,1),(697937,1),(2648761,1)] .leaf .leaf) .leaf) (.node 11092009836389 2 [(2,2),(13,1),(109,1),(7127,1),(274583,1)] .leaf .leaf)) (.node 11092009836527 5 [(2,1),(167,1),(5839,1),(5687551,1)] (.node 11092009836431 23 [(2,1),(5,1),(2731,1),(406151953,1)] .leaf .leaf) (.node 11092009836541 6 [(2,2),(3,1),(5,1),(67,1),(1187,1),(2324521,1)] .leaf .leaf))) (.node 11092009836749 2 [(2,2),(2773002459187,1)] (.node 11092009836689 3 [(2,4),(11,1),(17,1),(33107,1),(111977,1)] (.node 11092009836679 13 [(2,1),(3,1),(1848668306113,1)] (.node 11092009836667 2 [(2,1),(3,1),(11,1),(168060755101,1)] .leaf .leaf) .leaf) (.node 11092009836703 3 [(2,1),(3,1),(199,1),(2243,1),(4141681,1)] .leaf .leaf)) (.node 11092009836793 5 [(2,3),(3,1),(5647,1),(81842939,1)] (.node 11092009836769 37 [(2,5),(3,1),(7,1),(31,1),(593,1),(823,1),(1091,1)] .leaf .leaf) (.node 11092009836827 2 [(2,1),(5546004918413,1)] .leaf .leaf))))

private def tree798_833 : CertTree := .node 11092009836317 2 [(2,2),(29,1),(41,1),(12323,1),(189257,1)] tree798_815 tree816_833

private def tree834_851 : CertTree := (.node 11092009837091 7 [(2,1),(5,1),(7,1),(13,1),(12189021799,1)] (.node 11092009837031 7 [(2,1),(5,1),(116827,1),(9494389,1)] (.node 11092009836937 5 [(2,3),(3,1),(7,1),(73,1),(904436549,1)] (.node 11092009836917 2 [(2,2),(7307,1),(379499447,1)] (.node 11092009836899 2 [(2,1),(5546004918449,1)] .leaf .leaf) .leaf) (.node 11092009837021 2 [(2,2),(3,1),(5,1),(7,1),(43,1),(467,1),(1315151,1)] .leaf .leaf)) (.node 11092009837067 2 [(2,1),(397,1),(13969785689,1)] (.node 11092009837043 2 [(2,1),(109,1),(50880779069,1)] .leaf .leaf) (.node 11092009837081 14 [(2,3),(3,1),(5,1),(193,1),(478929613,1)] .leaf .leaf))) (.node 11092009837219 2 [(2,1),(3,1),(41,1),(3121,1),(14447123,1)] (.node 11092009837169 3 [(2,4),(13,1),(53326970371,1)] (.node 11092009837127 5 [(2,1),(5546004918563,1)] (.node 11092009837093 2 [(2,2),(3,1),(924334153091,1)] .leaf .leaf) .leaf) (.node 11092009837213 2 [(2,2),(3,4),(401,1),(85373063,1)] .leaf .leaf)) (.node 11092009837243 5 [(2,1),(3,1),(4871,1),(18671,1),(20327,1)] (.node 11092009837229 2 [(2,2),(53,1),(73,1),(716723303,1)] .leaf .leaf) (.node 11092009837267 3 [(2,1),(3,3),(17,1),(12082799387,1)] .leaf .leaf))))

private def tree852_869 : CertTree := (.node 11092009837561 17 [(2,3),(3,1),(5,1),(1093,1),(1249,1),(67709,1)] (.node 11092009837451 2 [(2,1),(5,2),(31,1),(43,1),(5501,1),(30253,1)] (.node 11092009837343 5 [(2,1),(7,1),(792286416953,1)] (.node 11092009837333 2 [(2,2),(3,1),(443,1),(2086533077,1)] (.node 11092009837327 3 [(2,1),(3,1),(11,1),(31,1),(457,1),(487,1),(24359,1)] .leaf .leaf) .leaf) (.node 11092009837409 3 [(2,5),(197,1),(1759519327,1)] .leaf .leaf)) (.node 11092009837529 3 [(2,3),(167,1),(42557,1),(195089,1)] (.node 11092009837459 2 [(2,1),(3,1),(11,1),(57203,1),(2937971,1)] .leaf .leaf) (.node 11092009837541 2 [(2,2),(5,1),(554600491877,1)] .leaf .leaf))) (.node 11092009837747 3 [(2,1),(3,1),(67,1),(137,1),(173,1),(1164173,1)] (.node 11092009837637 2 [(2,2),(7,1),(13,1),(31,1),(13451,1),(73079,1)] (.node 11092009837603 7 [(2,1),(3,1),(89,1),(20771554003,1)] (.node 11092009837577 3 [(2,3),(605609,1),(2289433,1)] .leaf .leaf) .leaf) (.node 11092009837703 5 [(2,1),(19,1),(10613,1),(27503533,1)] .leaf .leaf)) (.node 11092009837781 2 [(2,2),(5,1),(79,1),(89,1),(127,1),(621097,1)] (.node 11092009837763 2 [(2,1),(7,1),(23,1),(12049,1),(2858929,1)] .leaf .leaf) (.node 11092009837807 3 [(2,1),(3,3),(1699,1),(120899111,1)] .leaf .leaf))))

private def tree834_869 : CertTree := .node 11092009837291 2 [(2,1),(3,1),(5,1),(151,1),(2448567293,1)] tree834_851 tree852_869

private def tree798_869 : CertTree := .node 11092009836883 3 [(2,1),(3,1),(13,1),(367,1),(387480257,1)] tree798_833 tree834_869

private def tree725_869 : CertTree := .node 11092009835941 6 [(2,2),(3,1),(5,1),(11,1),(17,1),(37,1),(1481,1),(18041,1)] tree725_797 tree798_869

private def tree580_869 : CertTree := .node 555157673159 11 [(2,1),(11,1),(109,1),(231508621,1)] tree580_724 tree725_869

private def tree870_888 : CertTree := (.node 11092009838089 7 [(2,3),(3,1),(4597,1),(100536671,1)] (.node 11092009837973 2 [(2,2),(7,1),(61,1),(4637,1),(1400507,1)] (.node 11092009837927 3 [(2,1),(3,1),(967,1),(971,1),(1968853,1)] (.node 11092009837913 3 [(2,3),(17,1),(81558895867,1)] (.node 11092009837849 7 [(2,3),(3,1),(113,1),(3253,1),(1257293,1)] .leaf .leaf) .leaf) (.node 11092009837957 2 [(2,2),(3,1),(41,1),(239,1),(1229,1),(76753,1)] .leaf .leaf)) (.node 11092009838053 2 [(2,2),(3,1),(11,1),(13,2),(43,1),(11563283,1)] (.node 11092009838051 2 [(2,1),(5,2),(263,1),(843498847,1)] (.node 11092009837991 19 [(2,1),(5,1),(1109200983799,1)] .leaf .leaf) .leaf) (.node 11092009838083 5 [(2,1),(3,1),(17,1),(19,1),(5723431289,1)] .leaf .leaf))) (.node 11092009838237 2 [(2,2),(107,1),(25915910837,1)] (.node 11092009838183 7 [(2,1),(7,2),(13,1),(53,1),(164272531,1)] (.node 11092009838171 2 [(2,1),(5,1),(2111,1),(525438647,1)] (.node 11092009838111 11 [(2,1),(5,1),(181,1),(6128182231,1)] .leaf .leaf) .leaf) (.node 11092009838213 2 [(2,2),(569,1),(4457,1),(1093441,1)] .leaf .leaf)) (.node 11092009838279 13 [(2,1),(421,1),(12113,1),(1087543,1)] (.node 11092009838251 3 [(2,1),(3,1),(5,3),(11,1),(59,1),(73,1),(83,1),(3761,1)] .leaf .leaf) (.node 11092009838281 17 [(2,3),(3,1),(5,1),(7,2),(71,1),(4423,1),(6007,1)] .leaf .leaf))))

private def tree889_906 : CertTree := (.node 11092009838513 3 [(2,4),(3607,1),(10937,1),(17573,1)] (.node 11092009838423 5 [(2,1),(17,1),(71,1),(773,1),(983,1),(6047,1)] (.node 11092009838381 2 [(2,2),(5,1),(31,1),(12437,1),(1438477,1)] (.node 11092009838339 2 [(2,1),(11,1),(13,1),(61,1),(635791003,1)] (.node 11092009838321 3 [(2,4),(5,1),(17,2),(6379,1),(75209,1)] .leaf .leaf) .leaf) (.node 11092009838389 10 [(2,2),(3,1),(17,1),(101,1),(857,1),(628171,1)] .leaf .leaf)) (.node 11092009838479 3 [(2,1),(3,1),(701,1),(2593,1),(1017041,1)] (.node 11092009838471 7 [(2,1),(5,1),(11,1),(100836453077,1)] .leaf .leaf) (.node 11092009838509 6 [(2,2),(3,4),(13669,1),(2504543,1)] .leaf .leaf))) (.node 11092009838719 3 [(2,1),(3,1),(97,1),(3203,1),(5950183,1)] (.node 11092009838647 3 [(2,1),(3,1),(11,1),(168060755131,1)] (.node 11092009838603 2 [(2,1),(7,1),(11,1),(331,1),(12289,1),(17707,1)] (.node 11092009838579 2 [(2,1),(29,1),(3001,1),(63725941,1)] .leaf .leaf) .leaf) (.node 11092009838713 5 [(2,3),(3,1),(11,1),(53,1),(792739411,1)] .leaf .leaf)) (.node 11092009838801 3 [(2,4),(5,2),(11,2),(151,1),(1517707,1)] (.node 11092009838737 15 [(2,4),(3,1),(659,1),(1123,1),(312251,1)] .leaf .leaf) (.node 11092009838837 2 [(2,2),(240883,1),(11511823,1)] .leaf .leaf))))

private def tree870_906 : CertTree := .node 11092009838297 3 [(2,3),(3251,1),(15601,1),(27337,1)] tree870_888 tree889_906

private def tree907_924 : CertTree := (.node 11092009839137 3 [(2,5),(17,1),(53,1),(384711773,1)] (.node 11092009838989 10 [(2,2),(3,1),(13,1),(71102627173,1)] (.node 11092009838953 20 [(2,3),(3,1),(7,1),(67,1),(7459,1),(132113,1)] (.node 11092009838941 2 [(2,2),(3,3),(5,1),(41,1),(521,1),(961601,1)] (.node 11092009838879 7 [(2,1),(107,1),(463,1),(1549,1),(72271,1)] .leaf .leaf) .leaf) (.node 11092009838971 2 [(2,1),(3,1),(5,1),(613,1),(603154423,1)] .leaf .leaf)) (.node 11092009839047 5 [(2,1),(149,1),(661,1),(709,1),(79423,1)] (.node 11092009838999 11 [(2,1),(11,1),(43,1),(11725168963,1)] .leaf .leaf) (.node 11092009839109 6 [(2,2),(3,1),(11,1),(19,2),(232771129,1)] .leaf .leaf))) (.node 11092009839343 3 [(2,1),(3,1),(43,1),(42992286199,1)] (.node 11092009839271 3 [(2,1),(3,1),(5,1),(37,1),(17209,1),(580673,1)] (.node 11092009839269 2 [(2,2),(41,1),(1153,1),(58659329,1)] (.node 11092009839259 3 [(2,1),(3,1),(419,1),(4412096197,1)] .leaf .leaf) .leaf) (.node 11092009839311 7 [(2,1),(5,1),(31,1),(35780676901,1)] .leaf .leaf)) (.node 11092009839389 2 [(2,2),(2773002459847,1)] (.node 11092009839373 5 [(2,2),(3,3),(7,1),(11,1),(23,1),(31,1),(1870709,1)] .leaf .leaf) (.node 11092009839433 5 [(2,3),(3,1),(41,1),(11272367723,1)] .leaf .leaf))))

private def tree925_942 : CertTree := (.node 11092009839683 2 [(2,1),(31,1),(178903384511,1)] (.node 11092009839569 3 [(2,4),(7,1),(389,1),(4289,1),(59359,1)] (.node 11092009839517 2 [(2,2),(3,2),(131,1),(2351995301,1)] (.node 11092009839509 2 [(2,2),(13,1),(213307881529,1)] (.node 11092009839479 7 [(2,1),(653,1),(19237,1),(441499,1)] .leaf .leaf) .leaf) (.node 11092009839523 2 [(2,1),(3,1),(1033,1),(19543,1),(91573,1)] .leaf .leaf)) (.node 11092009839641 3 [(2,3),(5,1),(19,1),(37,1),(14461,1),(27277,1)] (.node 11092009839587 2 [(2,1),(13,1),(1747,1),(7951,1),(30713,1)] .leaf .leaf) (.node 11092009839667 2 [(2,1),(3,1),(7,1),(53,1),(59,1),(84456499,1)] .leaf .leaf))) (.node 11092009839817 10 [(2,3),(3,1),(17,1),(27186298627,1)] (.node 11092009839793 5 [(2,4),(3,1),(7,1),(19,1),(1737470213,1)] (.node 11092009839749 3 [(2,2),(17,1),(163117791761,1)] (.node 11092009839737 3 [(2,3),(7,1),(198071604281,1)] .leaf .leaf) .leaf) (.node 11092009839797 2 [(2,2),(29,1),(95620774481,1)] .leaf .leaf)) (.node 11092009839923 2 [(2,1),(11,1),(504182265451,1)] (.node 11092009839829 23 [(2,2),(3,1),(25999,1),(35552681,1)] .leaf .leaf) (.node 11092009839943 3 [(2,1),(3,1),(126823,1),(14576759,1)] .leaf .leaf))))

private def tree907_942 : CertTree := .node 11092009839457 5 [(2,5),(3,1),(7,2),(13,1),(181384253,1)] tree907_924 tree925_942

private def tree870_942 : CertTree := .node 11092009838867 2 [(2,1),(11,1),(23,1),(21920968061,1)] tree870_906 tree907_942

private def tree943_960 : CertTree := (.node 11092009840199 7 [(2,1),(7,1),(1949,1),(406509193,1)] (.node 11092009840081 31 [(2,4),(3,1),(5,1),(13,2),(5683,1),(48121,1)] (.node 11092009839997 2 [(2,2),(3,1),(1433,1),(8059,1),(80039,1)] (.node 11092009839991 29 [(2,1),(3,1),(5,1),(443,1),(834613231,1)] (.node 11092009839959 11 [(2,1),(238649,1),(23239171,1)] .leaf .leaf) .leaf) (.node 11092009840031 7 [(2,1),(5,1),(7,1),(43,1),(3685053103,1)] .leaf .leaf)) (.node 11092009840111 7 [(2,1),(3,2),(5,1),(571,1),(673,1),(320713,1)] (.node 11092009840103 5 [(2,1),(857,1),(1367,1),(4734029,1)] .leaf .leaf) (.node 11092009840141 6 [(2,2),(3,1),(5,1),(409,1),(451997141,1)] .leaf .leaf))) (.node 11092009840357 6 [(2,2),(3,1),(14549,1),(63532487,1)] (.node 11092009840253 2 [(2,2),(11,2),(41,1),(20113,1),(27791,1)] (.node 11092009840243 13 [(2,1),(3,1),(83,1),(397,1),(56103557,1)] (.node 11092009840217 3 [(2,3),(139,1),(9974828993,1)] .leaf .leaf) .leaf) (.node 11092009840319 7 [(2,1),(11,1),(29,1),(17385595361,1)] .leaf .leaf)) (.node 11092009840393 10 [(2,3),(3,1),(13,1),(35551313591,1)] (.node 11092009840369 7 [(2,4),(3,1),(661,1),(1877,1),(186253,1)] .leaf .leaf) (.node 11092009840403 2 [(2,1),(5546004920201,1)] .leaf .leaf))))

private def tree961_978 : CertTree := (.node 11092009840559 7 [(2,1),(300953,1),(18428143,1)] (.node 11092009840517 2 [(2,2),(11,1),(61441,1),(4102979,1)] (.node 11092009840489 13 [(2,3),(3,2),(31,1),(569,1),(8733811,1)] (.node 11092009840469 2 [(2,2),(281,1),(9868336157,1)] (.node 11092009840441 14 [(2,3),(3,1),(5,1),(73,1),(317,1),(3994357,1)] .leaf .leaf) .leaf) (.node 11092009840501 2 [(2,2),(3,1),(5,3),(7394673227,1)] .leaf .leaf)) (.node 11092009840537 5 [(2,3),(3,1),(149,1),(6779,1),(457559,1)] (.node 11092009840523 2 [(2,1),(13,1),(23,1),(2381,1),(7790219,1)] .leaf .leaf) (.node 11092009840543 5 [(2,1),(3,2),(616222768919,1)] .leaf .leaf))) (.node 11092009840771 3 [(2,1),(3,1),(5,1),(38851,1),(9516709,1)] (.node 11092009840699 3 [(2,1),(3,1),(307,1),(6021720869,1)] (.node 11092009840679 11 [(2,1),(13,1),(1013,1),(421140931,1)] (.node 11092009840651 3 [(2,1),(3,2),(5,2),(24648910757,1)] .leaf .leaf) .leaf) (.node 11092009840759 3 [(2,1),(3,2),(7,1),(11,1),(8002893103,1)] .leaf .leaf)) (.node 11092009840817 3 [(2,4),(693250615051,1)] (.node 11092009840777 10 [(2,3),(3,5),(5705766379,1)] .leaf .leaf) (.node 11092009840931 2 [(2,1),(5,1),(134677,1),(8236009,1)] .leaf .leaf))))

private def tree943_978 : CertTree := .node 11092009840409 3 [(2,3),(7,1),(53,1),(83,1),(101,1),(445807,1)] tree943_960 tree961_978

private def tree979_996 : CertTree := (.node 11092009841153 3 [(2,9),(21664081721,1)] (.node 11092009841053 2 [(2,2),(3,1),(7,1),(227,1),(581708089,1)] (.node 11092009840987 2 [(2,1),(3,1),(2423,1),(762966697,1)] (.node 11092009840973 2 [(2,2),(17,1),(37,1),(827,1),(5330821,1)] (.node 11092009840969 11 [(2,3),(3,1),(7,1),(66023868101,1)] .leaf .leaf) .leaf) (.node 11092009841041 7 [(2,4),(3,1),(5,1),(17,1),(11161,1),(243583,1)] .leaf .leaf)) (.node 11092009841117 2 [(2,2),(347,1),(71263,1),(112139,1)] (.node 11092009841111 11 [(2,1),(5,1),(11,1),(100836453101,1)] .leaf .leaf) (.node 11092009841131 2 [(2,1),(3,1),(5,1),(29,1),(12749436599,1)] .leaf .leaf))) (.node 11092009841257 5 [(2,3),(3,1),(53,1),(79,1),(110381437,1)] (.node 11092009841183 5 [(2,1),(1489,1),(3724650719,1)] (.node 11092009841167 3 [(2,1),(3,1),(23,1),(80376882907,1)] (.node 11092009841161 13 [(2,3),(3,1),(5,1),(19,1),(3823,1),(1272539,1)] .leaf .leaf) .leaf) (.node 11092009841221 6 [(2,2),(3,1),(5,1),(7,2),(11,2),(211,1),(147773,1)] .leaf .leaf)) (.node 11092009841273 3 [(2,3),(841369,1),(1647911,1)] (.node 11092009841267 2 [(2,1),(61,1),(2851,1),(4211,1),(7573,1)] .leaf .leaf) (.node 11092009841287 3 [(2,1),(3,1),(11,1),(367,1),(631,1),(725723,1)] .leaf .leaf))))

private def tree997_1014 : CertTree := (.node 11092009841503 5 [(2,1),(3,1),(19,1),(38287,1),(2541289,1)] (.node 11092009841401 13 [(2,3),(3,1),(5,2),(41,1),(373,1),(1208833,1)] (.node 11092009841347 3 [(2,1),(3,1),(7,1),(17,1),(15535027789,1)] (.node 11092009841323 2 [(2,1),(3,1),(1848668306887,1)] (.node 11092009841303 5 [(2,1),(13,1),(239,1),(32467,1),(54979,1)] .leaf .leaf) .leaf) (.node 11092009841357 2 [(2,2),(31,1),(277,1),(6911,1),(46727,1)] .leaf .leaf)) (.node 11092009841459 2 [(2,1),(7,1),(13,1),(223,1),(14293,1),(19121,1)] (.node 11092009841417 3 [(2,3),(7,3),(37,1),(109250747,1)] .leaf .leaf) (.node 11092009841477 2 [(2,2),(2773002460369,1)] .leaf .leaf))) (.node 11092009841611 2 [(2,1),(3,1),(5,1),(3119,1),(118542373,1)] (.node 11092009841593 5 [(2,3),(3,1),(281,1),(1644722693,1)] (.node 11092009841569 13 [(2,5),(3,2),(38513923061,1)] (.node 11092009841509 2 [(2,2),(3,1),(1171,1),(789354529,1)] .leaf .leaf) .leaf) (.node 11092009841609 3 [(2,3),(73,1),(6263,1),(3032599,1)] .leaf .leaf)) (.node 11092009841657 3 [(2,3),(463,1),(2994603089,1)] (.node 11092009841639 11 [(2,1),(11,1),(37,1),(13626547717,1)] .leaf .leaf) (.node 11092009841701 6 [(2,2),(3,1),(5,2),(36973366139,1)] .leaf .leaf))))

private def tree979_1014 : CertTree := .node 11092009841299 2 [(2,1),(3,2),(1733,1),(355581517,1)] tree979_996 tree997_1014

private def tree943_1014 : CertTree := .node 11092009840937 3 [(2,3),(23,1),(60282662179,1)] tree943_978 tree979_1014

private def tree870_1014 : CertTree := .node 11092009839949 2 [(2,2),(3,2),(107,1),(2879545649,1)] tree870_942 tree943_1014

private def tree1015_1033 : CertTree := (.node 11092009842049 7 [(2,7),(3,1),(947,1),(30502051,1)] (.node 11092009841953 5 [(2,5),(3,1),(13,1),(1613,1),(5510123,1)] (.node 11092009841893 13 [(2,2),(3,2),(7,1),(41,1),(53,1),(2731,1),(7417,1)] (.node 11092009841881 19 [(2,3),(3,1),(5,1),(11,1),(8403037759,1)] (.node 11092009841761 19 [(2,5),(3,1),(5,1),(2441,1),(9466757,1)] .leaf .leaf) .leaf) (.node 11092009841903 5 [(2,1),(11,1),(23,1),(83,1),(389,1),(678941,1)] .leaf .leaf)) (.node 11092009842013 5 [(2,2),(3,1),(11,1),(1031,1),(81503761,1)] (.node 11092009841989 2 [(2,2),(3,1),(47,1),(19666684117,1)] (.node 11092009841987 2 [(2,1),(6793,1),(816429401,1)] .leaf .leaf) .leaf) (.node 11092009842041 3 [(2,3),(5,1),(23,1),(2213,1),(5448049,1)] .leaf .leaf))) (.node 11092009842229 6 [(2,2),(3,1),(7,1),(132047736217,1)] (.node 11092009842163 2 [(2,1),(3,2),(17,1),(31,2),(139,1),(271363,1)] (.node 11092009842107 2 [(2,1),(5546004921053,1)] (.node 11092009842083 2 [(2,1),(13,1),(37,1),(47,1),(1723,1),(142381,1)] .leaf .leaf) .leaf) (.node 11092009842211 2 [(2,1),(3,1),(5,1),(11,1),(53,1),(97,1),(6538057,1)] .leaf .leaf)) (.node 11092009842259 2 [(2,1),(3,1),(229,1),(239,1),(263,1),(128431,1)] (.node 11092009842239 7 [(2,1),(13,1),(1487,1),(3557,1),(80657,1)] .leaf .leaf) (.node 11092009842269 2 [(2,2),(4789,1),(579035803,1)] .leaf .leaf))))

private def tree1034_1051 : CertTree := (.node 11092009842583 3 [(2,1),(3,1),(463,1),(3992804119,1)] (.node 11092009842449 3 [(2,4),(693250615153,1)] (.node 11092009842421 2 [(2,2),(3,1),(5,1),(13,1),(14220525439,1)] (.node 11092009842373 2 [(2,2),(3,1),(228883,1),(4038457,1)] (.node 11092009842337 5 [(2,5),(3,1),(821,1),(140732971,1)] .leaf .leaf) .leaf) (.node 11092009842443 2 [(2,1),(1097869,1),(5051609,1)] .leaf .leaf)) (.node 11092009842499 11 [(2,1),(3,1),(13,1),(59,1),(2410258549,1)] (.node 11092009842457 10 [(2,3),(3,1),(919,1),(16301,1),(30851,1)] .leaf .leaf) (.node 11092009842517 6 [(2,2),(3,1),(107,1),(8638636949,1)] .leaf .leaf))) (.node 11092009842833 3 [(2,4),(19,1),(101,1),(361256183,1)] (.node 11092009842773 2 [(2,2),(2773002460693,1)] (.node 11092009842701 2 [(2,2),(5,2),(110920098427,1)] (.node 11092009842631 7 [(2,1),(3,2),(5,1),(41,1),(73,1),(101,1),(407699,1)] .leaf .leaf) .leaf) (.node 11092009842827 2 [(2,1),(11,1),(401,1),(6101,1),(206083,1)] .leaf .leaf)) (.node 11092009842931 2 [(2,1),(3,1),(5,1),(369733661431,1)] (.node 11092009842923 2 [(2,1),(73,2),(131,1),(7944439,1)] .leaf .leaf) (.node 11092009842943 5 [(2,1),(3,1),(7,1),(89,1),(2967364859,1)] .leaf .leaf))))

private def tree1015_1051 : CertTree := .node 11092009842289 7 [(2,4),(3,3),(449,1),(57184741,1)] tree1015_1033 tree1034_1051

private def tree1052_1069 : CertTree := (.node 11092009843133 2 [(2,2),(2773002460783,1)] (.node 11092009843027 2 [(2,1),(3,2),(7,1),(1871,1),(47050681,1)] (.node 11092009842989 2 [(2,2),(47459,1),(58429433,1)] (.node 11092009842971 2 [(2,1),(5,1),(7,1),(37,1),(59,1),(72586937,1)] (.node 11092009842967 6 [(2,1),(3,1),(13,1),(71,1),(2002890907,1)] .leaf .leaf) .leaf) (.node 11092009843001 3 [(2,3),(5,3),(12791,1),(867173,1)] .leaf .leaf)) (.node 11092009843127 5 [(2,1),(43,1),(46663,1),(2764007,1)] (.node 11092009843087 3 [(2,1),(3,1),(751,1),(13759,1),(178909,1)] .leaf .leaf) (.node 11092009843129 7 [(2,3),(3,1),(462167076797,1)] .leaf .leaf))) (.node 11092009843273 13 [(2,3),(3,1),(113,1),(4089974131,1)] (.node 11092009843177 5 [(2,3),(3,1),(9109,1),(50737411,1)] (.node 11092009843171 2 [(2,1),(3,2),(5,1),(487,1),(1621,1),(156119,1)] (.node 11092009843139 2 [(2,1),(7,1),(792286417367,1)] .leaf .leaf) .leaf) (.node 11092009843249 14 [(2,4),(3,1),(231083538401,1)] .leaf .leaf)) (.node 11092009843393 5 [(2,6),(3,1),(29,1),(71,1),(28057739,1)] (.node 11092009843379 2 [(2,1),(229027,1),(24215507,1)] .leaf .leaf) (.node 11092009843399 3 [(2,1),(3,1),(11,2),(47,1),(325069159,1)] .leaf .leaf))))

private def tree1070_1087 : CertTree := (.node 11092009843669 6 [(2,2),(3,1),(13,1),(19,1),(3742243537,1)] (.node 11092009843609 11 [(2,3),(3,1),(462167076817,1)] (.node 11092009843561 7 [(2,3),(3,1),(5,1),(59,1),(1566668057,1)] (.node 11092009843517 2 [(2,2),(7,1),(19,1),(149,1),(2347,1),(59621,1)] (.node 11092009843483 2 [(2,1),(3,1),(53,1),(157,1),(222169007,1)] .leaf .leaf) .leaf) (.node 11092009843591 15 [(2,1),(3,1),(5,1),(13,1),(17,1),(719,1),(2326847,1)] .leaf .leaf)) (.node 11092009843643 2 [(2,1),(7,1),(13,1),(43,2),(67,1),(193,1),(2549,1)] (.node 11092009843631 13 [(2,1),(5,1),(19,1),(1307,1),(44666411,1)] .leaf .leaf) (.node 11092009843661 3 [(2,2),(5,1),(554600492183,1)] .leaf .leaf))) (.node 11092009843919 7 [(2,1),(103141,1),(53771099,1)] (.node 11092009843807 3 [(2,1),(3,1),(1848668307301,1)] (.node 11092009843753 10 [(2,3),(3,1),(211,1),(971,1),(2255783,1)] (.node 11092009843699 2 [(2,1),(3,1),(7,1),(264095472469,1)] .leaf .leaf) .leaf) (.node 11092009843883 2 [(2,1),(11,2),(102103,1),(448907,1)] .leaf .leaf)) (.node 11092009844077 5 [(2,2),(3,1),(7,1),(132047736239,1)] (.node 11092009843933 2 [(2,2),(3,1),(37,1),(149827,1),(166739,1)] .leaf .leaf) (.node 11092009844161 17 [(2,6),(3,2),(5,1),(7,3),(1489,1),(7541,1)] .leaf .leaf))))

private def tree1052_1087 : CertTree := .node 11092009843417 5 [(2,3),(3,1),(883,1),(4139,1),(126457,1)] tree1052_1069 tree1070_1087

private def tree1015_1087 : CertTree := .node 11092009842959 11 [(2,1),(11,1),(41,1),(12297128429,1)] tree1015_1051 tree1052_1087

private def tree1088_1105 : CertTree := (.node 11092009844521 13 [(2,3),(3,2),(5,1),(11,1),(2801012587,1)] (.node 11092009844417 3 [(2,6),(43,1),(79,1),(51019327,1)] (.node 11092009844401 7 [(2,4),(3,1),(5,2),(1511,1),(6117367,1)] (.node 11092009844369 3 [(2,4),(693250615273,1)] (.node 11092009844341 2 [(2,2),(3,4),(5,1),(23,1),(1973,1),(150883,1)] .leaf .leaf) .leaf) (.node 11092009844411 2 [(2,1),(5,1),(11,1),(149,1),(4591,1),(147409,1)] .leaf .leaf)) (.node 11092009844437 2 [(2,2),(3,1),(29,1),(53,1),(5387,1),(111637,1)] (.node 11092009844429 2 [(2,2),(19,1),(145947497953,1)] .leaf .leaf) (.node 11092009844453 2 [(2,2),(1161449,1),(2387537,1)] .leaf .leaf))) (.node 11092009844749 2 [(2,2),(3,1),(7,2),(18863962321,1)] (.node 11092009844569 7 [(2,3),(3,1),(132757,1),(3481301,1)] (.node 11092009844543 5 [(2,1),(11,1),(17,1),(19,1),(53,1),(167,1),(176357,1)] (.node 11092009844527 5 [(2,1),(3,1),(13,1),(47,1),(3833,1),(789367,1)] .leaf .leaf) .leaf) (.node 11092009844677 2 [(2,2),(3,1),(4451,1),(207668873,1)] .leaf .leaf)) (.node 11092009844767 5 [(2,1),(3,1),(31,1),(38747,1),(1539073,1)] (.node 11092009844759 7 [(2,1),(5546004922379,1)] .leaf .leaf) (.node 11092009844771 2 [(2,1),(5,1),(19,1),(293,1),(199245731,1)] .leaf .leaf))))

private def tree1106_1123 : CertTree := (.node 11092009845179 2 [(2,1),(53,1),(1613,1),(5003,1),(12967,1)] (.node 11092009845031 3 [(2,1),(3,1),(5,1),(23,1),(3347,1),(4802921,1)] (.node 11092009844947 2 [(2,1),(3,1),(1848668307491,1)] (.node 11092009844873 3 [(2,3),(11,1),(48661,1),(2590279,1)] (.node 11092009844819 2 [(2,1),(7,1),(383729,1),(2064703,1)] .leaf .leaf) .leaf) (.node 11092009845011 2 [(2,1),(5,1),(1109200984501,1)] .leaf .leaf)) (.node 11092009845121 23 [(2,7),(3,1),(5,1),(17,1),(97,1),(3503389,1)] (.node 11092009845073 5 [(2,4),(3,1),(13,1),(53,1),(631,1),(531521,1)] .leaf .leaf) (.node 11092009845143 5 [(2,1),(151,1),(36728509421,1)] .leaf .leaf))) (.node 11092009845289 31 [(2,3),(3,1),(197,1),(2346025771,1)] (.node 11092009845253 6 [(2,2),(3,1),(7,1),(132047736253,1)] (.node 11092009845251 2 [(2,1),(5,3),(67,1),(662209543,1)] (.node 11092009845221 2 [(2,2),(5,1),(139,1),(3989931599,1)] .leaf .leaf) .leaf) (.node 11092009845263 5 [(2,1),(31,1),(178903384601,1)] .leaf .leaf)) (.node 11092009845391 3 [(2,1),(3,1),(5,1),(53,2),(131624657,1)] (.node 11092009845347 2 [(2,1),(503777,1),(11008849,1)] .leaf .leaf) (.node 11092009845407 5 [(2,1),(7,1),(792286417529,1)] .leaf .leaf))))

private def tree1088_1123 : CertTree := .node 11092009844779 10 [(2,1),(3,1),(1078681,1),(1713823,1)] tree1088_1105 tree1106_1123

private def tree1124_1141 : CertTree := (.node 30110134442083 2 [(2,1),(3,1),(17,1),(31,1),(457,1),(20836973,1)] (.node 30110134441991 7 [(2,1),(5,1),(101,1),(29812014299,1)] (.node 30110134441951 6 [(2,1),(3,2),(5,2),(37,1),(929,1),(1946627,1)] (.node 30110134441939 3 [(2,1),(3,1),(5018355740323,1)] (.node 30110134441931 2 [(2,1),(5,1),(5813,1),(517979261,1)] .leaf .leaf) .leaf) (.node 30110134441973 2 [(2,2),(13,2),(44541618997,1)] .leaf .leaf)) (.node 30110134442039 13 [(2,1),(7,1),(19,1),(293,1),(1489,1),(259459,1)] (.node 30110134441999 3 [(2,1),(3,1),(13,1),(97,1),(3979663553,1)] .leaf .leaf) (.node 30110134442053 5 [(2,2),(3,1),(7,1),(1013,1),(8011,1),(44171,1)] .leaf .leaf))) (.node 30110134442207 5 [(2,1),(7,1),(13,1),(31,1),(5336783843,1)] (.node 30110134442137 15 [(2,3),(3,1),(7,1),(179226990727,1)] (.node 30110134442131 2 [(2,1),(3,2),(5,1),(593,1),(659,1),(856111,1)] (.node 30110134442111 11 [(2,1),(5,1),(38873,1),(77457707,1)] .leaf .leaf) .leaf) (.node 30110134442159 7 [(2,1),(67,1),(224702495837,1)] .leaf .leaf)) (.node 30110134442287 3 [(2,1),(3,1),(17,1),(367,1),(804352579,1)] (.node 30110134442279 11 [(2,1),(11,1),(1109,1),(3529,1),(349709,1)] .leaf .leaf) (.node 30110134442291 6 [(2,1),(5,1),(7,1),(29,1),(149,1),(977,1),(101891,1)] .leaf .leaf))))

private def tree1142_1159 : CertTree := (.node 30110134442639 11 [(2,1),(29,1),(47,1),(11045537213,1)] (.node 30110134442491 15 [(2,1),(3,2),(5,1),(17,2),(79,2),(251,1),(739,1)] (.node 30110134442429 2 [(2,2),(311,1),(24204288137,1)] (.node 30110134442383 3 [(2,1),(3,2),(131,1),(12769353029,1)] (.node 30110134442363 5 [(2,1),(13,1),(383,1),(3023713039,1)] .leaf .leaf) .leaf) (.node 30110134442447 5 [(2,1),(73,1),(317,1),(7643,1),(85121,1)] .leaf .leaf)) (.node 30110134442621 2 [(2,2),(5,1),(66721,1),(22564211,1)] (.node 30110134442567 5 [(2,1),(1239893,1),(12142231,1)] .leaf .leaf) (.node 30110134442623 3 [(2,1),(3,1),(13,1),(23,1),(31511,1),(532633,1)] .leaf .leaf))) (.node 30110134442701 2 [(2,2),(3,1),(5,2),(13,1),(173,1),(44627441,1)] (.node 30110134442693 2 [(2,2),(7527533610673,1)] (.node 30110134442681 3 [(2,3),(5,1),(239,1),(1063,1),(2962931,1)] (.node 30110134442669 2 [(2,2),(7,1),(23,1),(103,1),(197,1),(2304217,1)] .leaf .leaf) .leaf) (.node 30110134442699 2 [(2,1),(373,1),(17957,1),(2247709,1)] .leaf .leaf)) (.node 30110134442749 2 [(2,2),(3,1),(167,1),(27277,1),(550831,1)] (.node 30110134442747 2 [(2,1),(15055067221373,1)] .leaf .leaf) (.node 30110134442767 5 [(2,1),(3,1),(7,1),(82727,1),(8665949,1)] .leaf .leaf))))

private def tree1124_1159 : CertTree := .node 30110134442341 2 [(2,2),(3,1),(5,1),(163,1),(1913,1),(1609381,1)] tree1124_1141 tree1142_1159

private def tree1088_1159 : CertTree := .node 15055067221373 3 [(2,2),(349,1),(10784432107,1)] tree1088_1123 tree1124_1159

private def tree1015_1159 : CertTree := .node 11092009844207 5 [(2,1),(5546004922103,1)] tree1015_1087 tree1088_1159

private def tree870_1159 : CertTree := .node 11092009841723 2 [(2,1),(5546004920861,1)] tree870_1014 tree1015_1159

private def tree580_1159 : CertTree := .node 11092009837847 5 [(2,1),(7,1),(792286416989,1)] tree580_869 tree870_1159

private def tree0_1159 : CertTree := .node 132047736217 7 [(2,3),(3,1),(11,1),(59,1),(647,1),(13103,1)] tree0_579 tree580_1159

private def primeTable := tree0_1159

private theorem ok_tree0_18 : treeOK primeTable tree0_18=true :=
  by decide +kernel

private theorem ok_tree19_36 : treeOK primeTable tree19_36=true :=
  by decide +kernel

private theorem ok_tree0_36 : treeOK primeTable tree0_36=true :=
  joined primeTable 124712989 2 [(2,2),(3,1),(1879,1),(5531,1)] tree0_18 tree19_36 (by decide +kernel) ok_tree0_18 ok_tree19_36

private theorem ok_tree37_54 : treeOK primeTable tree37_54=true :=
  by decide +kernel

private theorem ok_tree55_72 : treeOK primeTable tree55_72=true :=
  by decide +kernel

private theorem ok_tree37_72 : treeOK primeTable tree37_72=true :=
  joined primeTable 295118951 7 [(2,1),(5,2),(7,1),(83,1),(10159,1)] tree37_54 tree55_72 (by decide +kernel) ok_tree37_54 ok_tree55_72

private theorem ok_tree0_72 : treeOK primeTable tree0_72=true :=
  joined primeTable 193066319 17 [(2,1),(47,1),(2053897,1)] tree0_36 tree37_72 (by decide +kernel) ok_tree0_36 ok_tree37_72

private theorem ok_tree73_90 : treeOK primeTable tree73_90=true :=
  by decide +kernel

private theorem ok_tree91_108 : treeOK primeTable tree91_108=true :=
  by decide +kernel

private theorem ok_tree73_108 : treeOK primeTable tree73_108=true :=
  joined primeTable 525438647 5 [(2,1),(29,1),(9059287,1)] tree73_90 tree91_108 (by decide +kernel) ok_tree73_90 ok_tree91_108

private theorem ok_tree109_126 : treeOK primeTable tree109_126=true :=
  by decide +kernel

private theorem ok_tree127_144 : treeOK primeTable tree127_144=true :=
  by decide +kernel

private theorem ok_tree109_144 : treeOK primeTable tree109_144=true :=
  joined primeTable 590238353 3 [(2,4),(11,1),(3353627,1)] tree109_126 tree127_144 (by decide +kernel) ok_tree109_126 ok_tree127_144

private theorem ok_tree73_144 : treeOK primeTable tree73_144=true :=
  joined primeTable 590238053 2 [(2,2),(23,1),(71,1),(109,1),(829,1)] tree73_108 tree109_144 (by decide +kernel) ok_tree73_108 ok_tree109_144

private theorem ok_tree0_144 : treeOK primeTable tree0_144=true :=
  joined primeTable 372342169 14 [(2,3),(3,2),(11,2),(79,1),(541,1)] tree0_72 tree73_144 (by decide +kernel) ok_tree0_72 ok_tree73_144

private theorem ok_tree145_163 : treeOK primeTable tree145_163=true :=
  by decide +kernel

private theorem ok_tree164_181 : treeOK primeTable tree164_181=true :=
  by decide +kernel

private theorem ok_tree145_181 : treeOK primeTable tree145_181=true :=
  joined primeTable 590238973 2 [(2,2),(3,2),(23,1),(29,1),(47,1),(523,1)] tree145_163 tree164_181 (by decide +kernel) ok_tree145_163 ok_tree164_181

private theorem ok_tree182_199 : treeOK primeTable tree182_199=true :=
  by decide +kernel

private theorem ok_tree200_217 : treeOK primeTable tree200_217=true :=
  by decide +kernel

private theorem ok_tree182_217 : treeOK primeTable tree182_217=true :=
  joined primeTable 590239667 2 [(2,1),(295119833,1)] tree182_199 tree200_217 (by decide +kernel) ok_tree182_199 ok_tree200_217

private theorem ok_tree145_217 : treeOK primeTable tree145_217=true :=
  joined primeTable 590239249 7 [(2,4),(3,1),(23,1),(534637,1)] tree145_181 tree182_217 (by decide +kernel) ok_tree145_181 ok_tree182_217

private theorem ok_tree218_235 : treeOK primeTable tree218_235=true :=
  by decide +kernel

private theorem ok_tree236_253 : treeOK primeTable tree236_253=true :=
  by decide +kernel

private theorem ok_tree218_253 : treeOK primeTable tree218_253=true :=
  joined primeTable 682595759 17 [(2,1),(13,1),(31,1),(37,1),(47,1),(487,1)] tree218_235 tree236_253 (by decide +kernel) ok_tree218_235 ok_tree236_253

private theorem ok_tree254_271 : treeOK primeTable tree254_271=true :=
  by decide +kernel

private theorem ok_tree272_289 : treeOK primeTable tree272_289=true :=
  by decide +kernel

private theorem ok_tree254_289 : treeOK primeTable tree254_289=true :=
  joined primeTable 2007634583 5 [(2,1),(19,1),(52832489,1)] tree254_271 tree272_289 (by decide +kernel) ok_tree254_271 ok_tree272_289

private theorem ok_tree218_289 : treeOK primeTable tree218_289=true :=
  joined primeTable 931162679 13 [(2,1),(19,2),(43,1),(89,1),(337,1)] tree218_253 tree254_289 (by decide +kernel) ok_tree218_253 ok_tree254_289

private theorem ok_tree145_289 : treeOK primeTable tree145_289=true :=
  joined primeTable 590240041 11 [(2,3),(3,1),(5,1),(13,1),(71,1),(73,2)] tree145_217 tree218_289 (by decide +kernel) ok_tree145_217 ok_tree218_289

private theorem ok_tree0_289 : treeOK primeTable tree0_289=true :=
  joined primeTable 590238713 3 [(2,3),(7,2),(1505711,1)] tree0_144 tree145_289 (by decide +kernel) ok_tree0_144 ok_tree145_289

private theorem ok_tree290_308 : treeOK primeTable tree290_308=true :=
  by decide +kernel

private theorem ok_tree309_326 : treeOK primeTable tree309_326=true :=
  by decide +kernel

private theorem ok_tree290_326 : treeOK primeTable tree290_326=true :=
  joined primeTable 4814240383 3 [(2,1),(3,2),(7,1),(1823,1),(20959,1)] tree290_308 tree309_326 (by decide +kernel) ok_tree290_308 ok_tree309_326

private theorem ok_tree327_344 : treeOK primeTable tree327_344=true :=
  by decide +kernel

private theorem ok_tree345_362 : treeOK primeTable tree345_362=true :=
  by decide +kernel

private theorem ok_tree327_362 : treeOK primeTable tree327_362=true :=
  joined primeTable 10425579457 5 [(2,6),(3,1),(131,1),(414503,1)] tree327_344 tree345_362 (by decide +kernel) ok_tree327_344 ok_tree345_362

private theorem ok_tree290_362 : treeOK primeTable tree290_362=true :=
  joined primeTable 9308124061 2 [(2,2),(3,1),(5,1),(155135401,1)] tree290_326 tree327_362 (by decide +kernel) ok_tree290_326 ok_tree327_362

private theorem ok_tree363_380 : treeOK primeTable tree363_380=true :=
  by decide +kernel

private theorem ok_tree381_398 : treeOK primeTable tree381_398=true :=
  by decide +kernel

private theorem ok_tree363_398 : treeOK primeTable tree363_398=true :=
  joined primeTable 10425580201 31 [(2,3),(3,3),(5,2),(7,1),(83,1),(3323,1)] tree363_380 tree381_398 (by decide +kernel) ok_tree363_380 ok_tree381_398

private theorem ok_tree399_416 : treeOK primeTable tree399_416=true :=
  by decide +kernel

private theorem ok_tree417_434 : treeOK primeTable tree417_434=true :=
  by decide +kernel

private theorem ok_tree399_434 : treeOK primeTable tree399_434=true :=
  joined primeTable 10425581063 5 [(2,1),(13,1),(400983887,1)] tree399_416 tree417_434 (by decide +kernel) ok_tree399_416 ok_tree417_434

private theorem ok_tree363_434 : treeOK primeTable tree363_434=true :=
  joined primeTable 10425580703 5 [(2,1),(47,1),(73,1),(607,1),(2503,1)] tree363_398 tree399_434 (by decide +kernel) ok_tree363_398 ok_tree399_434

private theorem ok_tree290_434 : treeOK primeTable tree290_434=true :=
  joined primeTable 10425579859 2 [(2,1),(3,2),(579198881,1)] tree290_362 tree363_434 (by decide +kernel) ok_tree290_362 ok_tree363_434

private theorem ok_tree435_453 : treeOK primeTable tree435_453=true :=
  by decide +kernel

private theorem ok_tree454_471 : treeOK primeTable tree454_471=true :=
  by decide +kernel

private theorem ok_tree435_471 : treeOK primeTable tree435_471=true :=
  joined primeTable 10425581917 6 [(2,2),(3,1),(241,1),(607,1),(5939,1)] tree435_453 tree454_471 (by decide +kernel) ok_tree435_453 ok_tree454_471

private theorem ok_tree472_489 : treeOK primeTable tree472_489=true :=
  by decide +kernel

private theorem ok_tree490_507 : treeOK primeTable tree490_507=true :=
  by decide +kernel

private theorem ok_tree472_507 : treeOK primeTable tree472_507=true :=
  joined primeTable 10425582743 5 [(2,1),(5212791371,1)] tree472_489 tree490_507 (by decide +kernel) ok_tree472_489 ok_tree490_507

private theorem ok_tree435_507 : treeOK primeTable tree435_507=true :=
  joined primeTable 10425582337 5 [(2,8),(3,1),(13,1),(41,1),(25469,1)] tree435_471 tree472_507 (by decide +kernel) ok_tree435_471 ok_tree472_507

private theorem ok_tree508_525 : treeOK primeTable tree508_525=true :=
  by decide +kernel

private theorem ok_tree526_543 : treeOK primeTable tree526_543=true :=
  by decide +kernel

private theorem ok_tree508_543 : treeOK primeTable tree508_543=true :=
  joined primeTable 13761798803 2 [(2,1),(6880899401,1)] tree508_525 tree526_543 (by decide +kernel) ok_tree508_525 ok_tree526_543

private theorem ok_tree544_561 : treeOK primeTable tree544_561=true :=
  by decide +kernel

private theorem ok_tree562_579 : treeOK primeTable tree562_579=true :=
  by decide +kernel

private theorem ok_tree544_579 : treeOK primeTable tree544_579=true :=
  joined primeTable 44541618997 11 [(2,2),(3,1),(7,1),(83,1),(313,1),(20411,1)] tree544_561 tree562_579 (by decide +kernel) ok_tree544_561 ok_tree562_579

private theorem ok_tree508_579 : treeOK primeTable tree508_579=true :=
  joined primeTable 21664081721 6 [(2,3),(5,1),(541602043,1)] tree508_543 tree544_579 (by decide +kernel) ok_tree508_543 ok_tree544_579

private theorem ok_tree435_579 : treeOK primeTable tree435_579=true :=
  joined primeTable 10425583177 10 [(2,3),(3,1),(19,1),(89,1),(256889,1)] tree435_507 tree508_579 (by decide +kernel) ok_tree435_507 ok_tree508_579

private theorem ok_tree290_579 : treeOK primeTable tree290_579=true :=
  joined primeTable 10425581429 2 [(2,2),(19,1),(137178703,1)] tree290_434 tree435_579 (by decide +kernel) ok_tree290_434 ok_tree435_579

private theorem ok_tree0_579 : treeOK primeTable tree0_579=true :=
  joined primeTable 2906711173 6 [(2,2),(3,2),(80741977,1)] tree0_289 tree290_579 (by decide +kernel) ok_tree0_289 ok_tree290_579

private theorem ok_tree580_598 : treeOK primeTable tree580_598=true :=
  by decide +kernel

private theorem ok_tree599_616 : treeOK primeTable tree599_616=true :=
  by decide +kernel

private theorem ok_tree580_616 : treeOK primeTable tree580_616=true :=
  joined primeTable 204778727513 3 [(2,3),(1423,1),(2549,1),(7057,1)] tree580_598 tree599_616 (by decide +kernel) ok_tree580_598 ok_tree599_616

private theorem ok_tree617_634 : treeOK primeTable tree617_634=true :=
  by decide +kernel

private theorem ok_tree635_652 : treeOK primeTable tree635_652=true :=
  by decide +kernel

private theorem ok_tree617_652 : treeOK primeTable tree617_652=true :=
  joined primeTable 204778728403 2 [(2,1),(3,1),(23,1),(22447,1),(66107,1)] tree617_634 tree635_652 (by decide +kernel) ok_tree617_634 ok_tree635_652

private theorem ok_tree580_652 : treeOK primeTable tree580_652=true :=
  joined primeTable 204778727911 3 [(2,1),(3,3),(5,1),(758439733,1)] tree580_616 tree617_652 (by decide +kernel) ok_tree580_616 ok_tree617_652

private theorem ok_tree653_670 : treeOK primeTable tree653_670=true :=
  by decide +kernel

private theorem ok_tree671_688 : treeOK primeTable tree671_688=true :=
  by decide +kernel

private theorem ok_tree653_688 : treeOK primeTable tree653_688=true :=
  joined primeTable 204778729303 6 [(2,1),(3,1),(7,1),(17,2),(19,1),(887941,1)] tree653_670 tree671_688 (by decide +kernel) ok_tree653_670 ok_tree671_688

private theorem ok_tree689_706 : treeOK primeTable tree689_706=true :=
  by decide +kernel

private theorem ok_tree707_724 : treeOK primeTable tree707_724=true :=
  by decide +kernel

private theorem ok_tree689_724 : treeOK primeTable tree689_724=true :=
  joined primeTable 555157672687 5 [(2,1),(3,2),(30842092927,1)] tree689_706 tree707_724 (by decide +kernel) ok_tree689_706 ok_tree707_724

private theorem ok_tree653_724 : treeOK primeTable tree653_724=true :=
  joined primeTable 504182265451 7 [(2,1),(3,1),(5,2),(3361215103,1)] tree653_688 tree689_724 (by decide +kernel) ok_tree653_688 ok_tree689_724

private theorem ok_tree580_724 : treeOK primeTable tree580_724=true :=
  joined primeTable 204778728767 5 [(2,1),(101,1),(1013756083,1)] tree580_652 tree653_724 (by decide +kernel) ok_tree580_652 ok_tree653_724

private theorem ok_tree725_743 : treeOK primeTable tree725_743=true :=
  by decide +kernel

private theorem ok_tree744_761 : treeOK primeTable tree744_761=true :=
  by decide +kernel

private theorem ok_tree725_761 : treeOK primeTable tree725_761=true :=
  joined primeTable 1848668307301 2 [(2,2),(3,2),(5,2),(53,1),(107,1),(109,1),(3323,1)] tree725_743 tree744_761 (by decide +kernel) ok_tree725_743 ok_tree744_761

private theorem ok_tree762_779 : treeOK primeTable tree762_779=true :=
  by decide +kernel

private theorem ok_tree780_797 : treeOK primeTable tree780_797=true :=
  by decide +kernel

private theorem ok_tree762_797 : treeOK primeTable tree762_797=true :=
  joined primeTable 11092009835453 2 [(2,2),(7,1),(13,1),(283,1),(107676871,1)] tree762_779 tree780_797 (by decide +kernel) ok_tree762_779 ok_tree780_797

private theorem ok_tree725_797 : treeOK primeTable tree725_797=true :=
  joined primeTable 5546004922103 5 [(2,1),(29,1),(95620774519,1)] tree725_761 tree762_797 (by decide +kernel) ok_tree725_761 ok_tree762_797

private theorem ok_tree798_815 : treeOK primeTable tree798_815=true :=
  by decide +kernel

private theorem ok_tree816_833 : treeOK primeTable tree816_833=true :=
  by decide +kernel

private theorem ok_tree798_833 : treeOK primeTable tree798_833=true :=
  joined primeTable 11092009836317 2 [(2,2),(29,1),(41,1),(12323,1),(189257,1)] tree798_815 tree816_833 (by decide +kernel) ok_tree798_815 ok_tree816_833

private theorem ok_tree834_851 : treeOK primeTable tree834_851=true :=
  by decide +kernel

private theorem ok_tree852_869 : treeOK primeTable tree852_869=true :=
  by decide +kernel

private theorem ok_tree834_869 : treeOK primeTable tree834_869=true :=
  joined primeTable 11092009837291 2 [(2,1),(3,1),(5,1),(151,1),(2448567293,1)] tree834_851 tree852_869 (by decide +kernel) ok_tree834_851 ok_tree852_869

private theorem ok_tree798_869 : treeOK primeTable tree798_869=true :=
  joined primeTable 11092009836883 3 [(2,1),(3,1),(13,1),(367,1),(387480257,1)] tree798_833 tree834_869 (by decide +kernel) ok_tree798_833 ok_tree834_869

private theorem ok_tree725_869 : treeOK primeTable tree725_869=true :=
  joined primeTable 11092009835941 6 [(2,2),(3,1),(5,1),(11,1),(17,1),(37,1),(1481,1),(18041,1)] tree725_797 tree798_869 (by decide +kernel) ok_tree725_797 ok_tree798_869

private theorem ok_tree580_869 : treeOK primeTable tree580_869=true :=
  joined primeTable 555157673159 11 [(2,1),(11,1),(109,1),(231508621,1)] tree580_724 tree725_869 (by decide +kernel) ok_tree580_724 ok_tree725_869

private theorem ok_tree870_888 : treeOK primeTable tree870_888=true :=
  by decide +kernel

private theorem ok_tree889_906 : treeOK primeTable tree889_906=true :=
  by decide +kernel

private theorem ok_tree870_906 : treeOK primeTable tree870_906=true :=
  joined primeTable 11092009838297 3 [(2,3),(3251,1),(15601,1),(27337,1)] tree870_888 tree889_906 (by decide +kernel) ok_tree870_888 ok_tree889_906

private theorem ok_tree907_924 : treeOK primeTable tree907_924=true :=
  by decide +kernel

private theorem ok_tree925_942 : treeOK primeTable tree925_942=true :=
  by decide +kernel

private theorem ok_tree907_942 : treeOK primeTable tree907_942=true :=
  joined primeTable 11092009839457 5 [(2,5),(3,1),(7,2),(13,1),(181384253,1)] tree907_924 tree925_942 (by decide +kernel) ok_tree907_924 ok_tree925_942

private theorem ok_tree870_942 : treeOK primeTable tree870_942=true :=
  joined primeTable 11092009838867 2 [(2,1),(11,1),(23,1),(21920968061,1)] tree870_906 tree907_942 (by decide +kernel) ok_tree870_906 ok_tree907_942

private theorem ok_tree943_960 : treeOK primeTable tree943_960=true :=
  by decide +kernel

private theorem ok_tree961_978 : treeOK primeTable tree961_978=true :=
  by decide +kernel

private theorem ok_tree943_978 : treeOK primeTable tree943_978=true :=
  joined primeTable 11092009840409 3 [(2,3),(7,1),(53,1),(83,1),(101,1),(445807,1)] tree943_960 tree961_978 (by decide +kernel) ok_tree943_960 ok_tree961_978

private theorem ok_tree979_996 : treeOK primeTable tree979_996=true :=
  by decide +kernel

private theorem ok_tree997_1014 : treeOK primeTable tree997_1014=true :=
  by decide +kernel

private theorem ok_tree979_1014 : treeOK primeTable tree979_1014=true :=
  joined primeTable 11092009841299 2 [(2,1),(3,2),(1733,1),(355581517,1)] tree979_996 tree997_1014 (by decide +kernel) ok_tree979_996 ok_tree997_1014

private theorem ok_tree943_1014 : treeOK primeTable tree943_1014=true :=
  joined primeTable 11092009840937 3 [(2,3),(23,1),(60282662179,1)] tree943_978 tree979_1014 (by decide +kernel) ok_tree943_978 ok_tree979_1014

private theorem ok_tree870_1014 : treeOK primeTable tree870_1014=true :=
  joined primeTable 11092009839949 2 [(2,2),(3,2),(107,1),(2879545649,1)] tree870_942 tree943_1014 (by decide +kernel) ok_tree870_942 ok_tree943_1014

private theorem ok_tree1015_1033 : treeOK primeTable tree1015_1033=true :=
  by decide +kernel

private theorem ok_tree1034_1051 : treeOK primeTable tree1034_1051=true :=
  by decide +kernel

private theorem ok_tree1015_1051 : treeOK primeTable tree1015_1051=true :=
  joined primeTable 11092009842289 7 [(2,4),(3,3),(449,1),(57184741,1)] tree1015_1033 tree1034_1051 (by decide +kernel) ok_tree1015_1033 ok_tree1034_1051

private theorem ok_tree1052_1069 : treeOK primeTable tree1052_1069=true :=
  by decide +kernel

private theorem ok_tree1070_1087 : treeOK primeTable tree1070_1087=true :=
  by decide +kernel

private theorem ok_tree1052_1087 : treeOK primeTable tree1052_1087=true :=
  joined primeTable 11092009843417 5 [(2,3),(3,1),(883,1),(4139,1),(126457,1)] tree1052_1069 tree1070_1087 (by decide +kernel) ok_tree1052_1069 ok_tree1070_1087

private theorem ok_tree1015_1087 : treeOK primeTable tree1015_1087=true :=
  joined primeTable 11092009842959 11 [(2,1),(11,1),(41,1),(12297128429,1)] tree1015_1051 tree1052_1087 (by decide +kernel) ok_tree1015_1051 ok_tree1052_1087

private theorem ok_tree1088_1105 : treeOK primeTable tree1088_1105=true :=
  by decide +kernel

private theorem ok_tree1106_1123 : treeOK primeTable tree1106_1123=true :=
  by decide +kernel

private theorem ok_tree1088_1123 : treeOK primeTable tree1088_1123=true :=
  joined primeTable 11092009844779 10 [(2,1),(3,1),(1078681,1),(1713823,1)] tree1088_1105 tree1106_1123 (by decide +kernel) ok_tree1088_1105 ok_tree1106_1123

private theorem ok_tree1124_1141 : treeOK primeTable tree1124_1141=true :=
  by decide +kernel

private theorem ok_tree1142_1159 : treeOK primeTable tree1142_1159=true :=
  by decide +kernel

private theorem ok_tree1124_1159 : treeOK primeTable tree1124_1159=true :=
  joined primeTable 30110134442341 2 [(2,2),(3,1),(5,1),(163,1),(1913,1),(1609381,1)] tree1124_1141 tree1142_1159 (by decide +kernel) ok_tree1124_1141 ok_tree1142_1159

private theorem ok_tree1088_1159 : treeOK primeTable tree1088_1159=true :=
  joined primeTable 15055067221373 3 [(2,2),(349,1),(10784432107,1)] tree1088_1123 tree1124_1159 (by decide +kernel) ok_tree1088_1123 ok_tree1124_1159

private theorem ok_tree1015_1159 : treeOK primeTable tree1015_1159=true :=
  joined primeTable 11092009844207 5 [(2,1),(5546004922103,1)] tree1015_1087 tree1088_1159 (by decide +kernel) ok_tree1015_1087 ok_tree1088_1159

private theorem ok_tree870_1159 : treeOK primeTable tree870_1159=true :=
  joined primeTable 11092009841723 2 [(2,1),(5546004920861,1)] tree870_1014 tree1015_1159 (by decide +kernel) ok_tree870_1014 ok_tree1015_1159

private theorem ok_tree580_1159 : treeOK primeTable tree580_1159=true :=
  joined primeTable 11092009837847 5 [(2,1),(7,1),(792286416989,1)] tree580_869 tree870_1159 (by decide +kernel) ok_tree580_869 ok_tree870_1159

private theorem ok_tree0_1159 : treeOK primeTable tree0_1159=true :=
  joined primeTable 132047736217 7 [(2,3),(3,1),(11,1),(59,1),(647,1),(13103,1)] tree0_579 tree580_1159 (by decide +kernel) ok_tree0_579 ok_tree580_1159

private theorem table_valid : treeOK primeTable primeTable=true := ok_tree0_1159

theorem a204778727327 : Nat.primeCounting 204778727327=Nat.primeCounting 204778727327+0 := (Nat.add_zero _).symm

theorem a555157672301 : Nat.primeCounting 555157672301=Nat.primeCounting 555157672301+0 := (Nat.add_zero _).symm

theorem a11092009835083 : Nat.primeCounting 11092009835083=Nat.primeCounting 11092009835083+0 := (Nat.add_zero _).symm

theorem a30110134441897 : Nat.primeCounting 30110134441897=Nat.primeCounting 30110134441897+0 := (Nat.add_zero _).symm

theorem a204778727423 : Nat.primeCounting 204778727423=Nat.primeCounting 204778727327+2 :=
  extend primeTable table_valid 204778727327 204778727327 204778727423 0 2 [2,11,2,3,2,59,2,5,2,3,2,6791,2,0,2,3,2,5,2,17,2,3,2,11,2,47,2,3,2,22229,2,170383,2,3,2,7,2,5,2,3,2,31,2,203351,2,3,2,5,2,7,2,3,2,17,2,19,2,3,2,13,2,83,2,3,2,163,2,5,2,3,2,23017,2,239,2,3,2,5,2,0,2,3,2,3511,2,13,2,3,2,11,2,7,2,3,2,179] a204778727327 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778727519 : Nat.primeCounting 204778727519=Nat.primeCounting 204778727327+7 :=
  extend primeTable table_valid 204778727327 204778727423 204778727519 2 7 [2,5,2,3,2,2383,2,31,2,3,2,5,2,37,2,3,2,29,2,0,2,3,2,7,2,17,2,3,2,101,2,5,2,3,2,19,2,7,2,3,2,5,2,0,2,3,2,55639,2,0,2,3,2,9619,2,229,2,3,2,11,2,5,2,3,2,7,2,13,2,3,2,5,2,19,2,3,2,521,2,7,2,3,2,4339,2,0,2,3,2,0,2,5,2,3,2,179903] a204778727423 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778727615 : Nat.primeCounting 204778727615=Nat.primeCounting 204778727327+10 :=
  extend primeTable table_valid 204778727327 204778727519 204778727615 7 10 [2,63541,2,3,2,5,2,11,2,3,2,7,2,727,2,3,2,571,2,3547,2,3,2,13,2,5,2,3,2,11,2,17,2,3,2,5,2,29,2,3,2,0,2,1601,2,3,2,0,2,13,2,3,2,7,2,5,2,3,2,0,2,53,2,3,2,5,2,7,2,3,2,97,2,11,2,3,2,23,2,2531,2,3,2,5437,2,5,2,3,2,317,2,19,2,3,2,5] a204778727519 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778727627 : Nat.primeCounting 204778727627=Nat.primeCounting 204778727327+12 :=
  extend primeTable table_valid 204778727327 204778727615 204778727627 10 12 [2,31,2,3,2,13,2,0,2,3,2,0] a204778727615 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778727677 : Nat.primeCounting 204778727677=Nat.primeCounting 204778727327+15 :=
  extend primeTable table_valid 204778727327 204778727627 204778727677 12 15 [2,7,2,3,2,41,2,5,2,3,2,0,2,77171,2,3,2,5,2,13,2,3,2,0,2,17,2,3,2,7,2,11,2,3,2,461,2,5,2,3,2,787,2,7,2,3,2,5,2,0] a204778727627 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778727773 : Nat.primeCounting 204778727773=Nat.primeCounting 204778727327+18 :=
  extend primeTable table_valid 204778727327 204778727677 204778727773 15 18 [2,3,2,11,2,263,2,3,2,17,2,23,2,3,2,419,2,5,2,3,2,7,2,0,2,3,2,5,2,67,2,3,2,1217,2,7,2,3,2,2833,2,163,2,3,2,73,2,5,2,3,2,47,2,29,2,3,2,5,2,0,2,3,2,7,2,71,2,3,2,11,2,0,2,3,2,3163,2,5,2,3,2,269,2,3109,2,3,2,5,2,199,2,3,2,1277,2,420899] a204778727677 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778727869 : Nat.primeCounting 204778727869=Nat.primeCounting 204778727327+22 :=
  extend primeTable table_valid 204778727327 204778727773 204778727869 18 22 [2,3,2,13,2,4759,2,3,2,7,2,5,2,3,2,17,2,11,2,3,2,5,2,7,2,3,2,19,2,13,2,3,2,37,2,167,2,3,2,11,2,5,2,3,2,0,2,0,2,3,2,5,2,23,2,3,2,0,2,8783,2,3,2,128939,2,7,2,3,2,3347,2,5,2,3,2,2287,2,1549,2,3,2,5,2,11,2,3,2,79669,2,0,2,3,2,7,2,73] a204778727773 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778727965 : Nat.primeCounting 204778727965=Nat.primeCounting 204778727327+27 :=
  extend primeTable table_valid 204778727327 204778727869 204778727965 22 27 [2,3,2,23,2,5,2,3,2,11,2,7,2,3,2,5,2,83,2,3,2,17,2,0,2,3,2,42569,2,53,2,3,2,0,2,5,2,3,2,7,2,0,2,3,2,5,2,47,2,3,2,29873,2,7,2,3,2,31,2,491,2,3,2,13,2,5,2,3,2,0,2,0,2,3,2,5,2,61,2,3,2,7,2,19,2,3,2,43,2,13,2,3,2,29,2,5] a204778727869 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778727977 : Nat.primeCounting 204778727977=Nat.primeCounting 204778727327+28 :=
  extend primeTable table_valid 204778727327 204778727965 204778727977 27 28 [2,3,2,1193,2,149,2,3,2,5,2,0] a204778727965 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778728073 : Nat.primeCounting 204778728073=Nat.primeCounting 204778727327+30 :=
  extend primeTable table_valid 204778727327 204778727977 204778728073 28 30 [2,3,2,109883,2,127,2,3,2,709,2,11,2,3,2,7,2,5,2,3,2,5431,2,139,2,3,2,5,2,7,2,3,2,11,2,197,2,3,2,137,2,0,2,3,2,0,2,5,2,3,2,19,2,653,2,3,2,5,2,13,2,3,2,59,2,41,2,3,2,193,2,7,2,3,2,83,2,5,2,3,2,101,2,17,2,3,2,5,2,19,2,3,2,28403,2,103] a204778727977 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778728127 : Nat.primeCounting 204778728127=Nat.primeCounting 204778727327+34 :=
  extend primeTable table_valid 204778727327 204778728073 204778728127 30 34 [2,3,2,7,2,29,2,3,2,0,2,5,2,3,2,13,2,7,2,3,2,5,2,0,2,3,2,1019,2,23,2,3,2,0,2,67,2,3,2,31,2,5,2,3,2,7,2,11,2,3,2,5,2,0] a204778728073 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778728223 : Nat.primeCounting 204778728223=Nat.primeCounting 204778727327+38 :=
  extend primeTable table_valid 204778727327 204778728127 204778728223 34 38 [2,3,2,345041,2,7,2,3,2,29,2,179,2,3,2,11,2,5,2,3,2,23,2,22013,2,3,2,5,2,13781,2,3,2,7,2,17,2,3,2,13,2,71,2,3,2,97,2,5,2,3,2,0,2,19,2,3,2,5,2,11,2,3,2,61,2,13,2,3,2,17,2,47,2,3,2,7,2,5,2,3,2,11,2,0,2,3,2,5,2,7,2,3,2,0,2,0] a204778728127 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778728319 : Nat.primeCounting 204778728319=Nat.primeCounting 204778727327+40 :=
  extend primeTable table_valid 204778727327 204778728223 204778728319 38 40 [2,3,2,88223,2,15739,2,3,2,0,2,5,2,3,2,659,2,23,2,3,2,5,2,33403,2,3,2,37,2,11,2,3,2,19,2,7,2,3,2,0,2,5,2,3,2,131,2,13,2,3,2,5,2,59,2,3,2,392437,2,173,2,3,2,7,2,41,2,3,2,47,2,5,2,3,2,17,2,7,2,3,2,5,2,73,2,3,2,29,2,61,2,3,2,563,2,11] a204778728223 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778728415 : Nat.primeCounting 204778728415=Nat.primeCounting 204778727327+43 :=
  extend primeTable table_valid 204778727327 204778728319 204778728415 40 43 [2,3,2,13,2,5,2,3,2,7,2,19463,2,3,2,5,2,107,2,3,2,11,2,7,2,3,2,241,2,13,2,3,2,1031,2,5,2,3,2,0,2,31,2,3,2,5,2,17,2,3,2,7,2,569,2,3,2,67,2,23,2,3,2,18301,2,5,2,3,2,0,2,773,2,3,2,5,2,57809,2,3,2,13,2,0,2,3,2,11,2,19,2,3,2,7,2,5] a204778728319 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778728511 : Nat.primeCounting 204778728511=Nat.primeCounting 204778727327+48 :=
  extend primeTable table_valid 204778727327 204778728415 204778728511 43 48 [2,3,2,1367,2,89,2,3,2,5,2,7,2,3,2,1009,2,193,2,3,2,79,2,0,2,3,2,0,2,5,2,3,2,4271,2,11,2,3,2,5,2,509,2,3,2,366889,2,101,2,3,2,0,2,7,2,3,2,11,2,5,2,3,2,13,2,47,2,3,2,5,2,257,2,3,2,127,2,0,2,3,2,7,2,52189,2,3,2,17,2,5,2,3,2,0,2,7] a204778728415 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778728577 : Nat.primeCounting 204778728577=Nat.primeCounting 204778727327+51 :=
  extend primeTable table_valid 204778727327 204778728511 204778728577 48 51 [2,3,2,5,2,11,2,3,2,0,2,19,2,3,2,6871,2,0,2,3,2,2851,2,5,2,3,2,7,2,7951,2,3,2,5,2,31,2,3,2,83,2,7,2,3,2,13,2,43,2,3,2,23,2,5,2,3,2,683,2,17,2,3,2,5,2,0] a204778728511 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778728673 : Nat.primeCounting 204778728673=Nat.primeCounting 204778727327+55 :=
  extend primeTable table_valid 204778727327 204778728577 204778728673 51 55 [2,3,2,7,2,11,2,3,2,0,2,0,2,3,2,6221,2,5,2,3,2,19,2,29,2,3,2,5,2,6037,2,3,2,0,2,115781,2,3,2,41,2,54539,2,3,2,7,2,5,2,3,2,173,2,59,2,3,2,5,2,7,2,3,2,53,2,5443,2,3,2,967,2,11,2,3,2,0,2,5,2,3,2,29,2,13,2,3,2,5,2,2731,2,3,2,11,2,17] a204778728577 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778728677 : Nat.primeCounting 204778728677=Nat.primeCounting 204778727327+56 :=
  extend primeTable table_valid 204778727327 204778728673 204778728677 55 56 [2,3,2,0] a204778728673 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778728773 : Nat.primeCounting 204778728773=Nat.primeCounting 204778727327+62 :=
  extend primeTable table_valid 204778727327 204778728677 204778728773 56 62 [2,7,2,3,2,75989,2,5,2,3,2,353,2,103,2,3,2,5,2,109,2,3,2,23,2,0,2,3,2,7,2,0,2,3,2,13,2,5,2,3,2,0,2,7,2,3,2,5,2,2633,2,3,2,43,2,31,2,3,2,11,2,13,2,3,2,0,2,5,2,3,2,7,2,19,2,3,2,5,2,44651,2,3,2,547,2,7,2,3,2,0,2,37,2,3,2,0] a204778728677 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778728869 : Nat.primeCounting 204778728869=Nat.primeCounting 204778727327+64 :=
  extend primeTable table_valid 204778727327 204778728773 204778728869 62 64 [2,5,2,3,2,67,2,11,2,3,2,5,2,2957,2,3,2,7,2,23,2,3,2,7411,2,365369,2,3,2,11,2,5,2,3,2,17,2,167,2,3,2,5,2,13,2,3,2,136093,2,0,2,3,2,19,2,241,2,3,2,7,2,5,2,3,2,23,2,4817,2,3,2,5,2,7,2,3,2,0,2,53,2,3,2,31,2,859,2,3,2,41,2,5,2,3,2,11] a204778728773 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778728965 : Nat.primeCounting 204778728965=Nat.primeCounting 204778727327+68 :=
  extend primeTable table_valid 204778727327 204778728869 204778728965 64 68 [2,0,2,3,2,5,2,17,2,3,2,443,2,83,2,3,2,0,2,7,2,3,2,827,2,5,2,3,2,35461,2,919,2,3,2,5,2,0,2,3,2,17,2,11,2,3,2,7,2,31,2,3,2,61,2,5,2,3,2,1451,2,7,2,3,2,5,2,297889,2,3,2,19,2,4093,2,3,2,13,2,29,2,3,2,0,2,5,2,3,2,7,2,199,2,3,2,5] a204778728869 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778729061 : Nat.primeCounting 204778729061=Nat.primeCounting 204778727327+72 :=
  extend primeTable table_valid 204778727327 204778728965 204778729061 68 72 [2,283,2,3,2,0,2,7,2,3,2,23,2,11,2,3,2,467,2,5,2,3,2,43,2,37,2,3,2,5,2,1013,2,3,2,7,2,0,2,3,2,29,2,6029,2,3,2,17,2,5,2,3,2,0,2,71,2,3,2,5,2,41,2,3,2,0,2,359,2,3,2,73,2,9349,2,3,2,7,2,5,2,3,2,83,2,13,2,3,2,5,2,7,2,3,2,161561] a204778728965 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778729157 : Nat.primeCounting 204778729157=Nat.primeCounting 204778727327+74 :=
  extend primeTable table_valid 204778727327 204778729061 204778729157 72 74 [2,1033,2,3,2,11,2,23,2,3,2,0,2,5,2,3,2,0,2,17,2,3,2,5,2,48119,2,3,2,6151,2,19,2,3,2,4481,2,7,2,3,2,13,2,5,2,3,2,41,2,11,2,3,2,5,2,877,2,3,2,613,2,29,2,3,2,7,2,13,2,3,2,11,2,5,2,3,2,37,2,7,2,3,2,5,2,357859,2,3,2,2311,2,227,2,3,2,271] a204778729061 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778729253 : Nat.primeCounting 204778729253=Nat.primeCounting 204778727327+77 :=
  extend primeTable table_valid 204778727327 204778729157 204778729253 74 77 [2,113,2,3,2,71,2,5,2,3,2,7,2,53,2,3,2,5,2,11,2,3,2,13,2,7,2,3,2,118831,2,0,2,3,2,107,2,5,2,3,2,11,2,33713,2,3,2,5,2,13,2,3,2,7,2,37,2,3,2,17,2,1171,2,3,2,1667,2,5,2,3,2,31,2,2677,2,3,2,5,2,0,2,3,2,195161,2,11,2,3,2,43,2,0,2,3,2,7] a204778729157 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778729349 : Nat.primeCounting 204778729349=Nat.primeCounting 204778727327+80 :=
  extend primeTable table_valid 204778727327 204778729253 204778729349 77 80 [2,5,2,3,2,13,2,251,2,3,2,5,2,7,2,3,2,101,2,41,2,3,2,53,2,338119,2,3,2,19,2,5,2,3,2,61,2,31,2,3,2,5,2,29,2,3,2,0,2,0,2,3,2,277,2,7,2,3,2,239,2,5,2,3,2,17,2,19,2,3,2,5,2,47,2,3,2,11,2,43,2,3,2,7,2,59,2,3,2,0,2,5,2,3,2,163] a204778729253 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a204778729427 : Nat.primeCounting 204778729427=Nat.primeCounting 204778727327+83 :=
  extend primeTable table_valid 204778727327 204778729349 204778729427 80 83 [2,7,2,3,2,5,2,0,2,3,2,37,2,13,2,3,2,0,2,157,2,3,2,269,2,5,2,3,2,7,2,83,2,3,2,5,2,17,2,3,2,23,2,7,2,3,2,11,2,601,2,3,2,433,2,5,2,3,2,3581,2,61,2,3,2,5,2,4157,2,3,2,7,2,1319,2,3,2,0] a204778729349 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a555157672397 : Nat.primeCounting 555157672397=Nat.primeCounting 555157672301+4 :=
  extend primeTable table_valid 555157672301 555157672301 555157672397 0 4 [2,13,2,3,2,7,2,0,2,3,2,167,2,5,2,3,2,29,2,7,2,3,2,5,2,107,2,3,2,0,2,11,2,3,2,131,2,17,2,3,2,47,2,5,2,3,2,7,2,659,2,3,2,5,2,0,2,3,2,787,2,7,2,3,2,0,2,23,2,3,2,17,2,5,2,3,2,761,2,13,2,3,2,5,2,349,2,3,2,7,2,2593,2,3,2,19] a555157672301 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a555157672493 : Nat.primeCounting 555157672493=Nat.primeCounting 555157672301+10 :=
  extend primeTable table_valid 555157672301 555157672397 555157672493 4 10 [2,11,2,3,2,31,2,5,2,3,2,263119,2,79,2,3,2,5,2,0,2,3,2,11,2,0,2,3,2,151,2,37,2,3,2,7,2,5,2,3,2,0,2,17,2,3,2,5,2,7,2,3,2,173,2,0,2,3,2,9551,2,13,2,3,2,0,2,5,2,3,2,179,2,277,2,3,2,5,2,0,2,3,2,98711,2,313331,2,3,2,11,2,7,2,3,2,29] a555157672397 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a555157672589 : Nat.primeCounting 555157672589=Nat.primeCounting 555157672301+11 :=
  extend primeTable table_valid 555157672301 555157672493 555157672589 10 11 [2,5,2,3,2,127979,2,577,2,3,2,5,2,23,2,3,2,13,2,89567,2,3,2,7,2,101,2,3,2,46439,2,5,2,3,2,997,2,7,2,3,2,5,2,13,2,3,2,107,2,17,2,3,2,0,2,19,2,3,2,11,2,5,2,3,2,7,2,197891,2,3,2,5,2,157,2,3,2,4561,2,7,2,3,2,17,2,71,2,3,2,8147,2,5,2,3,2,13] a555157672493 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a555157672685 : Nat.primeCounting 555157672685=Nat.primeCounting 555157672301+15 :=
  extend primeTable table_valid 555157672301 555157672589 555157672685 11 15 [2,647,2,3,2,5,2,11,2,3,2,7,2,64153,2,3,2,43,2,29,2,3,2,109,2,5,2,3,2,11,2,743,2,3,2,5,2,0,2,3,2,2837,2,61,2,3,2,0,2,127,2,3,2,7,2,5,2,3,2,139,2,31,2,3,2,5,2,7,2,3,2,59,2,11,2,3,2,13,2,0,2,3,2,0,2,5,2,3,2,17,2,41,2,3,2,5] a555157672589 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a555157672717 : Nat.primeCounting 555157672717=Nat.primeCounting 555157672301+18 :=
  extend primeTable table_valid 555157672301 555157672685 555157672717 15 18 [2,0,2,3,2,23,2,13,2,3,2,83,2,7,2,3,2,0,2,5,2,3,2,4159,2,1657,2,3,2,5,2,0] a555157672685 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a555157672813 : Nat.primeCounting 555157672813=Nat.primeCounting 555157672301+21 :=
  extend primeTable table_valid 555157672301 555157672717 555157672813 18 21 [2,3,2,71,2,0,2,3,2,7,2,11,2,3,2,599,2,5,2,3,2,19,2,7,2,3,2,5,2,17,2,3,2,11,2,71329,2,3,2,0,2,163,2,3,2,41,2,5,2,3,2,7,2,13,2,3,2,5,2,19,2,3,2,17,2,7,2,3,2,17707,2,239,2,3,2,0,2,5,2,3,2,37,2,2293,2,3,2,5,2,251,2,3,2,7,2,47] a555157672717 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a555157672909 : Nat.primeCounting 555157672909=Nat.primeCounting 555157672301+23 :=
  extend primeTable table_valid 555157672301 555157672813 555157672909 21 23 [2,3,2,11,2,137,2,3,2,13,2,5,2,3,2,23,2,109,2,3,2,5,2,31,2,3,2,29,2,0,2,3,2,79979,2,13,2,3,2,7,2,5,2,3,2,257,2,11,2,3,2,5,2,7,2,3,2,1213,2,37,2,3,2,61,2,823,2,3,2,11,2,5,2,3,2,907,2,19,2,3,2,5,2,59,2,3,2,13,2,0,2,3,2,47,2,7] a555157672813 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a555157673003 : Nat.primeCounting 555157673003=Nat.primeCounting 555157672301+26 :=
  extend primeTable table_valid 555157672301 555157672909 555157673003 23 26 [2,3,2,18233,2,5,2,3,2,461,2,23,2,3,2,5,2,11,2,3,2,70237,2,641,2,3,2,7,2,67,2,3,2,0,2,5,2,3,2,11,2,7,2,3,2,5,2,29,2,3,2,31,2,97,2,3,2,19,2,107,2,3,2,18379,2,5,2,3,2,7,2,167,2,3,2,5,2,83591,2,3,2,541,2,7,2,3,2,0,2,61,2,3,2,0] a555157672909 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a555157673099 : Nat.primeCounting 555157673099=Nat.primeCounting 555157672301+30 :=
  extend primeTable table_valid 555157672301 555157673003 555157673099 26 30 [2,5,2,3,2,41,2,193,2,3,2,5,2,648133,2,3,2,7,2,31,2,3,2,149,2,83,2,3,2,0,2,5,2,3,2,64601,2,0,2,3,2,5,2,727,2,3,2,263,2,17,2,3,2,13,2,11,2,3,2,7,2,5,2,3,2,0,2,390739,2,3,2,5,2,7,2,3,2,11,2,13,2,3,2,17,2,256579,2,3,2,137,2,5,2,3,2,0] a555157673003 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a555157673159 : Nat.primeCounting 555157673159=Nat.primeCounting 555157672301+34 :=
  extend primeTable table_valid 555157672301 555157673099 555157673159 30 34 [2,11821,2,3,2,5,2,1319,2,3,2,661,2,0,2,3,2,542873,2,7,2,3,2,43,2,5,2,3,2,373,2,29,2,3,2,5,2,0,2,3,2,0,2,173,2,3,2,7,2,199,2,3,2,283,2,5,2,3,2,0] a555157673099 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a555157673237 : Nat.primeCounting 555157673237=Nat.primeCounting 555157672301+36 :=
  extend primeTable table_valid 555157672301 555157673159 555157673237 34 36 [2,7,2,3,2,5,2,457,2,3,2,1021,2,41,2,3,2,643,2,46073,2,3,2,107,2,5,2,3,2,7,2,11,2,3,2,5,2,23,2,3,2,79,2,7,2,3,2,67,2,31,2,3,2,11,2,5,2,3,2,113,2,1453,2,3,2,5,2,0,2,3,2,7,2,19,2,3,2,0] a555157673159 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a555157673263 : Nat.primeCounting 555157673263=Nat.primeCounting 555157672301+37 :=
  extend primeTable table_valid 555157672301 555157673237 555157673263 36 37 [2,13,2,3,2,23,2,5,2,3,2,2549,2,59,2,3,2,5,2,11,2,3,2,3659,2,0] a555157673237 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009835179 : Nat.primeCounting 11092009835179=Nat.primeCounting 11092009835083+4 :=
  extend primeTable table_valid 11092009835083 11092009835083 11092009835179 0 4 [2,3,2,67391,2,37,2,3,2,11,2,5,2,3,2,19,2,13,2,3,2,5,2,17,2,3,2,73,2,127,2,3,2,23,2,0,2,3,2,7,2,5,2,3,2,97,2,0,2,3,2,5,2,7,2,3,2,17,2,137,2,3,2,0,2,3793,2,3,2,13,2,5,2,3,2,11,2,53,2,3,2,5,2,5737,2,3,2,43,2,47,2,3,2,0,2,7] a11092009835083 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009835275 : Nat.primeCounting 11092009835275=Nat.primeCounting 11092009835083+8 :=
  extend primeTable table_valid 11092009835083 11092009835179 11092009835275 4 8 [2,3,2,827,2,5,2,3,2,109,2,0,2,3,2,5,2,3037,2,3,2,811199,2,11,2,3,2,7,2,17,2,3,2,19,2,5,2,3,2,0,2,7,2,3,2,5,2,61,2,3,2,13,2,0,2,3,2,37,2,313,2,3,2,17,2,5,2,3,2,7,2,19,2,3,2,5,2,13,2,3,2,0,2,7,2,3,2,47,2,11,2,3,2,8069,2,5] a11092009835179 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009835371 : Nat.primeCounting 11092009835371=Nat.primeCounting 11092009835083+12 :=
  extend primeTable table_valid 11092009835083 11092009835275 11092009835371 8 12 [2,3,2,4289,2,0,2,3,2,5,2,887759,2,3,2,7,2,191,2,3,2,1061,2,0,2,3,2,887,2,5,2,3,2,13,2,17,2,3,2,5,2,0,2,3,2,149,2,97,2,3,2,19,2,8501,2,3,2,7,2,5,2,3,2,1291,2,218761,2,3,2,5,2,7,2,3,2,139,2,1187,2,3,2,11,2,29,2,3,2,0,2,5,2,3,2,71,2,3671] a11092009835275 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009835467 : Nat.primeCounting 11092009835467=Nat.primeCounting 11092009835083+16 :=
  extend primeTable table_valid 11092009835083 11092009835371 11092009835467 12 16 [2,3,2,5,2,89,2,3,2,58573,2,0,2,3,2,13,2,7,2,3,2,23,2,5,2,3,2,673,2,11,2,3,2,5,2,109,2,3,2,0,2,13,2,3,2,7,2,947,2,3,2,11,2,5,2,3,2,43,2,7,2,3,2,5,2,223,2,3,2,19,2,0,2,3,2,17,2,1058677,2,3,2,0,2,5,2,3,2,7,2,7829,2,3,2,5,2,11] a11092009835371 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009835563 : Nat.primeCounting 11092009835563=Nat.primeCounting 11092009835083+19 :=
  extend primeTable table_valid 11092009835083 11092009835467 11092009835563 16 19 [2,3,2,61,2,7,2,3,2,59,2,19,2,3,2,7333,2,5,2,3,2,11,2,13,2,3,2,5,2,31,2,3,2,7,2,726469,2,3,2,29927,2,23279,2,3,2,0,2,5,2,3,2,0,2,194899,2,3,2,5,2,0,2,3,2,23,2,11,2,3,2,41,2,277,2,3,2,7,2,5,2,3,2,17,2,7621,2,3,2,5,2,7,2,3,2,107,2,151121] a11092009835467 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009835659 : Nat.primeCounting 11092009835659=Nat.primeCounting 11092009835083+23 :=
  extend primeTable table_valid 11092009835083 11092009835563 11092009835659 19 23 [2,3,2,0,2,13,2,3,2,14621,2,5,2,3,2,0,2,911,2,3,2,5,2,563,2,3,2,29,2,19,2,3,2,1553,2,7,2,3,2,0,2,5,2,3,2,46687,2,0,2,3,2,5,2,17,2,3,2,11,2,23,2,3,2,7,2,139,2,3,2,20233,2,5,2,3,2,485063,2,7,2,3,2,5,2,13,2,3,2,17,2,71,2,3,2,643,2,1721] a11092009835563 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009835755 : Nat.primeCounting 11092009835755=Nat.primeCounting 11092009835083+27 :=
  extend primeTable table_valid 11092009835083 11092009835659 11092009835755 23 27 [2,3,2,67453,2,5,2,3,2,7,2,0,2,3,2,5,2,83,2,3,2,37,2,7,2,3,2,11,2,0,2,3,2,0,2,5,2,3,2,13,2,41,2,3,2,5,2,19,2,3,2,7,2,59,2,3,2,131,2,17,2,3,2,0,2,5,2,3,2,193,2,11,2,3,2,5,2,47,2,3,2,661,2,103,2,3,2,23567,2,577,2,3,2,7,2,5] a11092009835659 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009835779 : Nat.primeCounting 11092009835779=Nat.primeCounting 11092009835083+30 :=
  extend primeTable table_valid 11092009835083 11092009835755 11092009835779 27 30 [2,3,2,0,2,23,2,3,2,5,2,7,2,3,2,0,2,43,2,3,2,13,2,0] a11092009835755 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009835875 : Nat.primeCounting 11092009835875=Nat.primeCounting 11092009835083+33 :=
  extend primeTable table_valid 11092009835083 11092009835779 11092009835875 30 33 [2,3,2,19,2,5,2,3,2,157,2,11003,2,3,2,5,2,11,2,3,2,0,2,13,2,3,2,23,2,7,2,3,2,114319,2,5,2,3,2,11,2,17,2,3,2,5,2,0,2,3,2,47,2,641,2,3,2,7,2,0,2,3,2,83,2,5,2,3,2,6221,2,7,2,3,2,5,2,1019,2,3,2,3727,2,11,2,3,2,9587,2,31,2,3,2,851131,2,5] a11092009835779 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009835971 : Nat.primeCounting 11092009835971=Nat.primeCounting 11092009835083+35 :=
  extend primeTable table_valid 11092009835083 11092009835875 11092009835971 33 35 [2,3,2,7,2,13,2,3,2,5,2,10111,2,3,2,431,2,7,2,3,2,19,2,23,2,3,2,37,2,5,2,3,2,2897,2,89,2,3,2,5,2,149,2,3,2,7,2,17,2,3,2,113,2,11,2,3,2,13,2,5,2,3,2,29,2,0,2,3,2,5,2,41,2,3,2,11,2,2503,2,3,2,17,2,13,2,3,2,7,2,5,2,3,2,5953,2,0] a11092009835875 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009836067 : Nat.primeCounting 11092009836067=Nat.primeCounting 11092009835083+41 :=
  extend primeTable table_valid 11092009835083 11092009835971 11092009836067 35 41 [2,3,2,5,2,7,2,3,2,0,2,0,2,3,2,73,2,107,2,3,2,31,2,5,2,3,2,3327773,2,1367,2,3,2,5,2,0,2,3,2,13,2,977,2,3,2,11,2,7,2,3,2,919,2,5,2,3,2,41,2,43,2,3,2,5,2,13,2,3,2,0,2,0,2,3,2,7,2,19,2,3,2,0,2,5,2,3,2,17,2,7,2,3,2,5,2,59] a11092009835971 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009836163 : Nat.primeCounting 11092009836163=Nat.primeCounting 11092009835083+46 :=
  extend primeTable table_valid 11092009835083 11092009836067 11092009836163 41 46 [2,3,2,67,2,2687,2,3,2,65183,2,71,2,3,2,11,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,0,2,7,2,3,2,523,2,57173,2,3,2,29,2,5,2,3,2,181,2,79,2,3,2,5,2,11,2,3,2,7,2,73,2,3,2,163,2,833057,2,3,2,6113,2,5,2,3,2,11,2,0,2,3,2,5,2,0,2,3,2,17,2,19] a11092009836067 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009836259 : Nat.primeCounting 11092009836259=Nat.primeCounting 11092009835083+51 :=
  extend primeTable table_valid 11092009835083 11092009836163 11092009836259 46 51 [2,3,2,13,2,0,2,3,2,7,2,5,2,3,2,31,2,92761,2,3,2,5,2,7,2,3,2,0,2,11,2,3,2,62929,2,37,2,3,2,43,2,5,2,3,2,263,2,0,2,3,2,5,2,1129,2,3,2,23,2,3307307,2,3,2,0,2,7,2,3,2,151,2,5,2,3,2,19,2,31,2,3,2,5,2,0,2,3,2,55823,2,281,2,3,2,7,2,11] a11092009836163 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009836355 : Nat.primeCounting 11092009836355=Nat.primeCounting 11092009835083+53 :=
  extend primeTable table_valid 11092009835083 11092009836259 11092009836355 51 53 [2,3,2,17,2,5,2,3,2,1213,2,7,2,3,2,5,2,19,2,3,2,11,2,239,2,3,2,29,2,43,2,3,2,97,2,5,2,3,2,7,2,47,2,3,2,5,2,1931,2,3,2,1249,2,7,2,3,2,0,2,317,2,3,2,13,2,5,2,3,2,223,2,17,2,3,2,5,2,291349,2,3,2,7,2,0,2,3,2,11,2,13,2,3,2,19,2,5] a11092009836259 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009836451 : Nat.primeCounting 11092009836451=Nat.primeCounting 11092009835083+58 :=
  extend primeTable table_valid 11092009835083 11092009836355 11092009836451 53 58 [2,3,2,23,2,103,2,3,2,5,2,211,2,3,2,0,2,24923,2,3,2,0,2,113,2,3,2,7,2,5,2,3,2,0,2,11,2,3,2,5,2,7,2,3,2,13,2,29,2,3,2,109363,2,0,2,3,2,11,2,5,2,3,2,607,2,37,2,3,2,5,2,13,2,3,2,0,2,17,2,3,2,79,2,7,2,3,2,344807,2,5,2,3,2,749843,2,23] a11092009836355 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009836547 : Nat.primeCounting 11092009836547=Nat.primeCounting 11092009835083+60 :=
  extend primeTable table_valid 11092009835083 11092009836451 11092009836547 58 60 [2,3,2,5,2,11,2,3,2,29,2,139,2,3,2,7,2,101,2,3,2,67,2,5,2,3,2,11,2,7,2,3,2,5,2,97,2,3,2,313,2,9479,2,3,2,23,2,251,2,3,2,131,2,5,2,3,2,7,2,787,2,3,2,5,2,3313,2,3,2,41,2,7,2,3,2,0,2,404941,2,3,2,229,2,5,2,3,2,53,2,0,2,3,2,5,2,43] a11092009836451 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009836643 : Nat.primeCounting 11092009836643=Nat.primeCounting 11092009835083+61 :=
  extend primeTable table_valid 11092009835083 11092009836547 11092009836643 60 61 [2,3,2,7,2,467,2,3,2,13,2,10099,2,3,2,463,2,5,2,3,2,17,2,73,2,3,2,5,2,29,2,3,2,19,2,13,2,3,2,290183,2,11,2,3,2,7,2,5,2,3,2,353,2,4481,2,3,2,5,2,7,2,3,2,11,2,31,2,3,2,311153,2,19,2,3,2,89,2,5,2,3,2,743,2,107,2,3,2,5,2,17,2,3,2,0,2,37] a11092009836547 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009836739 : Nat.primeCounting 11092009836739=Nat.primeCounting 11092009835083+65 :=
  extend primeTable table_valid 11092009835083 11092009836643 11092009836739 61 65 [2,3,2,71,2,7,2,3,2,2089,2,5,2,3,2,269,2,13,2,3,2,5,2,0,2,3,2,17,2,83,2,3,2,7,2,0,2,3,2,1009,2,5,2,3,2,0,2,7,2,3,2,5,2,443567,2,3,2,233267,2,0,2,3,2,307,2,1667,2,3,2,13,2,5,2,3,2,7,2,11,2,3,2,5,2,23,2,3,2,157,2,7,2,3,2,31,2,13] a11092009836643 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009836835 : Nat.primeCounting 11092009836835=Nat.primeCounting 11092009835083+69 :=
  extend primeTable table_valid 11092009835083 11092009836739 11092009836835 65 69 [2,3,2,11,2,5,2,3,2,0,2,29,2,3,2,5,2,25169,2,3,2,7,2,2129,2,3,2,41,2,0,2,3,2,17,2,5,2,3,2,179,2,97157,2,3,2,5,2,11,2,3,2,13,2,0,2,3,2,1399,2,31,2,3,2,7,2,5,2,3,2,11,2,149,2,3,2,5,2,7,2,3,2,191,2,17909,2,3,2,0,2,213449,2,3,2,2777,2,5] a11092009836739 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009836931 : Nat.primeCounting 11092009836931=Nat.primeCounting 11092009835083+72 :=
  extend primeTable table_valid 11092009835083 11092009836835 11092009836931 69 72 [2,3,2,83,2,17,2,3,2,5,2,19,2,3,2,18047,2,11,2,3,2,53,2,7,2,3,2,73,2,5,2,3,2,13,2,3463,2,3,2,5,2,1913,2,3,2,173,2,0,2,3,2,7,2,233,2,3,2,59,2,5,2,3,2,0,2,7,2,3,2,5,2,349,2,3,2,23,2,1723,2,3,2,0,2,11,2,3,2,19,2,5,2,3,2,7,2,41] a11092009836835 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009837027 : Nat.primeCounting 11092009837027=Nat.primeCounting 11092009835083+74 :=
  extend primeTable table_valid 11092009835083 11092009836931 11092009837027 72 74 [2,3,2,5,2,0,2,3,2,11,2,7,2,3,2,13,2,2191723,2,3,2,317,2,5,2,3,2,47,2,19,2,3,2,5,2,10103,2,3,2,7,2,13,2,3,2,17,2,89,2,3,2,29,2,5,2,3,2,710023,2,229,2,3,2,5,2,6719,2,3,2,251,2,23,2,3,2,11,2,67,2,3,2,7,2,5,2,3,2,139,2,0,2,3,2,5,2,7] a11092009836931 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009837123 : Nat.primeCounting 11092009837123=Nat.primeCounting 11092009835083+80 :=
  extend primeTable table_valid 11092009835083 11092009837027 11092009837123 74 80 [2,3,2,0,2,4177,2,3,2,19,2,683,2,3,2,0,2,5,2,3,2,23,2,11,2,3,2,5,2,61,2,3,2,137,2,43,2,3,2,0,2,7,2,3,2,11,2,5,2,3,2,17,2,0,2,3,2,5,2,37,2,3,2,0,2,0,2,3,2,7,2,29,2,3,2,13,2,5,2,3,2,31,2,7,2,3,2,5,2,11,2,3,2,13417,2,4969] a11092009837027 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009837219 : Nat.primeCounting 11092009837219=Nat.primeCounting 11092009835083+84 :=
  extend primeTable table_valid 11092009835083 11092009837123 11092009837219 80 84 [2,3,2,0,2,13,2,3,2,11587,2,5,2,3,2,7,2,23,2,3,2,5,2,17,2,3,2,19,2,7,2,3,2,29,2,6571,2,3,2,419,2,5,2,3,2,0,2,31,2,3,2,5,2,41,2,3,2,7,2,11,2,3,2,23,2,19,2,3,2,227,2,5,2,3,2,60647,2,277,2,3,2,5,2,13,2,3,2,197,2,0,2,3,2,1420999,2,0] a11092009837123 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009837229 : Nat.primeCounting 11092009837229=Nat.primeCounting 11092009835083+85 :=
  extend primeTable table_valid 11092009835083 11092009837219 11092009837229 84 85 [2,3,2,7,2,5,2,3,2,0] a11092009837219 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009837325 : Nat.primeCounting 11092009837325=Nat.primeCounting 11092009835083+88 :=
  extend primeTable table_valid 11092009835083 11092009837229 11092009837325 85 88 [2,205603,2,3,2,5,2,7,2,3,2,47,2,0,2,3,2,59,2,11,2,3,2,19739,2,5,2,3,2,13,2,263,2,3,2,5,2,0,2,3,2,11,2,29,2,3,2,67,2,7,2,3,2,17,2,5,2,3,2,131,2,0,2,3,2,5,2,139,2,3,2,61,2,19,2,3,2,7,2,37,2,3,2,947,2,5,2,3,2,839,2,7,2,3,2,5] a11092009837229 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009837421 : Nat.primeCounting 11092009837421=Nat.primeCounting 11092009835083+92 :=
  extend primeTable table_valid 11092009835083 11092009837325 11092009837421 88 92 [2,0,2,3,2,29,2,0,2,3,2,11,2,3299,2,3,2,0,2,5,2,3,2,7,2,17,2,3,2,5,2,31,2,3,2,167,2,7,2,3,2,7019,2,109,2,3,2,1109,2,5,2,3,2,19,2,11,2,3,2,5,2,53,2,3,2,7,2,6491,2,3,2,15787,2,127,2,3,2,11,2,5,2,3,2,0,2,67,2,3,2,5,2,19,2,3,2,757] a11092009837325 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009837517 : Nat.primeCounting 11092009837517=Nat.primeCounting 11092009835083+94 :=
  extend primeTable table_valid 11092009835083 11092009837421 11092009837517 92 94 [2,41,2,3,2,14341,2,47,2,3,2,7,2,5,2,3,2,983,2,13,2,3,2,5,2,7,2,3,2,0,2,17,2,3,2,37,2,0,2,3,2,23,2,5,2,3,2,11,2,1737317,2,3,2,5,2,1321,2,3,2,31,2,59,2,3,2,17,2,7,2,3,2,13,2,5,2,3,2,71,2,268823,2,3,2,5,2,2579,2,3,2,2539,2,11,2,3,2,7] a11092009837421 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009837577 : Nat.primeCounting 11092009837577=Nat.primeCounting 11092009835083+98 :=
  extend primeTable table_valid 11092009835083 11092009837517 11092009837577 94 98 [2,13,2,3,2,47,2,5,2,3,2,0,2,7,2,3,2,5,2,1021,2,3,2,0,2,31,2,3,2,811,2,165667,2,3,2,6389,2,5,2,3,2,7,2,0,2,3,2,5,2,181,2,3,2,13,2,7,2,3,2,0] a11092009837517 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009837673 : Nat.primeCounting 11092009837673=Nat.primeCounting 11092009835083+100 :=
  extend primeTable table_valid 11092009835083 11092009837577 11092009837673 98 100 [2,11,2,3,2,1619,2,5,2,3,2,17,2,823,2,3,2,5,2,13,2,3,2,7,2,0,2,3,2,19,2,137,2,3,2,401,2,5,2,3,2,12541,2,29,2,3,2,5,2,30391,2,3,2,3457,2,211,2,3,2,0,2,1013,2,3,2,7,2,5,2,3,2,13,2,97,2,3,2,5,2,7,2,3,2,2179,2,948139,2,3,2,11,2,41,2,3,2,157] a11092009837577 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009837769 : Nat.primeCounting 11092009837769=Nat.primeCounting 11092009835083+103 :=
  extend primeTable table_valid 11092009835083 11092009837673 11092009837769 100 103 [2,5,2,3,2,29,2,101,2,3,2,5,2,461,2,3,2,17,2,23,2,3,2,199,2,7,2,3,2,0,2,5,2,3,2,824951,2,11,2,3,2,5,2,239,2,3,2,19,2,3583,2,3,2,7,2,31,2,3,2,11,2,5,2,3,2,23,2,7,2,3,2,5,2,0,2,3,2,41,2,13,2,3,2,503,2,17,2,3,2,0,2,5,2,3,2,7] a11092009837673 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009837865 : Nat.primeCounting 11092009837865=Nat.primeCounting 11092009835083+107 :=
  extend primeTable table_valid 11092009835083 11092009837769 11092009837865 103 107 [2,53411,2,3,2,5,2,11,2,3,2,0,2,7,2,3,2,263,2,61,2,3,2,17,2,5,2,3,2,11,2,3343,2,3,2,5,2,0,2,3,2,7,2,67,2,3,2,89669,2,617,2,3,2,2819,2,5,2,3,2,751,2,13,2,3,2,5,2,43,2,3,2,301219,2,11,2,3,2,0,2,0,2,3,2,7,2,5,2,3,2,79,2,17,2,3,2,5] a11092009837769 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009837961 : Nat.primeCounting 11092009837961=Nat.primeCounting 11092009835083+110 :=
  extend primeTable table_valid 11092009835083 11092009837865 11092009837961 107 110 [2,7,2,3,2,271,2,19,2,3,2,23,2,64303,2,3,2,13,2,5,2,3,2,115613,2,491,2,3,2,5,2,54631,2,3,2,37,2,128159,2,3,2,127,2,7,2,3,2,0,2,5,2,3,2,173,2,1291,2,3,2,5,2,0,2,3,2,11,2,601819,2,3,2,7,2,281,2,3,2,38371,2,5,2,3,2,19,2,7,2,3,2,5,2,0,2,3,2,13] a11092009837865 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009838057 : Nat.primeCounting 11092009838057=Nat.primeCounting 11092009835083+114 :=
  extend primeTable table_valid 11092009835083 11092009837961 11092009838057 110 114 [2,17,2,3,2,191,2,23,2,3,2,0,2,5,2,3,2,7,2,479,2,3,2,5,2,13,2,3,2,0,2,7,2,3,2,11,2,197,2,3,2,149,2,5,2,3,2,43,2,353,2,3,2,5,2,79,2,3,2,7,2,53,2,3,2,29,2,167,2,3,2,61,2,5,2,3,2,13,2,11,2,3,2,5,2,89,2,3,2,0,2,0,2,3,2,577] a11092009837961 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009838153 : Nat.primeCounting 11092009838153=Nat.primeCounting 11092009835083+117 :=
  extend primeTable table_valid 11092009835083 11092009838057 11092009838153 114 117 [2,1559,2,3,2,7,2,5,2,3,2,16139,2,23371,2,3,2,5,2,7,2,3,2,67,2,0,2,3,2,47,2,0,2,3,2,163,2,5,2,3,2,17,2,19,2,3,2,5,2,11,2,3,2,0,2,223,2,3,2,13,2,7,2,3,2,37,2,5,2,3,2,11,2,139,2,3,2,5,2,28123,2,3,2,2381,2,13,2,3,2,7,2,991,2,3,2,23] a11092009838057 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009838249 : Nat.primeCounting 11092009838249=Nat.primeCounting 11092009835083+121 :=
  extend primeTable table_valid 11092009835083 11092009838153 11092009838249 117 121 [2,5,2,3,2,15233,2,7,2,3,2,5,2,17,2,3,2,0,2,11,2,3,2,19,2,711563,2,3,2,0,2,5,2,3,2,7,2,59,2,3,2,5,2,37,2,3,2,17,2,7,2,3,2,158761,2,71,2,3,2,0,2,5,2,3,2,6637,2,13,2,3,2,5,2,3169,2,3,2,7,2,97,2,3,2,0,2,11,2,3,2,41,2,5,2,3,2,1949] a11092009838153 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009838345 : Nat.primeCounting 11092009838345=Nat.primeCounting 11092009835083+127 :=
  extend primeTable table_valid 11092009835083 11092009838249 11092009838345 121 127 [2,0,2,3,2,5,2,397,2,3,2,11,2,439,2,3,2,43,2,17,2,3,2,7,2,5,2,3,2,0,2,0,2,3,2,5,2,7,2,3,2,19,2,2273,2,3,2,0,2,13,2,3,2,17,2,5,2,3,2,59,2,1741,2,3,2,5,2,29,2,3,2,0,2,73,2,3,2,11,2,7,2,3,2,79,2,5,2,3,2,0,2,53,2,3,2,5] a11092009838249 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009838389 : Nat.primeCounting 11092009838389=Nat.primeCounting 11092009835083+129 :=
  extend primeTable table_valid 11092009835083 11092009838345 11092009838389 127 129 [2,151,2,3,2,13,2,43,2,3,2,7,2,152657,2,3,2,167,2,5,2,3,2,47,2,7,2,3,2,5,2,13,2,3,2,0,2,23,2,3,2,195883,2,0] a11092009838345 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009838485 : Nat.primeCounting 11092009838485=Nat.primeCounting 11092009835083+132 :=
  extend primeTable table_valid 11092009835083 11092009838389 11092009838485 129 132 [2,3,2,11,2,5,2,3,2,7,2,389,2,3,2,5,2,41,2,3,2,31,2,7,2,3,2,101977,2,37,2,3,2,0,2,5,2,3,2,13,2,137,2,3,2,5,2,11,2,3,2,7,2,19,2,3,2,53,2,241,2,3,2,1924487,2,5,2,3,2,11,2,3181,2,3,2,5,2,23599,2,3,2,0,2,17,2,3,2,211,2,0,2,3,2,7,2,5] a11092009838389 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009838581 : Nat.primeCounting 11092009838581=Nat.primeCounting 11092009835083+135 :=
  extend primeTable table_valid 11092009835083 11092009838485 11092009838581 132 135 [2,3,2,41,2,29,2,3,2,5,2,7,2,3,2,281,2,11,2,3,2,13,2,0,2,3,2,0,2,5,2,3,2,19,2,23,2,3,2,5,2,181871,2,3,2,12251,2,13,2,3,2,15649,2,7,2,3,2,21227,2,5,2,3,2,29,2,47057,2,3,2,5,2,19,2,3,2,1987,2,1433,2,3,2,7,2,11,2,3,2,881,2,5,2,3,2,0,2,7] a11092009838485 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009838677 : Nat.primeCounting 11092009838677=Nat.primeCounting 11092009835083+137 :=
  extend primeTable table_valid 11092009835083 11092009838581 11092009838677 135 137 [2,3,2,5,2,3917,2,3,2,11,2,859,2,3,2,31,2,131,2,3,2,0,2,5,2,3,2,7,2,13,2,3,2,5,2,67,2,3,2,97,2,7,2,3,2,103,2,3011,2,3,2,19,2,5,2,3,2,113,2,37,2,3,2,5,2,0,2,3,2,7,2,41,2,3,2,11,2,23,2,3,2,13,2,5,2,3,2,127,2,19,2,3,2,5,2,17] a11092009838581 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009838737 : Nat.primeCounting 11092009838737=Nat.primeCounting 11092009835083+140 :=
  extend primeTable table_valid 11092009835083 11092009838677 11092009838737 137 140 [2,3,2,3557,2,17333,2,3,2,139,2,13,2,3,2,7,2,5,2,3,2,421,2,11,2,3,2,5,2,7,2,3,2,17,2,0,2,3,2,353,2,0,2,3,2,11,2,5,2,3,2,1168397,2,191,2,3,2,5,2,0] a11092009838677 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009838833 : Nat.primeCounting 11092009838833=Nat.primeCounting 11092009835083+141 :=
  extend primeTable table_valid 11092009835083 11092009838737 11092009838833 140 141 [2,3,2,13,2,211501,2,3,2,19,2,7,2,3,2,233,2,5,2,3,2,89,2,73,2,3,2,5,2,11,2,3,2,107,2,355841,2,3,2,7,2,17,2,3,2,31,2,5,2,3,2,11,2,7,2,3,2,5,2,23,2,3,2,0,2,4273,2,3,2,79,2,1249,2,3,2,17,2,5,2,3,2,7,2,41243,2,3,2,5,2,27653,2,3,2,83,2,7] a11092009838737 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009838929 : Nat.primeCounting 11092009838929=Nat.primeCounting 11092009835083+144 :=
  extend primeTable table_valid 11092009835083 11092009838833 11092009838929 141 144 [2,3,2,0,2,29,2,3,2,23,2,5,2,3,2,13463,2,887,2,3,2,5,2,218453,2,3,2,7,2,37,2,3,2,0,2,43,2,3,2,491,2,5,2,3,2,0,2,17,2,3,2,5,2,61,2,3,2,199,2,101,2,3,2,13,2,11,2,3,2,7,2,5,2,3,2,647,2,9397,2,3,2,5,2,7,2,3,2,11,2,13,2,3,2,179,2,157] a11092009838833 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009839025 : Nat.primeCounting 11092009839025=Nat.primeCounting 11092009835083+149 :=
  extend primeTable table_valid 11092009835083 11092009838929 11092009839025 144 149 [2,3,2,47,2,5,2,3,2,479,2,0,2,3,2,5,2,829,2,3,2,151,2,0,2,3,2,173,2,7,2,3,2,547,2,5,2,3,2,31,2,0,2,3,2,5,2,53,2,3,2,23,2,17,2,3,2,7,2,0,2,3,2,601,2,5,2,3,2,0,2,7,2,3,2,5,2,907,2,3,2,37,2,19,2,3,2,17,2,67,2,3,2,2027,2,5] a11092009838929 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009839121 : Nat.primeCounting 11092009839121=Nat.primeCounting 11092009835083+151 :=
  extend primeTable table_valid 11092009835083 11092009839025 11092009839121 149 151 [2,3,2,7,2,11,2,3,2,5,2,1051,2,3,2,43,2,7,2,3,2,0,2,5387,2,3,2,11,2,5,2,3,2,1861,2,71,2,3,2,5,2,183763,2,3,2,7,2,23,2,3,2,691,2,13,2,3,2,53,2,5,2,3,2,19,2,113,2,3,2,5,2,11,2,3,2,1721,2,3907,2,3,2,947963,2,0,2,3,2,7,2,5,2,3,2,11,2,47] a11092009839025 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009839217 : Nat.primeCounting 11092009839217=Nat.primeCounting 11092009835083+152 :=
  extend primeTable table_valid 11092009835083 11092009839121 11092009839217 151 152 [2,3,2,5,2,7,2,3,2,13,2,1345931,2,3,2,0,2,1269049,2,3,2,21803,2,5,2,3,2,3172357,2,239,2,3,2,5,2,13,2,3,2,2731,2,11,2,3,2,5011,2,7,2,3,2,1523,2,5,2,3,2,389,2,197,2,3,2,5,2,17,2,3,2,146051,2,18211,2,3,2,7,2,73,2,3,2,19,2,5,2,3,2,13,2,7,2,3,2,5,2,31] a11092009839121 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009839259 : Nat.primeCounting 11092009839259=Nat.primeCounting 11092009835083+153 :=
  extend primeTable table_valid 11092009835083 11092009839217 11092009839259 152 153 [2,3,2,17,2,3709,2,3,2,41,2,11,2,3,2,37,2,5,2,3,2,7,2,19,2,3,2,5,2,3697,2,3,2,11,2,7,2,3,2,23,2,0] a11092009839217 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009839355 : Nat.primeCounting 11092009839355=Nat.primeCounting 11092009835083+157 :=
  extend primeTable table_valid 11092009835083 11092009839259 11092009839355 153 157 [2,3,2,257,2,5,2,3,2,0,2,0,2,3,2,5,2,677,2,3,2,7,2,12239,2,3,2,13,2,17,2,3,2,89,2,5,2,3,2,43,2,3271,2,3,2,5,2,37,2,3,2,0,2,13,2,3,2,11,2,2441,2,3,2,7,2,5,2,3,2,83,2,109,2,3,2,5,2,7,2,3,2,31,2,0,2,3,2,10799,2,23,2,3,2,225149,2,5] a11092009839259 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009839433 : Nat.primeCounting 11092009839433=Nat.primeCounting 11092009835083+160 :=
  extend primeTable table_valid 11092009835083 11092009839355 11092009839433 157 160 [2,3,2,40519,2,11,2,3,2,5,2,9791,2,3,2,59,2,0,2,3,2,181,2,7,2,3,2,11,2,5,2,3,2,0,2,13,2,3,2,5,2,97,2,3,2,53,2,31,2,3,2,7,2,8161,2,3,2,107,2,5,2,3,2,29,2,7,2,3,2,5,2,11,2,3,2,19,2,0] a11092009839355 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009839529 : Nat.primeCounting 11092009839529=Nat.primeCounting 11092009835083+165 :=
  extend primeTable table_valid 11092009835083 11092009839433 11092009839529 160 165 [2,3,2,673,2,79,2,3,2,13,2,5,2,3,2,7,2,103,2,3,2,5,2,0,2,3,2,521,2,7,2,3,2,4733,2,13,2,3,2,41,2,5,2,3,2,0,2,530597,2,3,2,5,2,23,2,3,2,7,2,11,2,3,2,47,2,101,2,3,2,1231,2,5,2,3,2,0,2,251,2,3,2,5,2,0,2,3,2,13,2,0,2,3,2,17,2,37] a11092009839433 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009839625 : Nat.primeCounting 11092009839625=Nat.primeCounting 11092009835083+167 :=
  extend primeTable table_valid 11092009835083 11092009839529 11092009839625 165 167 [2,3,2,7,2,5,2,3,2,571,2,421,2,3,2,5,2,7,2,3,2,25307,2,1288099,2,3,2,43,2,11,2,3,2,334619,2,5,2,3,2,0,2,541,2,3,2,5,2,798173,2,3,2,11,2,19,2,3,2,0,2,7,2,3,2,29,2,5,2,3,2,13,2,743,2,3,2,5,2,59,2,3,2,457,2,53,2,3,2,7,2,61,2,3,2,736111,2,5] a11092009839529 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009839721 : Nat.primeCounting 11092009839721=Nat.primeCounting 11092009835083+170 :=
  extend primeTable table_valid 11092009835083 11092009839625 11092009839721 167 170 [2,3,2,17,2,7,2,3,2,5,2,41,2,3,2,0,2,43,2,3,2,11,2,89,2,3,2,1901,2,5,2,3,2,7,2,83,2,3,2,5,2,0,2,3,2,23,2,7,2,3,2,13,2,641,2,3,2,0,2,5,2,3,2,67,2,11,2,3,2,5,2,17,2,3,2,7,2,13,2,3,2,661,2,29,2,3,2,11,2,5,2,3,2,41,2,15559] a11092009839625 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009839817 : Nat.primeCounting 11092009839817=Nat.primeCounting 11092009835083+175 :=
  extend primeTable table_valid 11092009835083 11092009839721 11092009839817 170 175 [2,3,2,5,2,36457,2,3,2,17,2,593,2,3,2,0,2,181,2,3,2,7,2,5,2,3,2,0,2,37,2,3,2,5,2,7,2,3,2,487,2,23,2,3,2,29,2,113,2,3,2,19,2,5,2,3,2,11,2,13,2,3,2,5,2,23819,2,3,2,149,2,0,2,3,2,0,2,7,2,3,2,32057,2,5,2,3,2,23,2,19,2,3,2,5,2,0] a11092009839721 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009839913 : Nat.primeCounting 11092009839913=Nat.primeCounting 11092009835083+176 :=
  extend primeTable table_valid 11092009835083 11092009839817 11092009839913 175 176 [2,3,2,1087,2,11,2,3,2,7,2,0,2,3,2,13,2,5,2,3,2,3361,2,7,2,3,2,5,2,85549,2,3,2,15467,2,12011,2,3,2,151,2,13,2,3,2,61,2,5,2,3,2,7,2,157,2,3,2,5,2,191,2,3,2,914611,2,7,2,3,2,19,2,11,2,3,2,685369,2,5,2,3,2,31,2,17,2,3,2,5,2,6299,2,3,2,7,2,71] a11092009839817 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009840009 : Nat.primeCounting 11092009840009=Nat.primeCounting 11092009835083+182 :=
  extend primeTable table_valid 11092009835083 11092009839913 11092009840009 176 182 [2,3,2,227,2,569,2,3,2,0,2,5,2,3,2,73,2,53,2,3,2,5,2,13,2,3,2,29,2,0,2,3,2,23,2,0,2,3,2,7,2,5,2,3,2,0,2,31,2,3,2,5,2,7,2,3,2,277,2,37,2,3,2,11,2,97,2,3,2,383,2,5,2,3,2,13,2,0,2,3,2,5,2,0,2,3,2,19,2,17,2,3,2,107671,2,7] a11092009839913 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009840105 : Nat.primeCounting 11092009840105=Nat.primeCounting 11092009835083+185 :=
  extend primeTable table_valid 11092009835083 11092009840009 11092009840105 182 185 [2,3,2,251,2,5,2,3,2,401,2,11,2,3,2,5,2,731827,2,3,2,0,2,167,2,3,2,7,2,19,2,3,2,11,2,5,2,3,2,163,2,7,2,3,2,5,2,29,2,3,2,47,2,2446153,2,3,2,13,2,103,2,3,2,43,2,5,2,3,2,7,2,0,2,3,2,5,2,11,2,3,2,67,2,7,2,3,2,121487,2,733,2,3,2,0,2,5] a11092009840009 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009840201 : Nat.primeCounting 11092009840201=Nat.primeCounting 11092009835083+188 :=
  extend primeTable table_valid 11092009835083 11092009840105 11092009840201 185 188 [2,3,2,11,2,0,2,3,2,5,2,1862447,2,3,2,7,2,317,2,3,2,3559,2,41,2,3,2,433,2,5,2,3,2,17,2,0,2,3,2,5,2,31,2,3,2,233,2,11,2,3,2,599,2,43,2,3,2,7,2,5,2,3,2,1931,2,13,2,3,2,5,2,7,2,3,2,1252063,2,89,2,3,2,281,2,6323,2,3,2,127,2,5,2,3,2,0,2,431] a11092009840105 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009840297 : Nat.primeCounting 11092009840297=Nat.primeCounting 11092009835083+191 :=
  extend primeTable table_valid 11092009835083 11092009840201 11092009840297 188 191 [2,3,2,5,2,17,2,3,2,41,2,14369,2,3,2,0,2,7,2,3,2,13,2,5,2,3,2,19,2,29,2,3,2,5,2,45481,2,3,2,11,2,0,2,3,2,7,2,13,2,3,2,0,2,5,2,3,2,191,2,7,2,3,2,5,2,19,2,3,2,31,2,522017,2,3,2,2386771,2,129901,2,3,2,573763,2,5,2,3,2,7,2,257,2,3,2,5,2,2437] a11092009840201 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009840393 : Nat.primeCounting 11092009840393=Nat.primeCounting 11092009835083+195 :=
  extend primeTable table_valid 11092009835083 11092009840297 11092009840393 191 195 [2,3,2,13,2,7,2,3,2,11,2,17,2,3,2,1548763,2,5,2,3,2,0,2,14843,2,3,2,5,2,13,2,3,2,7,2,31,2,3,2,1171,2,71,2,3,2,17,2,5,2,3,2,137,2,11,2,3,2,5,2,0,2,3,2,23,2,197,2,3,2,73,2,0,2,3,2,7,2,5,2,3,2,13,2,19,2,3,2,5,2,7,2,3,2,307,2,0] a11092009840297 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009840489 : Nat.primeCounting 11092009840489=Nat.primeCounting 11092009835083+200 :=
  extend primeTable table_valid 11092009835083 11092009840393 11092009840489 195 200 [2,3,2,349,2,25801,2,3,2,0,2,5,2,3,2,0,2,17,2,3,2,5,2,11,2,3,2,109,2,9643,2,3,2,1549,2,7,2,3,2,59,2,5,2,3,2,11,2,0,2,3,2,5,2,113,2,3,2,289789,2,23,2,3,2,7,2,691,2,3,2,29,2,5,2,3,2,0,2,7,2,3,2,5,2,3323,2,3,2,71,2,11,2,3,2,6869,2,0] a11092009840393 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009840585 : Nat.primeCounting 11092009840585=Nat.primeCounting 11092009835083+206 :=
  extend primeTable table_valid 11092009835083 11092009840489 11092009840585 200 206 [2,3,2,67,2,5,2,3,2,7,2,0,2,3,2,5,2,2996089,2,3,2,1847,2,7,2,3,2,0,2,31,2,3,2,0,2,5,2,3,2,110777,2,47,2,3,2,5,2,0,2,3,2,7,2,0,2,3,2,17,2,11,2,3,2,187217,2,5,2,3,2,0,2,13,2,3,2,5,2,53,2,3,2,11,2,1447,2,3,2,27611,2,29,2,3,2,7,2,5] a11092009840489 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009840651 : Nat.primeCounting 11092009840651=Nat.primeCounting 11092009835083+207 :=
  extend primeTable table_valid 11092009835083 11092009840585 11092009840651 206 207 [2,3,2,43,2,23,2,3,2,5,2,7,2,3,2,31547,2,9161,2,3,2,2293,2,19,2,3,2,13,2,5,2,3,2,783779,2,41,2,3,2,5,2,67,2,3,2,677,2,139,2,3,2,11,2,7,2,3,2,31,2,5,2,3,2,17,2,0] a11092009840585 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009840747 : Nat.primeCounting 11092009840747=Nat.primeCounting 11092009835083+209 :=
  extend primeTable table_valid 11092009835083 11092009840651 11092009840747 207 209 [2,3,2,5,2,83,2,3,2,135241,2,280717,2,3,2,7,2,59,2,3,2,53,2,5,2,3,2,0,2,7,2,3,2,5,2,103,2,3,2,13,2,1327,2,3,2,107,2,0,2,3,2,11,2,5,2,3,2,7,2,101,2,3,2,5,2,13,2,3,2,85843,2,7,2,3,2,761,2,23,2,3,2,1129,2,5,2,3,2,6067,2,773,2,3,2,5,2,11] a11092009840651 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009840843 : Nat.primeCounting 11092009840843=Nat.primeCounting 11092009835083+213 :=
  extend primeTable table_valid 11092009835083 11092009840747 11092009840843 209 213 [2,3,2,7,2,29,2,3,2,197,2,0,2,3,2,151,2,5,2,3,2,11,2,0,2,3,2,5,2,0,2,3,2,161363,2,673,2,3,2,37,2,223,2,3,2,7,2,5,2,3,2,19,2,643,2,3,2,5,2,7,2,3,2,29,2,11,2,3,2,0,2,17,2,3,2,83,2,5,2,3,2,31,2,863,2,3,2,5,2,19,2,3,2,437363,2,1607107] a11092009840747 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009840939 : Nat.primeCounting 11092009840939=Nat.primeCounting 11092009835083+215 :=
  extend primeTable table_valid 11092009835083 11092009840843 11092009840939 213 215 [2,3,2,13,2,7,2,3,2,17,2,5,2,3,2,241,2,37,2,3,2,5,2,23,2,3,2,29683,2,13,2,3,2,7,2,11,2,3,2,823,2,5,2,3,2,437093,2,7,2,3,2,5,2,137,2,3,2,11,2,1637,2,3,2,47,2,86461,2,3,2,19,2,5,2,3,2,7,2,17,2,3,2,5,2,29,2,3,2,0,2,7,2,3,2,0,2,57991] a11092009840843 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009841035 : Nat.primeCounting 11092009841035=Nat.primeCounting 11092009835083+218 :=
  extend primeTable table_valid 11092009835083 11092009840939 11092009841035 215 218 [2,3,2,263,2,5,2,3,2,41,2,13,2,3,2,5,2,131,2,3,2,7,2,269,2,3,2,11,2,0,2,3,2,0,2,5,2,3,2,2711,2,1031,2,3,2,5,2,0,2,3,2,53,2,1873,2,3,2,9341,2,433,2,3,2,7,2,5,2,3,2,37,2,11,2,3,2,5,2,7,2,3,2,1493,2,17,2,3,2,19,2,13,2,3,2,11,2,5] a11092009840939 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009841131 : Nat.primeCounting 11092009841131=Nat.primeCounting 11092009835083+223 :=
  extend primeTable table_valid 11092009835083 11092009841035 11092009841131 218 223 [2,3,2,877,2,0,2,3,2,5,2,911,2,3,2,23,2,0,2,3,2,17,2,7,2,3,2,239,2,5,2,3,2,57587,2,2593,2,3,2,5,2,11,2,3,2,13,2,37,2,3,2,7,2,17609,2,3,2,2549,2,5,2,3,2,11,2,7,2,3,2,5,2,13,2,3,2,0,2,41,2,3,2,0,2,2003,2,3,2,271,2,5,2,3,2,7,2,0] a11092009841035 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009841227 : Nat.primeCounting 11092009841227=Nat.primeCounting 11092009835083+228 :=
  extend primeTable table_valid 11092009835083 11092009841131 11092009841227 223 228 [2,3,2,5,2,683,2,3,2,19,2,7,2,3,2,387253,2,3079009,2,3,2,0,2,5,2,3,2,13,2,0,2,3,2,5,2,0,2,3,2,7,2,709,2,3,2,79,2,19,2,3,2,0,2,5,2,3,2,23,2,43,2,3,2,5,2,28349,2,3,2,31,2,53,2,3,2,33713,2,11,2,3,2,7,2,5,2,3,2,131,2,0,2,3,2,5,2,7] a11092009841131 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009841323 : Nat.primeCounting 11092009841323=Nat.primeCounting 11092009835083+235 :=
  extend primeTable table_valid 11092009835083 11092009841227 11092009841323 228 235 [2,3,2,11,2,787,2,3,2,13,2,1338661,2,3,2,73,2,5,2,3,2,509,2,89,2,3,2,5,2,0,2,3,2,17,2,13,2,3,2,0,2,7,2,3,2,0,2,5,2,3,2,199,2,23,2,3,2,5,2,0,2,3,2,3623,2,19,2,3,2,7,2,0,2,3,2,0,2,5,2,3,2,53,2,7,2,3,2,5,2,101,2,3,2,83,2,0] a11092009841227 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009841347 : Nat.primeCounting 11092009841347=Nat.primeCounting 11092009835083+236 :=
  extend primeTable table_valid 11092009835083 11092009841323 11092009841347 235 236 [2,3,2,23,2,17,2,3,2,29,2,5,2,3,2,7,2,11,2,3,2,5,2,0] a11092009841323 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009841443 : Nat.primeCounting 11092009841443=Nat.primeCounting 11092009835083+239 :=
  extend primeTable table_valid 11092009835083 11092009841347 11092009841443 236 239 [2,3,2,113,2,7,2,3,2,0,2,41,2,3,2,11,2,5,2,3,2,19,2,983,2,3,2,5,2,47,2,3,2,7,2,4001,2,3,2,31,2,73,2,3,2,13,2,5,2,3,2,455711,2,0,2,3,2,5,2,11,2,3,2,1851371,2,6619,2,3,2,0,2,13,2,3,2,7,2,5,2,3,2,11,2,17,2,3,2,5,2,7,2,3,2,41,2,1063] a11092009841347 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009841539 : Nat.primeCounting 11092009841539=Nat.primeCounting 11092009835083+243 :=
  extend primeTable table_valid 11092009835083 11092009841443 11092009841539 239 243 [2,3,2,2687,2,29,2,3,2,37,2,5,2,3,2,0,2,1341553,2,3,2,5,2,139,2,3,2,13,2,11,2,3,2,0,2,7,2,3,2,19,2,5,2,3,2,14347,2,467147,2,3,2,5,2,13,2,3,2,269,2,0,2,3,2,7,2,0,2,3,2,389,2,5,2,3,2,101,2,7,2,3,2,5,2,37,2,3,2,97,2,17,2,3,2,919,2,11] a11092009841443 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009841635 : Nat.primeCounting 11092009841635=Nat.primeCounting 11092009835083+247 :=
  extend primeTable table_valid 11092009835083 11092009841539 11092009841635 243 247 [2,3,2,150301,2,5,2,3,2,7,2,138893,2,3,2,5,2,23,2,3,2,11,2,7,2,3,2,17,2,0,2,3,2,31,2,5,2,3,2,149,2,331,2,3,2,5,2,26641,2,3,2,7,2,0,2,3,2,19,2,2753,2,3,2,23,2,5,2,3,2,0,2,0,2,3,2,5,2,71,2,3,2,43,2,29,2,3,2,11,2,5021,2,3,2,7,2,5] a11092009841539 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009841731 : Nat.primeCounting 11092009841731=Nat.primeCounting 11092009835083+251 :=
  extend primeTable table_valid 11092009835083 11092009841635 11092009841731 247 251 [2,3,2,0,2,1601,2,3,2,5,2,7,2,3,2,79,2,13,2,3,2,0,2,47,2,3,2,1061,2,5,2,3,2,17,2,11,2,3,2,5,2,199,2,3,2,29,2,1277,2,3,2,41,2,7,2,3,2,11,2,5,2,3,2,67,2,0,2,3,2,5,2,43,2,3,2,19,2,6971,2,3,2,7,2,137,2,3,2,0,2,5,2,3,2,109,2,7] a11092009841635 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009841827 : Nat.primeCounting 11092009841827=Nat.primeCounting 11092009835083+252 :=
  extend primeTable table_valid 11092009835083 11092009841731 11092009841827 251 252 [2,3,2,5,2,11,2,3,2,23,2,131,2,3,2,931921,2,19,2,3,2,47,2,5,2,3,2,7,2,0,2,3,2,5,2,107,2,3,2,17,2,7,2,3,2,16691,2,1193,2,3,2,13,2,5,2,3,2,199429,2,179,2,3,2,5,2,29,2,3,2,7,2,11,2,3,2,379,2,13,2,3,2,479,2,5,2,3,2,83,2,31,2,3,2,5,2,73] a11092009841731 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009841923 : Nat.primeCounting 11092009841923=Nat.primeCounting 11092009835083+255 :=
  extend primeTable table_valid 11092009835083 11092009841827 11092009841923 252 255 [2,3,2,317903,2,23,2,3,2,1181,2,17,2,3,2,7,2,5,2,3,2,59,2,41,2,3,2,5,2,7,2,3,2,13,2,19,2,3,2,675413,2,11,2,3,2,17,2,5,2,3,2,23,2,0,2,3,2,5,2,13,2,3,2,11,2,0,2,3,2,37,2,7,2,3,2,0,2,5,2,3,2,569083,2,181,2,3,2,5,2,631,2,3,2,3203,2,101] a11092009841827 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009842019 : Nat.primeCounting 11092009842019=Nat.primeCounting 11092009835083+259 :=
  extend primeTable table_valid 11092009835083 11092009841923 11092009842019 255 259 [2,3,2,7,2,11903,2,3,2,41,2,5,2,3,2,13,2,7,2,3,2,5,2,109,2,3,2,1823,2,0,2,3,2,11,2,12959,2,3,2,89,2,5,2,3,2,7,2,23,2,3,2,5,2,19,2,3,2,107,2,7,2,3,2,0,2,0,2,3,2,137,2,5,2,3,2,4967,2,11,2,3,2,5,2,31,2,3,2,7,2,0,2,3,2,13,2,239] a11092009841923 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009842115 : Nat.primeCounting 11092009842115=Nat.primeCounting 11092009835083+263 :=
  extend primeTable table_valid 11092009835083 11092009842019 11092009842115 259 263 [2,3,2,11,2,5,2,3,2,29,2,659,2,3,2,5,2,167,2,3,2,0,2,13,2,3,2,809,2,0,2,3,2,7,2,5,2,3,2,61,2,853,2,3,2,5,2,7,2,3,2,173,2,10957,2,3,2,17,2,3733,2,3,2,0,2,5,2,3,2,11,2,19,2,3,2,5,2,41,2,3,2,67,2,101051,2,3,2,0,2,7,2,3,2,97,2,5] a11092009842019 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009842211 : Nat.primeCounting 11092009842211=Nat.primeCounting 11092009835083+265 :=
  extend primeTable table_valid 11092009835083 11092009842115 11092009842211 263 265 [2,3,2,37,2,13,2,3,2,5,2,223,2,3,2,31,2,11,2,3,2,7,2,837359,2,3,2,100537,2,5,2,3,2,179,2,7,2,3,2,5,2,53,2,3,2,192097,2,0,2,3,2,19,2,191,2,3,2,13,2,5,2,3,2,7,2,61,2,3,2,5,2,227,2,3,2,419,2,7,2,3,2,1787,2,11,2,3,2,29,2,5,2,3,2,18457,2,0] a11092009842115 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009842307 : Nat.primeCounting 11092009842307=Nat.primeCounting 11092009835083+270 :=
  extend primeTable table_valid 11092009835083 11092009842211 11092009842307 265 270 [2,3,2,5,2,70009,2,3,2,7,2,43,2,3,2,397,2,0,2,3,2,307,2,5,2,3,2,0,2,337,2,3,2,5,2,17,2,3,2,13,2,41333,2,3,2,873767,2,0,2,3,2,7,2,5,2,3,2,0,2,201049,2,3,2,5,2,7,2,3,2,17,2,79,2,3,2,11,2,0,2,3,2,23,2,5,2,3,2,3767,2,139,2,3,2,5,2,97] a11092009842211 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009842403 : Nat.primeCounting 11092009842403=Nat.primeCounting 11092009835083+272 :=
  extend primeTable table_valid 11092009835083 11092009842307 11092009842403 270 272 [2,3,2,24989,2,769,2,3,2,31,2,7,2,3,2,1307,2,5,2,3,2,13,2,11,2,3,2,5,2,0,2,3,2,37,2,41,2,3,2,7,2,17,2,3,2,11,2,5,2,3,2,166457,2,7,2,3,2,5,2,1973,2,3,2,167,2,0,2,3,2,29,2,31,2,3,2,17,2,5,2,3,2,7,2,6961,2,3,2,5,2,11,2,3,2,5323,2,7] a11092009842307 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009842449 : Nat.primeCounting 11092009842449=Nat.primeCounting 11092009835083+275 :=
  extend primeTable table_valid 11092009835083 11092009842403 11092009842449 272 275 [2,3,2,13,2,107,2,3,2,811,2,5,2,3,2,11,2,0,2,3,2,5,2,446753,2,3,2,7,2,13,2,3,2,655489,2,59,2,3,2,0,2,5,2,3,2,0] a11092009842403 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009842545 : Nat.primeCounting 11092009842545=Nat.primeCounting 11092009835083+278 :=
  extend primeTable table_valid 11092009835083 11092009842449 11092009842545 275 278 [2,17,2,3,2,5,2,0,2,3,2,2200397,2,11,2,3,2,61169,2,71,2,3,2,7,2,5,2,3,2,127,2,43,2,3,2,5,2,7,2,3,2,349,2,29,2,3,2,89,2,0,2,3,2,31,2,5,2,3,2,19,2,13,2,3,2,5,2,0,2,3,2,263,2,23,2,3,2,283,2,7,2,3,2,883,2,5,2,3,2,7741,2,103,2,3,2,5] a11092009842449 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009842641 : Nat.primeCounting 11092009842641=Nat.primeCounting 11092009835083+280 :=
  extend primeTable table_valid 11092009835083 11092009842545 11092009842641 278 280 [2,19,2,3,2,11,2,17,2,3,2,7,2,1657,2,3,2,13,2,5,2,3,2,23,2,7,2,3,2,5,2,269,2,3,2,53,2,0,2,3,2,17,2,13,2,3,2,25693,2,5,2,3,2,7,2,109,2,3,2,5,2,729367,2,3,2,71,2,7,2,3,2,11,2,4583,2,3,2,19,2,5,2,3,2,26539,2,0,2,3,2,5,2,37,2,3,2,7] a11092009842545 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009842737 : Nat.primeCounting 11092009842737=Nat.primeCounting 11092009835083+281 :=
  extend primeTable table_valid 11092009835083 11092009842641 11092009842737 280 281 [2,153137,2,3,2,43943,2,83,2,3,2,43,2,5,2,3,2,317,2,11,2,3,2,5,2,13,2,3,2,41,2,577,2,3,2,193,2,1171,2,3,2,7,2,5,2,3,2,17,2,2561267,2,3,2,5,2,7,2,3,2,0,2,73,2,3,2,23,2,1493563,2,3,2,3671,2,5,2,3,2,13,2,335813,2,3,2,5,2,11,2,3,2,101,2,127,2,3,2,19] a11092009842641 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009842833 : Nat.primeCounting 11092009842833=Nat.primeCounting 11092009835083+284 :=
  extend primeTable table_valid 11092009835083 11092009842737 11092009842833 281 284 [2,7,2,3,2,653,2,5,2,3,2,11,2,31,2,3,2,5,2,17,2,3,2,967,2,173,2,3,2,7,2,258487,2,3,2,0,2,5,2,3,2,3581,2,7,2,3,2,5,2,47,2,3,2,17,2,11,2,3,2,13,2,23,2,3,2,1259,2,5,2,3,2,7,2,320339,2,3,2,5,2,541,2,3,2,6451,2,7,2,3,2,0,2,3126131,2,3,2,0] a11092009842737 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009842929 : Nat.primeCounting 11092009842929=Nat.primeCounting 11092009835083+285 :=
  extend primeTable table_valid 11092009835083 11092009842833 11092009842929 284 285 [2,5,2,3,2,2273,2,29,2,3,2,5,2,307,2,3,2,7,2,89,2,3,2,139,2,11,2,3,2,2006611,2,5,2,3,2,911,2,199,2,3,2,5,2,151,2,3,2,11,2,619,2,3,2,1828531,2,19,2,3,2,7,2,5,2,3,2,29,2,13,2,3,2,5,2,7,2,3,2,43,2,61,2,3,2,41,2,8971,2,3,2,0,2,5,2,3,2,2719] a11092009842833 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009842971 : Nat.primeCounting 11092009842971=Nat.primeCounting 11092009835083+290 :=
  extend primeTable table_valid 11092009835083 11092009842929 11092009842971 285 290 [2,0,2,3,2,5,2,23,2,3,2,275161,2,0,2,3,2,11,2,7,2,3,2,13,2,5,2,3,2,0,2,17,2,3,2,5,2,0,2,3,2,0] a11092009842929 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009843067 : Nat.primeCounting 11092009843067=Nat.primeCounting 11092009835083+293 :=
  extend primeTable table_valid 11092009835083 11092009842971 11092009843067 290 293 [2,46301,2,3,2,7,2,13,2,3,2,23,2,5,2,3,2,0,2,7,2,3,2,5,2,43,2,3,2,0,2,19,2,3,2,37,2,359,2,3,2,11,2,5,2,3,2,7,2,397,2,3,2,5,2,0,2,3,2,13,2,7,2,3,2,71,2,67,2,3,2,1031,2,5,2,3,2,373937,2,107,2,3,2,5,2,11,2,3,2,7,2,17,2,3,2,2808881] a11092009842971 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009843087 : Nat.primeCounting 11092009843087=Nat.primeCounting 11092009835083+294 :=
  extend primeTable table_valid 11092009835083 11092009843067 11092009843087 293 294 [2,47,2,3,2,29,2,5,2,3,2,11,2,37,2,3,2,5,2,0] a11092009843067 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009843183 : Nat.primeCounting 11092009843183=Nat.primeCounting 11092009835083+300 :=
  extend primeTable table_valid 11092009835083 11092009843087 11092009843183 294 300 [2,3,2,443,2,283,2,3,2,17,2,17203,2,3,2,7,2,5,2,3,2,13,2,53,2,3,2,5,2,7,2,3,2,23,2,11,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,0,2,73,2,3,2,5,2,59,2,3,2,7079,2,1163,2,3,2,61,2,7,2,3,2,41,2,5,2,3,2,43,2,0,2,3,2,5,2,0,2,3,2,1049,2,135257] a11092009843087 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009843279 : Nat.primeCounting 11092009843279=Nat.primeCounting 11092009835083+302 :=
  extend primeTable table_valid 11092009835083 11092009843183 11092009843279 300 302 [2,3,2,7,2,11,2,3,2,19,2,5,2,3,2,17,2,7,2,3,2,5,2,430193,2,3,2,11,2,13,2,3,2,53,2,461,2,3,2,179,2,5,2,3,2,7,2,19,2,3,2,5,2,147331,2,3,2,127,2,7,2,3,2,29,2,0,2,3,2,2467,2,5,2,3,2,23,2,613,2,3,2,5,2,17,2,3,2,7,2,0,2,3,2,11,2,61] a11092009843183 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009843375 : Nat.primeCounting 11092009843375=Nat.primeCounting 11092009835083+302 :=
  extend primeTable table_valid 11092009835083 11092009843279 11092009843375 302 302 [2,3,2,32323,2,5,2,3,2,77269,2,13,2,3,2,5,2,3041,2,3,2,17,2,37,2,3,2,19,2,31,2,3,2,7,2,5,2,3,2,6481,2,11,2,3,2,5,2,7,2,3,2,111217,2,569,2,3,2,101,2,547,2,3,2,11,2,5,2,3,2,659,2,23,2,3,2,5,2,2543,2,3,2,225341,2,29,2,3,2,149,2,7,2,3,2,167,2,5] a11092009843279 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009843471 : Nat.primeCounting 11092009843471=Nat.primeCounting 11092009835083+306 :=
  extend primeTable table_valid 11092009835083 11092009843375 11092009843471 302 306 [2,3,2,0,2,108089,2,3,2,5,2,11,2,3,2,11113,2,0,2,3,2,7,2,0,2,3,2,17,2,5,2,3,2,11,2,7,2,3,2,5,2,0,2,3,2,13,2,6089,2,3,2,43,2,53,2,3,2,31,2,5,2,3,2,7,2,67,2,3,2,5,2,13,2,3,2,37,2,7,2,3,2,37861,2,19,2,3,2,71,2,5,2,3,2,563,2,17] a11092009843375 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009843567 : Nat.primeCounting 11092009843567=Nat.primeCounting 11092009835083+309 :=
  extend primeTable table_valid 11092009835083 11092009843471 11092009843567 306 309 [2,3,2,5,2,757,2,3,2,7,2,0,2,3,2,36541,2,23,2,3,2,6073,2,5,2,3,2,13,2,59,2,3,2,5,2,20477,2,3,2,1279,2,43,2,3,2,0,2,11,2,3,2,7,2,5,2,3,2,2999,2,439,2,3,2,5,2,7,2,3,2,11,2,1429,2,3,2,79,2,227,2,3,2,5507,2,5,2,3,2,281,2,0,2,3,2,5,2,331] a11092009843471 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009843609 : Nat.primeCounting 11092009843609=Nat.primeCounting 11092009835083+311 :=
  extend primeTable table_valid 11092009835083 11092009843567 11092009843609 309 311 [2,3,2,103,2,17,2,3,2,13,2,7,2,3,2,86083,2,5,2,3,2,337,2,0,2,3,2,5,2,433,2,3,2,841189,2,13,2,3,2,7,2,0] a11092009843567 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009843705 : Nat.primeCounting 11092009843705=Nat.primeCounting 11092009835083+316 :=
  extend primeTable table_valid 11092009835083 11092009843609 11092009843705 311 316 [2,3,2,5081,2,5,2,3,2,31,2,7,2,3,2,5,2,23,2,3,2,0,2,47,2,3,2,137,2,157,2,3,2,0,2,5,2,3,2,7,2,11,2,3,2,5,2,487,2,3,2,0,2,7,2,3,2,199,2,0,2,3,2,11,2,5,2,3,2,2311,2,13,2,3,2,5,2,19,2,3,2,7,2,107,2,3,2,191,2,0,2,3,2,607,2,5] a11092009843609 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009843801 : Nat.primeCounting 11092009843801=Nat.primeCounting 11092009835083+317 :=
  extend primeTable table_valid 11092009835083 11092009843705 11092009843801 316 317 [2,3,2,17,2,29,2,3,2,5,2,11,2,3,2,181,2,13183,2,3,2,47,2,479,2,3,2,7,2,5,2,3,2,11,2,101,2,3,2,5,2,7,2,3,2,241,2,0,2,3,2,13693,2,13,2,3,2,19,2,5,2,3,2,29,2,43,2,3,2,5,2,17,2,3,2,2985107,2,11,2,3,2,14243,2,7,2,3,2,503,2,5,2,3,2,897059,2,19] a11092009843705 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009843897 : Nat.primeCounting 11092009843897=Nat.primeCounting 11092009835083+319 :=
  extend primeTable table_valid 11092009835083 11092009843801 11092009843897 317 319 [2,3,2,5,2,0,2,3,2,13,2,383,2,3,2,7,2,41,2,3,2,69697,2,5,2,3,2,977,2,7,2,3,2,5,2,13,2,3,2,126857,2,67,2,3,2,389,2,11,2,3,2,53,2,5,2,3,2,7,2,229,2,3,2,5,2,31,2,3,2,11,2,7,2,3,2,19,2,17,2,3,2,0,2,5,2,3,2,13,2,293,2,3,2,5,2,36161] a11092009843801 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009843993 : Nat.primeCounting 11092009843993=Nat.primeCounting 11092009835083+321 :=
  extend primeTable table_valid 11092009835083 11092009843897 11092009843993 319 321 [2,3,2,7,2,23,2,3,2,107,2,109,2,3,2,17,2,5,2,3,2,0,2,89,2,3,2,5,2,317,2,3,2,239,2,0,2,3,2,11,2,179,2,3,2,7,2,5,2,3,2,23,2,797161,2,3,2,5,2,7,2,3,2,163,2,149,2,3,2,13,2,37,2,3,2,59,2,5,2,3,2,8693,2,11,2,3,2,5,2,1097,2,3,2,19,2,13] a11092009843897 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009844089 : Nat.primeCounting 11092009844089=Nat.primeCounting 11092009835083+322 :=
  extend primeTable table_valid 11092009835083 11092009843993 11092009844089 321 322 [2,3,2,26107,2,7,2,3,2,11,2,5,2,3,2,47,2,61,2,3,2,5,2,73,2,3,2,79,2,85837,2,3,2,7,2,19,2,3,2,2309,2,5,2,3,2,123457,2,7,2,3,2,5,2,11,2,3,2,1282969,2,31,2,3,2,14051,2,29,2,3,2,113,2,5,2,3,2,7,2,13,2,3,2,5,2,0,2,3,2,379,2,7,2,3,2,23,2,15329] a11092009843993 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009844185 : Nat.primeCounting 11092009844185=Nat.primeCounting 11092009835083+323 :=
  extend primeTable table_valid 11092009835083 11092009844089 11092009844185 322 323 [2,3,2,34847,2,5,2,3,2,89,2,131,2,3,2,5,2,571,2,3,2,7,2,11,2,3,2,17,2,3191,2,3,2,13,2,5,2,3,2,33119,2,2339,2,3,2,5,2,13619,2,3,2,461,2,19,2,3,2,41,2,13,2,3,2,7,2,5,2,3,2,14419,2,0,2,3,2,5,2,7,2,3,2,53,2,71,2,3,2,31,2,11,2,3,2,14951,2,5] a11092009844089 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009844281 : Nat.primeCounting 11092009844281=Nat.primeCounting 11092009835083+324 :=
  extend primeTable table_valid 11092009835083 11092009844185 11092009844281 323 324 [2,3,2,103,2,37,2,3,2,5,2,47,2,3,2,11,2,1367,2,3,2,0,2,7,2,3,2,1590077,2,5,2,3,2,17,2,193,2,3,2,5,2,13,2,3,2,608693,2,29,2,3,2,7,2,31,2,3,2,254209,2,5,2,3,2,1531,2,7,2,3,2,5,2,19,2,3,2,149,2,337,2,3,2,11,2,23981,2,3,2,727,2,5,2,3,2,7,2,2571337] a11092009844185 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009844377 : Nat.primeCounting 11092009844377=Nat.primeCounting 11092009835083+326 :=
  extend primeTable table_valid 11092009835083 11092009844281 11092009844377 324 326 [2,3,2,5,2,17,2,3,2,29,2,7,2,3,2,179,2,311,2,3,2,197,2,5,2,3,2,73,2,11,2,3,2,5,2,23,2,3,2,7,2,377543,2,3,2,59,2,1696571,2,3,2,11,2,5,2,3,2,37,2,0,2,3,2,5,2,101,2,3,2,1123,2,5197,2,3,2,13,2,739,2,3,2,7,2,5,2,3,2,0,2,19,2,3,2,5,2,7] a11092009844281 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009844473 : Nat.primeCounting 11092009844473=Nat.primeCounting 11092009835083+332 :=
  extend primeTable table_valid 11092009835083 11092009844377 11092009844473 326 332 [2,3,2,787,2,13,2,3,2,151,2,17,2,3,2,41,2,5,2,3,2,11,2,0,2,3,2,5,2,29,2,3,2,0,2,37,2,3,2,0,2,7,2,3,2,17,2,5,2,3,2,0,2,156589,2,3,2,5,2,0,2,3,2,97,2,11,2,3,2,7,2,907,2,3,2,0,2,5,2,3,2,43,2,7,2,3,2,5,2,6551,2,3,2,569,2,436649] a11092009844377 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009844569 : Nat.primeCounting 11092009844569=Nat.primeCounting 11092009835083+336 :=
  extend primeTable table_valid 11092009835083 11092009844473 11092009844569 332 336 [2,3,2,293,2,47,2,3,2,140533,2,5,2,3,2,7,2,17,2,3,2,5,2,733,2,3,2,23,2,7,2,3,2,49369,2,11,2,3,2,13,2,5,2,3,2,15817,2,0,2,3,2,5,2,0,2,3,2,7,2,449,2,3,2,19813,2,13,2,3,2,0,2,5,2,3,2,31,2,15907,2,3,2,5,2,41,2,3,2,19,2,59,2,3,2,2340241,2,0] a11092009844473 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009844665 : Nat.primeCounting 11092009844665=Nat.primeCounting 11092009835083+336 :=
  extend primeTable table_valid 11092009835083 11092009844569 11092009844665 336 336 [2,3,2,7,2,5,2,3,2,383,2,29,2,3,2,5,2,7,2,3,2,13,2,17,2,3,2,11,2,19,2,3,2,629773,2,5,2,3,2,397,2,31,2,3,2,5,2,13,2,3,2,61,2,2731,2,3,2,17,2,7,2,3,2,89,2,5,2,3,2,23,2,11,2,3,2,5,2,67,2,3,2,3011,2,79,2,3,2,7,2,643,2,3,2,11,2,5] a11092009844569 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009844761 : Nat.primeCounting 11092009844761=Nat.primeCounting 11092009835083+339 :=
  extend primeTable table_valid 11092009835083 11092009844665 11092009844761 336 339 [2,3,2,13,2,7,2,3,2,5,2,0,2,3,2,59,2,281,2,3,2,479,2,151,2,3,2,677,2,5,2,3,2,7,2,53,2,3,2,5,2,11,2,3,2,15809,2,7,2,3,2,43,2,1381,2,3,2,971,2,5,2,3,2,11,2,23,2,3,2,5,2,2633,2,3,2,7,2,61,2,3,2,13,2,0,2,3,2,2994169,2,5,2,3,2,0,2,47] a11092009844665 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009844857 : Nat.primeCounting 11092009844857=Nat.primeCounting 11092009835083+343 :=
  extend primeTable table_valid 11092009835083 11092009844761 11092009844857 339 343 [2,3,2,5,2,0,2,3,2,0,2,11,2,3,2,23,2,0,2,3,2,7,2,5,2,3,2,19,2,283,2,3,2,5,2,7,2,3,2,313153,2,41,2,3,2,53,2,157429,2,3,2,29,2,5,2,3,2,0,2,673,2,3,2,5,2,19,2,3,2,17,2,13327,2,3,2,9787,2,7,2,3,2,191,2,5,2,3,2,1187,2,13,2,3,2,5,2,37] a11092009844761 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009844953 : Nat.primeCounting 11092009844953=Nat.primeCounting 11092009835083+345 :=
  extend primeTable table_valid 11092009835083 11092009844857 11092009844953 343 345 [2,3,2,11,2,443,2,3,2,7,2,23,2,3,2,0,2,5,2,3,2,2749,2,7,2,3,2,5,2,131,2,3,2,331,2,73,2,3,2,463,2,17,2,3,2,13,2,5,2,3,2,7,2,227,2,3,2,5,2,59,2,3,2,31,2,7,2,3,2,11,2,13,2,3,2,17,2,5,2,3,2,163,2,19,2,3,2,5,2,0,2,3,2,7,2,101] a11092009844857 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009845049 : Nat.primeCounting 11092009845049=Nat.primeCounting 11092009835083+347 :=
  extend primeTable table_valid 11092009835083 11092009844953 11092009845049 345 347 [2,3,2,277,2,467,2,3,2,5351,2,5,2,3,2,79,2,11,2,3,2,5,2,107,2,3,2,13,2,31,2,3,2,29,2,89,2,3,2,7,2,5,2,3,2,109,2,17,2,3,2,5,2,7,2,3,2,0,2,103,2,3,2,19,2,53,2,3,2,97,2,5,2,3,2,342131,2,0,2,3,2,5,2,11,2,3,2,143113,2,47,2,3,2,1138733,2,7] a11092009844953 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009845145 : Nat.primeCounting 11092009845145=Nat.primeCounting 11092009835083+350 :=
  extend primeTable table_valid 11092009835083 11092009845049 11092009845145 347 350 [2,3,2,23,2,5,2,3,2,11,2,43,2,3,2,5,2,41953,2,3,2,353,2,0,2,3,2,7,2,37,2,3,2,572417,2,5,2,3,2,420769,2,7,2,3,2,5,2,9173,2,3,2,3499,2,11,2,3,2,31,2,61,2,3,2,3461,2,5,2,3,2,7,2,0,2,3,2,5,2,79,2,3,2,19,2,7,2,3,2,13,2,83,2,3,2,0,2,5] a11092009845049 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009845241 : Nat.primeCounting 11092009845241=Nat.primeCounting 11092009835083+352 :=
  extend primeTable table_valid 11092009835083 11092009845145 11092009845241 350 352 [2,3,2,131,2,263,2,3,2,5,2,5557,2,3,2,7,2,13,2,3,2,71,2,11,2,3,2,91423,2,5,2,3,2,0,2,1993,2,3,2,5,2,13913,2,3,2,11,2,113,2,3,2,241,2,1499,2,3,2,7,2,5,2,3,2,157,2,1093,2,3,2,5,2,7,2,3,2,0,2,617,2,3,2,37,2,211,2,3,2,43,2,5,2,3,2,17,2,13] a11092009845145 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009845337 : Nat.primeCounting 11092009845337=Nat.primeCounting 11092009835083+356 :=
  extend primeTable table_valid 11092009835083 11092009845241 11092009845337 352 356 [2,3,2,5,2,434981,2,3,2,0,2,0,2,3,2,11,2,7,2,3,2,0,2,5,2,3,2,10567,2,59,2,3,2,5,2,29,2,3,2,137,2,19,2,3,2,7,2,0,2,3,2,13,2,5,2,3,2,2314373,2,7,2,3,2,5,2,17,2,3,2,2377,2,80669,2,3,2,67,2,13,2,3,2,11,2,5,2,3,2,7,2,73,2,3,2,5,2,53] a11092009845241 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11092009845407 : Nat.primeCounting 11092009845407=Nat.primeCounting 11092009835083+359 :=
  extend primeTable table_valid 11092009835083 11092009845337 11092009845407 356 359 [2,3,2,17,2,7,2,3,2,0,2,3229,2,3,2,61,2,5,2,3,2,19,2,603257,2,3,2,5,2,11,2,3,2,7,2,431,2,3,2,41,2,193,2,3,2,929,2,5,2,3,2,11,2,0,2,3,2,5,2,13,2,3,2,9437,2,389,2,3,2,0] a11092009845337 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a30110134441993 : Nat.primeCounting 30110134441993=Nat.primeCounting 30110134441897+5 :=
  extend primeTable table_valid 30110134441897 30110134441897 30110134441993 0 5 [2,3,2,97,2,491,2,3,2,13,2,23,2,3,2,29,2,5,2,3,2,7,2,431297,2,3,2,5,2,31,2,3,2,0,2,7,2,3,2,11,2,0,2,3,2,19,2,5,2,3,2,199,2,0,2,3,2,5,2,67,2,3,2,7,2,17,2,3,2,193757,2,6977,2,3,2,0,2,5,2,3,2,383,2,11,2,3,2,5,2,37,2,3,2,0,2,75577] a30110134441897 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a30110134442089 : Nat.primeCounting 30110134442089=Nat.primeCounting 30110134441897+9 :=
  extend primeTable table_valid 30110134441897 30110134441993 30110134442089 5 9 [2,3,2,17,2,0,2,3,2,7,2,5,2,3,2,389,2,13,2,3,2,5,2,7,2,3,2,5897,2,5981,2,3,2,47,2,29,2,3,2,137399,2,5,2,3,2,0,2,563,2,3,2,5,2,11,2,3,2,31,2,0,2,3,2,19,2,7,2,3,2,13,2,5,2,3,2,11,2,331,2,3,2,5,2,197,2,3,2,73,2,0,2,3,2,7,2,13] a30110134441993 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a30110134442137 : Nat.primeCounting 30110134442137=Nat.primeCounting 30110134441897+12 :=
  extend primeTable table_valid 30110134441897 30110134442089 30110134442137 9 12 [2,3,2,23,2,5,2,3,2,17,2,7,2,3,2,5,2,19259,2,3,2,0,2,11,2,3,2,311,2,422287,2,3,2,53,2,5,2,3,2,7,2,0,2,3,2,5,2,0] a30110134442089 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a30110134442233 : Nat.primeCounting 30110134442233=Nat.primeCounting 30110134441897+14 :=
  extend primeTable table_valid 30110134441897 30110134442137 30110134442233 12 14 [2,3,2,13,2,7,2,3,2,1910651,2,3061,2,3,2,103,2,5,2,3,2,0,2,828379,2,3,2,5,2,13,2,3,2,7,2,1451423,2,3,2,163,2,11,2,3,2,643,2,5,2,3,2,229,2,827,2,3,2,5,2,19763,2,3,2,11,2,29,2,3,2,0,2,19,2,3,2,7,2,5,2,3,2,13,2,41,2,3,2,5,2,7,2,3,2,23,2,5689] a30110134442137 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a30110134442287 : Nat.primeCounting 30110134442287=Nat.primeCounting 30110134441897+16 :=
  extend primeTable table_valid 30110134441897 30110134442233 30110134442287 14 16 [2,3,2,31,2,251,2,3,2,107269,2,5,2,3,2,787,2,131,2,3,2,5,2,271,2,3,2,29,2,401,2,3,2,11,2,7,2,3,2,12409,2,5,2,3,2,0,2,89,2,3,2,5,2,0] a30110134442233 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a30110134442383 : Nat.primeCounting 30110134442383=Nat.primeCounting 30110134441897+20 :=
  extend primeTable table_valid 30110134441897 30110134442287 30110134442383 16 20 [2,3,2,0,2,101,2,3,2,7,2,31,2,3,2,17,2,5,2,3,2,47,2,7,2,3,2,5,2,397,2,3,2,30949,2,13,2,3,2,157,2,557,2,3,2,11,2,5,2,3,2,7,2,0,2,3,2,5,2,199,2,3,2,16573,2,7,2,3,2,37,2,67,2,3,2,0,2,5,2,3,2,23,2,17,2,3,2,5,2,11,2,3,2,7,2,0] a30110134442287 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a30110134442479 : Nat.primeCounting 30110134442479=Nat.primeCounting 30110134441897+22 :=
  extend primeTable table_valid 30110134441897 30110134442383 30110134442479 20 22 [2,3,2,71,2,263,2,3,2,1196959,2,5,2,3,2,11,2,13,2,3,2,5,2,151,2,3,2,61,2,1873,2,3,2,158749,2,124231,2,3,2,7,2,5,2,3,2,0,2,37,2,3,2,5,2,7,2,3,2,53,2,11,2,3,2,0,2,44053,2,3,2,13,2,5,2,3,2,89,2,23,2,3,2,5,2,41,2,3,2,197,2,17,2,3,2,1129,2,7] a30110134442383 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a30110134442575 : Nat.primeCounting 30110134442575=Nat.primeCounting 30110134441897+24 :=
  extend primeTable table_valid 30110134441897 30110134442479 30110134442575 22 24 [2,3,2,59,2,5,2,3,2,5209,2,0,2,3,2,5,2,47,2,3,2,521,2,163,2,3,2,7,2,11,2,3,2,19,2,5,2,3,2,73,2,7,2,3,2,5,2,173,2,3,2,11,2,61,2,3,2,1431751,2,457,2,3,2,162593,2,5,2,3,2,7,2,19,2,3,2,5,2,13,2,3,2,10391,2,7,2,3,2,0,2,79,2,3,2,43,2,5] a30110134442479 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a30110134442671 : Nat.primeCounting 30110134442671=Nat.primeCounting 30110134441897+28 :=
  extend primeTable table_valid 30110134441897 30110134442575 30110134442671 24 28 [2,3,2,37,2,167,2,3,2,5,2,16547,2,3,2,7,2,449,2,3,2,11,2,23,2,3,2,463,2,5,2,3,2,13,2,139,2,3,2,5,2,2861,2,3,2,0,2,0,2,3,2,19,2,257,2,3,2,7,2,5,2,3,2,0,2,11,2,3,2,5,2,7,2,3,2,1237,2,37,2,3,2,154747,2,43,2,3,2,11,2,5,2,3,2,0,2,31] a30110134442575 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a30110134442767 : Nat.primeCounting 30110134442767=Nat.primeCounting 30110134441897+35 :=
  extend primeTable table_valid 30110134441897 30110134442671 30110134442767 28 35 [2,3,2,5,2,17,2,3,2,0,2,2237,2,3,2,13,2,7,2,3,2,0,2,5,2,3,2,0,2,0,2,3,2,5,2,11,2,3,2,17,2,13,2,3,2,7,2,59,2,3,2,593,2,5,2,3,2,11,2,7,2,3,2,5,2,23,2,3,2,19,2,132403,2,3,2,0,2,0,2,3,2,15901,2,5,2,3,2,7,2,67,2,3,2,5,2,0] a30110134442671 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end WindowRanks

namespace WindowRanks

end WindowRanks

namespace WindowRanks

end WindowRanks

namespace LocalRankWindows

private theorem prepend_window {count : ℕ → ℕ} {anchor q d : ℕ} {rest : List (ℕ × ℕ)}
    (h : count q = count anchor + d)
    (tail : ∀ t ∈ rest, count t.1 = count anchor + t.2) :
    ∀ t ∈ (q,d)::rest, count t.1 = count anchor + t.2 := by
  intro t ht
  rcases List.mem_cons.mp ht with hq | hr
  · subst t
    exact h
  · exact tail t hr

private theorem window25 (count : ℕ → ℕ)
    (h0 : count 204778727327 = count 204778727327 + 0)
    (h1 : count 204778727627 = count 204778727327 + 12)
    (h2 : count 204778727677 = count 204778727327 + 15)
    (h3 : count 204778727977 = count 204778727327 + 28)
    (h4 : count 204778728127 = count 204778727327 + 34)
    (h5 : count 204778728577 = count 204778727327 + 51)
    (h6 : count 204778728677 = count 204778727327 + 56)
    (h7 : count 204778729427 = count 204778727327 + 83)
    : ∀ t ∈ ([(204778727327,0), (204778727627,12), (204778727677,15), (204778727977,28), (204778728127,34), (204778728577,51), (204778728677,56), (204778729427,83)] : List (ℕ × ℕ)), count t.1 = count 204778727327 + t.2 := by
  exact prepend_window (count:=count) (anchor:=204778727327) (q:=204778727327) (d:=0) h0 (prepend_window (count:=count) (anchor:=204778727327) (q:=204778727627) (d:=12) h1 (prepend_window (count:=count) (anchor:=204778727327) (q:=204778727677) (d:=15) h2 (prepend_window (count:=count) (anchor:=204778727327) (q:=204778727977) (d:=28) h3 (prepend_window (count:=count) (anchor:=204778727327) (q:=204778728127) (d:=34) h4 (prepend_window (count:=count) (anchor:=204778727327) (q:=204778728577) (d:=51) h5 (prepend_window (count:=count) (anchor:=204778727327) (q:=204778728677) (d:=56) h6 (prepend_window (count:=count) (anchor:=204778727327) (q:=204778729427) (d:=83) h7 ((by simp)))))))))

private theorem window26 (count : ℕ → ℕ)
    (h0 : count 555157672301 = count 555157672301 + 0)
    (h1 : count 555157672717 = count 555157672301 + 18)
    (h2 : count 555157673003 = count 555157672301 + 26)
    (h3 : count 555157673159 = count 555157672301 + 34)
    (h4 : count 555157673237 = count 555157672301 + 36)
    (h5 : count 555157673263 = count 555157672301 + 37)
    : ∀ t ∈ ([(555157672301,0), (555157672717,18), (555157673003,26), (555157673159,34), (555157673237,36), (555157673263,37)] : List (ℕ × ℕ)), count t.1 = count 555157672301 + t.2 := by
  exact prepend_window (count:=count) (anchor:=555157672301) (q:=555157672301) (d:=0) h0 (prepend_window (count:=count) (anchor:=555157672301) (q:=555157672717) (d:=18) h1 (prepend_window (count:=count) (anchor:=555157672301) (q:=555157673003) (d:=26) h2 (prepend_window (count:=count) (anchor:=555157672301) (q:=555157673159) (d:=34) h3 (prepend_window (count:=count) (anchor:=555157672301) (q:=555157673237) (d:=36) h4 (prepend_window (count:=count) (anchor:=555157672301) (q:=555157673263) (d:=37) h5 ((by simp)))))))

private theorem window29 (count : ℕ → ℕ)
    (h0 : count 11092009835083 = count 11092009835083 + 0)
    (h1 : count 11092009835779 = count 11092009835083 + 30)
    (h2 : count 11092009837229 = count 11092009835083 + 85)
    (h3 : count 11092009837577 = count 11092009835083 + 98)
    (h4 : count 11092009838389 = count 11092009835083 + 129)
    (h5 : count 11092009838737 = count 11092009835083 + 140)
    (h6 : count 11092009839259 = count 11092009835083 + 153)
    (h7 : count 11092009839433 = count 11092009835083 + 160)
    (h8 : count 11092009840651 = count 11092009835083 + 207)
    (h9 : count 11092009841347 = count 11092009835083 + 236)
    (h10 : count 11092009842449 = count 11092009835083 + 275)
    (h11 : count 11092009842971 = count 11092009835083 + 290)
    (h12 : count 11092009843087 = count 11092009835083 + 294)
    (h13 : count 11092009843609 = count 11092009835083 + 311)
    (h14 : count 11092009845407 = count 11092009835083 + 359)
    : ∀ t ∈ ([(11092009835083,0), (11092009835779,30), (11092009837229,85), (11092009837577,98), (11092009838389,129), (11092009838737,140), (11092009839259,153), (11092009839433,160), (11092009840651,207), (11092009841347,236), (11092009842449,275), (11092009842971,290), (11092009843087,294), (11092009843609,311), (11092009845407,359)] : List (ℕ × ℕ)), count t.1 = count 11092009835083 + t.2 := by
  exact prepend_window (count:=count) (anchor:=11092009835083) (q:=11092009835083) (d:=0) h0 (prepend_window (count:=count) (anchor:=11092009835083) (q:=11092009835779) (d:=30) h1 (prepend_window (count:=count) (anchor:=11092009835083) (q:=11092009837229) (d:=85) h2 (prepend_window (count:=count) (anchor:=11092009835083) (q:=11092009837577) (d:=98) h3 (prepend_window (count:=count) (anchor:=11092009835083) (q:=11092009838389) (d:=129) h4 (prepend_window (count:=count) (anchor:=11092009835083) (q:=11092009838737) (d:=140) h5 (prepend_window (count:=count) (anchor:=11092009835083) (q:=11092009839259) (d:=153) h6 (prepend_window (count:=count) (anchor:=11092009835083) (q:=11092009839433) (d:=160) h7 (prepend_window (count:=count) (anchor:=11092009835083) (q:=11092009840651) (d:=207) h8 (prepend_window (count:=count) (anchor:=11092009835083) (q:=11092009841347) (d:=236) h9 (prepend_window (count:=count) (anchor:=11092009835083) (q:=11092009842449) (d:=275) h10 (prepend_window (count:=count) (anchor:=11092009835083) (q:=11092009842971) (d:=290) h11 (prepend_window (count:=count) (anchor:=11092009835083) (q:=11092009843087) (d:=294) h12 (prepend_window (count:=count) (anchor:=11092009835083) (q:=11092009843609) (d:=311) h13 (prepend_window (count:=count) (anchor:=11092009835083) (q:=11092009845407) (d:=359) h14 ((by simp))))))))))))))))

private theorem window30 (count : ℕ → ℕ)
    (h0 : count 30110134441897 = count 30110134441897 + 0)
    (h1 : count 30110134442137 = count 30110134441897 + 12)
    (h2 : count 30110134442287 = count 30110134441897 + 16)
    (h3 : count 30110134442767 = count 30110134441897 + 35)
    : ∀ t ∈ ([(30110134441897,0), (30110134442137,12), (30110134442287,16), (30110134442767,35)] : List (ℕ × ℕ)), count t.1 = count 30110134441897 + t.2 := by
  exact prepend_window (count:=count) (anchor:=30110134441897) (q:=30110134441897) (d:=0) h0 (prepend_window (count:=count) (anchor:=30110134441897) (q:=30110134442137) (d:=12) h1 (prepend_window (count:=count) (anchor:=30110134441897) (q:=30110134442287) (d:=16) h2 (prepend_window (count:=count) (anchor:=30110134441897) (q:=30110134442767) (d:=35) h3 ((by simp)))))

end LocalRankWindows

set_option maxRecDepth 5000 in
theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R2.H4 := by
  refine ⟨?_,?_,?_,?_⟩
  · exact LocalRankWindows.window25 Nat.primeCounting
      WindowRanks.a204778727327 WindowRanks.a204778727627 WindowRanks.a204778727677 WindowRanks.a204778727977 WindowRanks.a204778728127 WindowRanks.a204778728577 WindowRanks.a204778728677 WindowRanks.a204778729427
  · exact LocalRankWindows.window26 Nat.primeCounting
      WindowRanks.a555157672301 WindowRanks.a555157672717 WindowRanks.a555157673003 WindowRanks.a555157673159 WindowRanks.a555157673237 WindowRanks.a555157673263
  · exact LocalRankWindows.window29 Nat.primeCounting
      WindowRanks.a11092009835083 WindowRanks.a11092009835779 WindowRanks.a11092009837229 WindowRanks.a11092009837577 WindowRanks.a11092009838389 WindowRanks.a11092009838737 WindowRanks.a11092009839259 WindowRanks.a11092009839433 WindowRanks.a11092009840651 WindowRanks.a11092009841347 WindowRanks.a11092009842449 WindowRanks.a11092009842971 WindowRanks.a11092009843087 WindowRanks.a11092009843609 WindowRanks.a11092009845407
  · exact LocalRankWindows.window30 Nat.primeCounting
      WindowRanks.a30110134441897 WindowRanks.a30110134442137 WindowRanks.a30110134442287 WindowRanks.a30110134442767
