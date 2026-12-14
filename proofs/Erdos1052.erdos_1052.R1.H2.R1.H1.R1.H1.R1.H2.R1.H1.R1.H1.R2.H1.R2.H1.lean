import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2

/-! An exhaustive bound on odd indices in the four-threes case of #52040. -/
/- ## OddIndexData -/


/- Least-step interface for the odd-index balance of PR #52040 H1. -/

namespace OddIndexData

/-- The six primes that the reduction removes from `T`. -/
def excl : Finset ℕ := {7, 17, 67, 83, 331, 661}

def weight (X : Finset ℕ) : ℚ := ∏ p ∈ X, (1 + 1/(p:ℚ))

/-- The primes of `K` that divide no shift `r + 1` with `r ∈ K`. -/
def tops (K : Finset ℕ) : Finset ℕ := K.filter (fun t => ∀ p ∈ K, ¬ t ∣ p+1)

/-- The ternary budget spent by the shifts of `K`. -/
def spent (K : Finset ℕ) : ℕ := ∑ p ∈ K, (p+1).factorization 3

/-- The search envelope stays above the floor `3^v / (2^s (1 + 2^-bits))`. -/
def Gap (s v bits : ℕ) (X : Finset ℕ) : Prop :=
  ∀ K ⊆ X, ∀ N : ℕ, 4 ≤ N → N < 2^bits → (∀ p ∈ X \ K, N < p) →
    (3:ℚ)^v * 2^bits < 2^s * (2^bits + 1) *
      (weight K * (((N:ℚ)+2)/N)^(tops K).card * (((N:ℚ)+2)/((N:ℚ)-2))^(v - spent K))

/-- The least-step interface. -/
structure Steps (s v bits : ℕ) (X : Finset ℕ) : Prop where
  prime : ∀ p ∈ X, p.Prime ∧ 3 < p ∧ p ∉ excl
  upper : 2^s * weight X < 3^v
  least : ∀ K ⊆ X, ∀ p ∈ X \ K, (∀ t ∈ K, t < p) → (∀ t ∈ X \ K, p ≤ t) → p < 2^bits →
    ∃ j w : ℕ, 1 ≤ j ∧ spent K + w + 1 ≤ v ∧ ∃ U ⊆ tops K, p+1 = 2^j * 3^w * ∏ t ∈ U, t

/-- What the kernel certificate proves for one `(s, v, bits)`. -/
def Finite (s v bits : ℕ) : Prop := ∀ X : Finset ℕ, Steps s v bits X → Gap s v bits X → False

end OddIndexData

/- ## OddIndexFactorHints -/

/- Composite hints for odd-index weight search. Each rejection checks a proper gcd. -/

namespace OddIndexFactorHints

def compatible (r witness : Nat) : Bool :=
  let d := Nat.gcd r witness
  Nat.beq d 1 || Nat.beq d r

private def table0w : List Nat := [42, 23, 49, 26, 30, 35, 36, 30, 30, 33, 28, 31, 30, 38, 31, 45, 29, 28, 33, 20, 32, 38, 36, 32, 30, 28, 34, 38, 43, 28, 26, 48]

private def table0 (r : Nat) : Nat :=
  let slot := r % 1021
  let word := slot / 32
  let w := table0w.getD word 49
  let data : Nat :=
    if Nat.blt word 16 then
      if Nat.blt word 8 then
        if Nat.blt word 4 then
          if Nat.blt word 2 then
            if Nat.blt word 1 then
              0x400000007510000000095c0000000001000002337be213674cd9b000000000040000000001000000003a400000002950000000000c0000000afb000000003a40000000001000000000040000000eb10000000000c0000000001000001cc5f40000745a5f0000000000400000000030000000000400000000250000000000400000250c70000002a11c00000000010000000000c1dcf166e3d0000000000400000003fd
            else
              0x20000040004e80000100022a17af740000180000100487a00000703eb5800001000106000004000008ca9cf00000600000400c9980000100012a000004002d38007450000068258a4001748000890069be00000400071800371
          else
            if Nat.blt word 3 then
              0x36ee0800000000029e2eb04f6c04ce00000000044d00000000000380000000134a400000000016a00000000013900000000000180000000000040000000006c2000000000001000000034319800000001a80c00000002bb5e001087688c5d000000000009800000000043400000000021a00000000013d0000000760e6800000000399c00000000000200000000005900000000065d800000000000400000000000200000000025700000001e6cf8000000004e7c00000000000a000000000097
            else
              0x81cc7ff31001dfe40000010001e0c41a3f500000040000ad000001c00010f000000400000100de29c0000010000004000001000020c000003000000400000100a92d40000010009064000c1700000040003fb00000071a5f13003a814000001000000400014b
        else
          if Nat.blt word 6 then
            if Nat.blt word 5 then
              0xb094000000101b9d12400000e30000000400000010000000400000e30000117fdffa04b00000004000100500000be4000067f000000040000001000000dc000299f0000000c00000b3000000040000041000017ec0000001000000040038f390000027400000290000000400000b5000000040000c25
            else
              0x22a000000004000007c580000358d0000000160000036040000000280000000100000002a000a5bbb400000b1c8000293ef92665053a00000038c000000018000000010000106a20000006440006cf128000043af0000001c60000000040000000080000944d000009d7e000000004000000008000000010000048ce000000c04001584aa800000001
          else
            if Nat.blt word 7 then
              0x5fcb0000004b10012ea5d7000008c450000001150000000030000001b700000000109b66414f00000067f0016227250000000010000003010000000010000000010000000010000043cf0000003130000000039323048ad00000000100000055100000000100000028700000038f008058089000000001000000001000000001000000761000000001000000001
            else
              0xc0000001005035640000001000000040000683000000740000107ad3c351c00000010000000400000010000000400050450000022c2d9d2530000124400002410000000400000010000003c000023b0000000400000010000000c0000001000000040000001000000040000001000000040000001
      else
        if Nat.blt word 12 then
          if Nat.blt word 10 then
            if Nat.blt word 9 then
              0xc6b82c0000001000002740000001000002240056557000000040000a7f000016cc000000101d5cf24000000100033a6c00000010000000c000000100000e5c00000010000000400005cb0000074f8b5e1e500000d1c00000ad0000031c00000b300255c3c0000001001075bc00000015de1757c0000001
            else
              0x580000000400000002000000010000000080000041e165fc52e0000000b00000000800000004000014a600000001000000ad80000000400000002000000c501b56feb8001c133c000000020000017f000000008000000040000013a0001408f0000000080000000400000002000000c500000000800000dbc00000002003ff4cd
          else
            if Nat.blt word 11 then
              0x11d100000010000001d2ef1010000001000000b0002e7d0000bdb0000001000021d00001df0000ffb0000001000000100000010000001000000100012cd00018ad000000100000d3000000100002a500000b301c23b300000010309c61000010f0000001051f2a10165cff000035f
            else
              0x60a000000140000001800009a9000000020000063400000008000015d001f65e20001fad7bcf83b88001fab90000165e0053be1c2415fc68000011500000a120000000400195a780000007000186fe000000040000000800000010000000200001f4c000000180000335056729f60000298c00000008000013d
        else
          if Nat.blt word 14 then
            if Nat.blt word 13 then
              0x4000000f000012c42eea7a10000001400001df00021a540002e8d003ee594000568305a70b1c00000c7000000040023bfd0000229400000ad0000000403c3fab980b5b84000000d0000179c0020ecf00000c4c01c268f0000074c0003289050591bc4570ee500000dc40000001000004cc00000e5
            else
              0x400000000100000635d4000000001000000020c000002411000000000c00000033b000000172c0000002f3000224acac0000000010000000004000056305000eadff2400000d84dd71349534c00000028f000000031400000000100023bef34000000001000000043c00000004300000248bc00826f0e100000000140000000010000000b4c0000000010000aa899c000000001
          else
            if Nat.blt word 15 then
              0x3a78e0000000400076f88000c01f0000027a0004501c010f440c49a4e530000015a0000237400000038000000100000016000000040000000d20eec1d00907d620000142c00000008000044d0000000200000004000000080002623000000020000000c0000000803bb9f700000002000000040000000800328eb
            else
              0x1902ef800000000004000000000060000000000100000000000800000000004000000033da00000000001000000006088000000307c40000000014e0000000000100000000000800000000004000000000020000000000100000000000800000000004000000012e20000000016f00000000080cd28cd5e8f7c00000000002000000001010000000000080000000031c0000000000200000000001000000000b3800000000004000000011b60000001239b
    else
      if Nat.blt word 24 then
        if Nat.blt word 20 then
          if Nat.blt word 18 then
            if Nat.blt word 17 then
              0x30d800000040006c4606f937700000008000000634c7682000000100000bf8000000400005f2000000114ed6558000000400000020000001000008d8000000400000020000dd3000df7180000004000000200000010000de88000000400041de000004f0000002801dee4c01554ca0ba0985
            else
              0x138271000000500000010000083000000100007ef00000010001c4f0000001000015d0000005000000100003b9000011bb68fbab016e9fb0001ca500000b50000001000000102e59e300000010000001000012500000130000001000001d00000010001e01000000100047ed0000239
          else
            if Nat.blt word 19 then
              0x800000004000000020000032bb759272d800000004001a7d5a0000284900000000b6d5a1f8c00000002000001610020804c8002189c4000000020000000500000000803e03a14000000020000000100000007800000004000000020000000100001acd8000000040000000600536357008ddeff80000000400000ea200000001
            else
              0x1000010021f0010f001190000100001000012747b000051095b0009d000030000300001002bb000010044f836950000100001000bf00001000010000100133083410000700001002d305ab700001
        else
          if Nat.blt word 22 then
            if Nat.blt word 21 then
              0x100000241000000d300000001000009d900000001000083ed000000030000000100f462e5000000010000000b002d0d4b00000001000000010000000100000001aa88f4d900000001000000010000018500000001000000050006e5b51022b78d000000012a2a48cb00000001000000010000000100038e4500000f6b
            else
              0x63400003091300000000040000000350000000004000057605000000000400000000100000000040000000010000000004001ca30ed00000000040000002b300001b1a8c0000000010000000007090e631dd00002d6334000000001000001f5bc0000000010000001f84000000001000000001400000000100000007f40000001af00000000040000000010000000004000034697
          else
            if Nat.blt word 23 then
              0x100000000100000000100000031d00156c3070000009370000007b900000000100000000100000000100000032b00000e0050000000010000000010003ce2dd0000000010000000b500000015b00000001f00000ae9b00000000f00000315d000000001000000001000000001eda2133c100001379b00001907900001ffd90000004c7000006a410000002f5
            else
              0xd0000000300000001000010f300000ed90000000100000001000000010149944f000006bf00000001000141c30000000100006fd3000002f1000000010ca0f2b30003767b0048940700000001000002ab000000030000000100000107001282510000000193202ae9000002b300000001000000010000000100000001
      else
        if Nat.blt word 28 then
          if Nat.blt word 26 then
            if Nat.blt word 25 then
              0x1940000f430000000400000010000008c0000001000000040000001000009440000b9b0000000400000010000000c00076690000f50c00000010000000400000d3000044b4000c77b000000040e343cf000080a400013d5000172540000001000032fc000000100000dcc000000100000b8f808bbb7
            else
              0x10000001000016ff10ca690001a6900000010002ac70000001000b633102746d0000001003a211000000100000f100000c100000a30144b4d000041b772763900000010001f67000000100000013b84b45000000100001cf4d4584100000f100003470000001000000100002e7
          else
            if Nat.blt word 27 then
              0xc00001145000eb864c0000000100000025c000000010000000040eadbc490000004dc0000000100000280c0000000100000007c00000a1f0000000040000000100000000400000001000000004000000010000000040000000100000001678b3b11b00000000400006bc5761b3ae3400000097000001114000e4d3300000028c00000005
            else
              0x4000000001000000000400000000f0000000004000000107000000742665be7c6310000000004000004e53000000374c000024e4d0170f965c4000000001000000073c00000000100000083e40000005b3000000220c0000000ad000000000400000000100024999f40000001bb00005b663c00000000100000000040000478af000000ae340000000030000000004000000001
        else
          if Nat.blt word 30 then
            if Nat.blt word 29 then
              0x8bf9ac20000000e5d40000000000800000000010000000000600000000004000000000280000000e59000000000036271c75700400000000008000010861700000000006000000003bc000000000580000000001000000044560000000046c00000003f58000000000500001c73e360000000000400b4cb2013800000000010000000059e000000008ec0000000000800000000e90000000000200000002944000016bfad8000004edaf
            else
              0x18728300001850000243000d0370000089000051b00003590000001000177b0000001000000101606d30000a57000000100000010000011ee47b6300000bf0000001000000100000010000001000f04900002e300003f5000000100000010000001000000100052eb0000001000000d
          else
            if Nat.blt word 31 then
              0x400580700042bc00090b0000004000001000000400000100004e4148721000037c000001000000400000100003c4002f4b00b1794000001000034c001679012ee0c0000010008cbc0249250000004000001be8688c0001b7000271c000005000000c000001
            else
              0x10000000024df000000006b23000000019561000000000005000000000bdb00000008a45b00000000000500000000000300000000071f00000000008b000000000089e8e23f969315000000000001000000006803000000000001000000002f83000000000003000000027e7d00000000000500000000000100000000005900000000014b000000005be3000000000167000000000001000000000001000000000001000000000001
  (data >>> (w * (slot % 32))) % Nat.pow 2 w

private def t1a : Nat :=
  454086624460063511464984254936031011189294057512315937409637584344757371137

private def table1 (r : Nat) : Nat :=
  let slot := r % 251
  let word := slot / 32
  let data : Nat :=
    if Nat.blt word 4 then
      if Nat.blt word 2 then
        if Nat.blt word 1 then
          t1a
        else
          t1a
      else
        if Nat.blt word 3 then
          t1a
        else
          t1a
    else
      if Nat.blt word 6 then
        if Nat.blt word 5 then
          t1a
        else
          454086624460063515093933695706455827781859817804248084218811825675527323905
      else
        if Nat.blt word 7 then
          t1a
        else
          412989379092381124305560892877138950270176844708035730409062657
  (data >>> (8 * (slot % 32))) % 256

def keep (r : Nat) : Bool :=
  compatible r 2007238469666518094547220599513022568322942623865 &&
  compatible r (table0 r) &&
  compatible r (table1 r)

end OddIndexFactorHints

/- ## OddIndexFactorSound -/


/- The contents of the lookup tables are arbitrary. A proper gcd certifies every rejection. -/

namespace OddIndexFactorHints

theorem compatible_of_prime {p : ℕ} (hp : p.Prime) (witness : ℕ) : compatible p witness = true := by
  have hd := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p witness)
  rcases hd with h | h <;> simp [compatible, h]

theorem keep_of_prime {p : ℕ} (hp : p.Prime) : keep p = true := by
  simp [keep, compatible_of_prime hp]

end OddIndexFactorHints


/- ## OddIndexFast -/

/-
# The odd-index least-unseen search, written for the kernel

Adapted from `../e1052_ternary_k3/TernaryFast.lean`, with one more allowed power of 3
at each least-step node: `w < v - sp`. The evaluator uses:

* Recursion uses explicit `Nat.rec`/`List.rec` instead of compiled structural recursion
  (`brecOn`), which costs about 5× more per kernel step.
* Arithmetic and comparisons call `Nat.add`, `Nat.mul`, `Nat.ble`, … directly. Each
  instance-based `+`, `*`, … costs several delta steps before the GMP fast path.
* Branches are `Bool.rec` (`sel`).
* Eligibility is a pluggable filter `keep` that must accept every prime. The whole query sits behind
  `eligibleLit`, so a repeated value costs one whnf-cache hit.
* Tops ascend. The subset scan stops at the first top that is too large, and each row
  `w0·2^i` is visited only inside the window, through `Nat.log2`.
* Enumeration and the child checks are fused in continuation-passing style (`every`), with no
  candidate list.
* The window ends at `N_lin + N_lin/64 + 16`, which needs one envelope evaluation. `N_lin`
  bounds the envelope crossing from below, so candidates under it skip the cut test. The
  children are still exactly the candidates `p` up to the true crossing, as before.
* Chunks consult their frontier only at their own root (`chunk`).

Everything is `noncomputable`: the code generator does not support `Bool.rec`/`List.rec`.
`replay.py` replays the search outside Lean in the same visit order, and `plan.py` writes the
chunk files.
-/

namespace OddIndexFast

noncomputable section

/-- A node `(num, den, tops, H, sp)`. -/
abbrev State := Nat × Nat × List Nat × Nat × Nat

/-- Above 3, outside the six exclusions, and accepted by a prime-safe filter. -/
def eligible (keep : Nat → Bool) (r : Nat) : Bool :=
  (Bool.rec (motive := fun _ => _) false ((Bool.rec (motive := fun _ => _) ((Bool.rec (motive := fun _ => _) ((Bool.rec (motive := fun _ => _) ((Bool.rec (motive := fun _ => _) ((Bool.rec (motive := fun _ => _) ((Bool.rec (motive := fun _ => _) ((Bool.rec (motive := fun _ => _) (keep r) false (Nat.beq r 661))) false (Nat.beq r 331))) false (Nat.beq r 83))) false (Nat.beq r 67))) false (Nat.beq r 17))) false (Nat.beq r 7))) (keep r) (Nat.blt 661 r))) (Nat.blt 3 r))

/-- `eligible` behind a match on its argument (see the module doc). The kernel caches `whnf`
only at its entry points, such as the major premise of a recursor, so the whole query sits in
one: a repeat costs a cache hit, not a re-run of `eligible` and `keep`. -/
def eligibleLit (keep : Nat → Bool) (r : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) false
    (fun n _ => (Bool.rec (motive := fun _ => _) false true (eligible keep (Nat.succ n)))) r

/-- `num/den · ((N+2)/N)^T · ((N+2)/(N-2))^f < 3^v / (2^s (1 + 2^-bits))`, cross-multiplied,
with `4 ≤ N`. -/
def upperLt (s v bits num den T f N : Nat) : Bool :=
  (Bool.rec (motive := fun _ => _) false (Nat.blt
      (Nat.mul (Nat.mul (Nat.mul num (Nat.pow (Nat.add N 2) T)) (Nat.pow (Nat.add N 2) f))
        (Nat.mul (Nat.pow 2 s) (Nat.add (Nat.pow 2 bits) 1)))
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.pow 3 v) (Nat.pow 2 bits)) den)
        (Nat.pow N T)) (Nat.pow (Nat.sub N 2) f))) (Nat.ble 4 N))

/-- The least `w0 * 2^a` above `D + 1`. -/
def start (D w0 : Nat) : Nat :=
  (Bool.rec (motive := fun _ => _) (Nat.mul w0 (Nat.pow 2 (Nat.succ (Nat.log2 (Nat.div (Nat.add D 1) w0))))) w0 (Nat.blt (Nat.add D 1) w0))

/-- How many of `w, 2w, 4w, …` are at most `N + 1`. -/
def count (N w : Nat) : Nat :=
  (Bool.rec (motive := fun _ => _) (Nat.succ (Nat.log2 (Nat.div (Nat.add N 1) w))) 0 (Nat.blt (Nat.add N 1) w))

/-- `visit` holds for the eligible ones of `w - 1, 2w - 1, …` (`f` of them), and then `k`.
`visit p g e`: the candidate `p`, with used tops `g` and 3-exponent `e`, is cut or its child
closes. -/
def emitW (keep : Nat → Bool) (visit : Nat → List Nat → Nat → Bool) (g : List Nat) (e : Nat)
    (f : Nat) : Nat → Bool → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool → Bool)
    (fun _ k => k)
    (fun _ ih w k =>
      (Bool.rec (motive := fun _ => _) (ih (Nat.mul 2 w) k) ((Bool.rec (motive := fun _ => _) false (ih (Nat.mul 2 w) k) (visit (Nat.sub w 1) g e))) (eligibleLit keep (Nat.sub w 1))))
    f

/-- Row `w0 · 2^i` inside `D + 1 < w ≤ N + 1`, then `k`. -/
def emitR (keep : Nat → Bool) (visit : Nat → List Nat → Nat → Bool) (D N : Nat) (g : List Nat)
    (e w0 : Nat) (k : Bool) : Bool :=
  (fun w => emitW keep visit g e (count N w) w k) (start D w0)

/-- Rows for odd parts `m, 3m, 9m, …` with 3-exponents `e, e+1, …`: at most `f` of them, each
with `2m ≤ N + 1`; then `k`. -/
def emitV (keep : Nat → Bool) (visit : Nat → List Nat → Nat → Bool) (D N : Nat) (g : List Nat)
    (f : Nat) : Nat → Nat → Bool → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool → Bool)
    (fun _ _ k => k)
    (fun _ ih e m k =>
      (Bool.rec (motive := fun _ => _) (emitR keep visit D N g e (Nat.mul 2 m) (ih (Nat.add e 1) (Nat.mul 3 m) k)) k (Nat.blt (Nat.add N 1) (Nat.mul 2 m))))
    f

/-- Rows for the nonempty sublists of the ascending tops, odd part `m` times their product; then
`k`. The first top with `2 m t > N + 1` ends the scan, since every later top is larger. -/
def comb (keep : Nat → Bool) (visit : Nat → List Nat → Nat → Bool) (D N b : Nat)
    (ts : List Nat) : Nat → List Nat → Bool → Bool :=
  List.rec (motive := fun _ => Nat → List Nat → Bool → Bool)
    (fun _ _ k => k)
    (fun t _ ih m g k =>
      (Bool.rec (motive := fun _ => _) (emitV keep visit D N (t :: g) b 0 (Nat.mul m t) (ih (Nat.mul m t) (t :: g) (ih m g k))) k (Nat.blt (Nat.add N 1) (Nat.mul 2 (Nat.mul m t)))))
    ts

/-- `visit` holds for every eligible candidate in `(D, N]` that uses fewer than `b` powers of 3. -/
def every (keep : Nat → Bool) (visit : Nat → List Nat → Nat → Bool) (tops : List Nat)
    (D N b : Nat) : Bool :=
  emitV keep visit D N [] b 0 1 (comb keep visit D N b tops 1 [] true)

def memNat (g : List Nat) (t : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => (Bool.rec (motive := fun _ => _) ih true (Nat.beq x t))) g

def lenL (ts : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) ts

/-- The child's tops `(tops \\ g) ++ [p]`; ascending, since `p` exceeds every top. -/
def update (tops g : List Nat) (p : Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [p] (fun t _ ih => (Bool.rec (motive := fun _ => _) (t :: ih) ih (memNat g t))) tops

def eqList (a b : List Nat) : Bool :=
  List.rec (motive := fun _ => List Nat → Bool)
    (fun b => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) b)
    (fun x _ ih b => List.rec (motive := fun _ => Bool) false
      (fun y ys _ => (Bool.rec (motive := fun _ => _) false (ih ys) (Nat.beq x y))) b)
    a b

def eqState (a b : State) : Bool :=
  (Bool.rec (motive := fun _ => _) false ((Bool.rec (motive := fun _ => _) false ((Bool.rec (motive := fun _ => _) false ((Bool.rec (motive := fun _ => _) false (eqList a.2.2.1 b.2.2.1) (Nat.beq a.2.2.2.2 b.2.2.2.2))) (Nat.beq a.2.2.2.1 b.2.2.2.1))) (Nat.beq a.2.1 b.2.1))) (Nat.beq a.1 b.1))

def memState (fr : List State) (st : State) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => (Bool.rec (motive := fun _ => _) ih true (eqState x st))) fr

/-- The first doubling `N = D·2^i` with the envelope below the floor, and `N < 2^bits`. -/
def findN (s v bits num den T f : Nat) (k : Nat) : Nat → Option Nat :=
  Nat.rec (motive := fun _ => Nat → Option Nat)
    (fun _ => none)
    (fun _ ih N =>
      (Bool.rec (motive := fun _ => _) (ih (Nat.mul 2 N)) ((Bool.rec (motive := fun _ => _) none (some N) (Nat.blt N (Nat.pow 2 bits)))) (upperLt s v bits num den T f N)))
    k

/-- The window end. `N_lin` is below the true crossing, since the envelope is at least
`w (1 + (2T + 4f)/N)`. `N_lin + N_lin/64 + 16` is used when the envelope there is already below
the floor (almost always); otherwise the first doubling of `D` is. -/
def window (s v bits num den T f D nlin : Nat) : Option Nat :=
  (fun N0 =>
    (Bool.rec (motive := fun _ => _) (findN s v bits num den T f 128 D) (some N0) ((Bool.rec (motive := fun _ => _) false (Nat.blt N0 (Nat.pow 2 bits)) (upperLt s v bits num den T f N0)))))
  (Nat.add (Nat.add nlin (Nat.div nlin 64)) 16)

/-- `N_lin = ⌊(2T + 4f) · w / (floor - w)⌋`, cross-multiplied. -/
def linear (s v bits num den T f : Nat) : Nat :=
  Nat.div
    (Nat.mul (Nat.add (Nat.mul 2 T) (Nat.mul 4 f))
      (Nat.mul (Nat.mul num (Nat.pow 2 s)) (Nat.add (Nat.pow 2 bits) 1)))
    (Nat.sub (Nat.mul (Nat.mul (Nat.pow 3 v) (Nat.pow 2 bits)) den)
      (Nat.mul (Nat.mul num (Nat.pow 2 s)) (Nat.add (Nat.pow 2 bits) 1)))

/-- `D = max(H, ⌊w / (W - w)⌋)`: a smaller unseen prime would push the weight to `W`. -/
def lower (s v num den H : Nat) : Nat :=
  Nat.max H (Nat.div (Nat.mul num (Nat.pow 2 s))
    (Nat.sub (Nat.mul (Nat.pow 3 v) den) (Nat.mul num (Nat.pow 2 s))))

/-- Below `N_lin` the envelope cannot cut, so only candidates above it pay for `upperLt`. -/
def expand (keep : Nat → Bool) (s v bits : Nat) (rec : Nat → Nat → List Nat → Nat → Nat → Bool)
    (num den : Nat) (tops : List Nat) (H sp T f nlin : Nat) : Bool :=
  (fun D => Option.rec (motive := fun _ => Bool) false
      (fun N => every keep
        (fun p g e =>
          (Bool.rec (motive := fun _ => _) (rec (Nat.mul num (Nat.add p 1)) (Nat.mul den p) (update tops g p) p (Nat.add sp e)) true ((Bool.rec (motive := fun _ => _) false (upperLt s v bits num den T f (Nat.sub p 1)) (Nat.ble nlin (Nat.sub p 1))))))
        tops D N (Nat.sub v sp))
      (window s v bits num den T f D nlin))
    (lower s v num den H)

/-- One node: close, fail, or check every candidate with `rec`. -/
def node (keep : Nat → Bool) (s v bits : Nat) (rec : Nat → Nat → List Nat → Nat → Nat → Bool)
    (num den : Nat) (tops : List Nat) (H sp : Nat) : Bool :=
  (Bool.rec (motive := fun _ => _) ((Bool.rec (motive := fun _ => _) ((fun T f => expand keep s v bits rec num den tops H sp T f (linear s v bits num den T f))
        (lenL tops) (Nat.sub v sp)) false (Nat.ble (Nat.mul (Nat.mul (Nat.pow 3 v) (Nat.pow 2 bits)) den)
          (Nat.mul (Nat.mul num (Nat.pow 2 s)) (Nat.add (Nat.pow 2 bits) 1))))) true (Nat.ble (Nat.mul (Nat.pow 3 v) den) (Nat.mul num (Nat.pow 2 s))))

def closed (keep : Nat → Bool) (s v bits : Nat) (fuel : Nat) :
    Nat → Nat → List Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Nat → Nat → Bool)
    (fun _ _ _ _ _ => false) (fun _ ih => node keep s v bits ih) fuel

/-- A chunk: the node `(num, den, tops, H, sp)`, whose children in `fr` are refuted
separately. Only the chunk root consults `fr`. -/
def chunk (keep : Nat → Bool) (s v bits : Nat) (fr : List State) (num den : Nat)
    (tops : List Nat) (H sp : Nat) : Bool :=
  node keep s v bits
    (fun n d t h p => (Bool.rec (motive := fun _ => _) (closed keep s v bits 64 n d t h p) true (memState fr (n, d, t, h, p))))
    num den tops H sp

/-- The root: `K = ∅`, weight 1, no tops, nothing spent. -/
def root (keep : Nat → Bool) (s v bits : Nat) : Bool :=
  closed keep s v bits 64 1 1 [] 3 0

end

end OddIndexFast

/- ## OddIndexSound -/


/-
# Soundness of the fast ternary search

`OddIndexFast.closed keep s v bits f …` and `OddIndexFast.chunk …` refute every `X` with
`OddIndexData.Steps s v bits X` and `OddIndexData.Gap s v bits X`. The only requirement on the
composite filter is `∀ r, r.Prime → keep r = true`.
-/

namespace OddIndexFast

open OddIndexData

/- ## Recursor and comparison basics -/

theorem sel_true {α : Sort _} (t e : α) : Bool.rec (motive := fun _ => α) e t true = t := rfl
theorem sel_false {α : Sort _} (t e : α) : Bool.rec (motive := fun _ => α) e t false = e := rfl

theorem sel_and {c t : Bool} (h : Bool.rec (motive := fun _ => Bool) false t c = true) :
    c = true ∧ t = true := by
  cases c
  · exact absurd h (by simp)
  · exact ⟨rfl, h⟩

theorem sel_or {c e : Bool} (h : Bool.rec (motive := fun _ => Bool) e true c = true) :
    c = true ∨ e = true := by
  cases c
  · exact Or.inr h
  · exact Or.inl rfl

theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by simp [Nat.ble_eq]
theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by simp [Nat.blt_eq]
theorem ble_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hc : Nat.ble a b
  · rfl
  · exact absurd (ble_iff.mp hc) h
theorem blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hc : Nat.blt a b
  · rfl
  · exact absurd (blt_iff.mp hc) h
theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hc) h

/- ## Eligibility -/

theorem eligible_of_prime {keep : ℕ → Bool} (hkeep : ∀ r, r.Prime → keep r = true) {r : ℕ}
    (hr : r.Prime) (h3 : 3 < r) (hx : r ∉ excl) : eligible keep r = true := by
  have hk := hkeep r hr
  unfold eligible
  rw [blt_iff.mpr h3]; dsimp only
  by_cases h661 : 661 < r
  · rw [blt_iff.mpr h661]; exact hk
  · rw [blt_false h661]; dsimp only
    simp only [excl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hx
    rw [beq_false a1, beq_false a2, beq_false a3, beq_false a4, beq_false a5, beq_false a6]
    exact hk

theorem eligibleLit_eq {keep : ℕ → Bool} (n : ℕ) :
    eligibleLit keep (n + 1) = eligible keep (n + 1) := by
  show Bool.rec (motive := fun _ => Bool) false true (eligible keep (n + 1)) = _
  cases eligible keep (n + 1) <;> rfl

/- ## The window of one row: `start` and `count` -/

theorem start_spec (D w0 : ℕ) (hw : 1 ≤ w0) :
    ∃ a, start D w0 = 2 ^ a * w0 ∧ ∀ i, D + 1 < 2 ^ i * w0 → a ≤ i := by
  unfold start
  simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq]
  by_cases h : D + 1 < w0
  · rw [blt_iff.mpr h]; dsimp only
    exact ⟨0, by simp, fun i _ => Nat.zero_le _⟩
  · rw [blt_false h]; dsimp only
    have hq : (D + 1) / w0 ≠ 0 := by
      have : 1 ≤ (D + 1) / w0 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
    refine ⟨Nat.succ (Nat.log2 (Nat.div (D + 1) w0)), by rw [mul_comm], fun i hi => ?_⟩
    have hlt : (D + 1) / w0 < 2 ^ i := by
      by_contra hc
      push Not at hc
      have := Nat.mul_le_mul_right w0 hc
      have := Nat.div_mul_le_self (D + 1) w0
      omega
    exact Nat.succ_le_of_lt ((Nat.log2_lt hq).mpr hlt)

theorem count_spec (N w : ℕ) (hw : 1 ≤ w) : ∀ i, 2 ^ i * w ≤ N + 1 → i < count N w := by
  intro i hi
  unfold count
  simp only [Nat.add_eq]
  have hwi : w ≤ 2 ^ i * w := Nat.le_mul_of_pos_left w (by positivity)
  rw [blt_false (by omega)]; dsimp only
  have hq : (N + 1) / w ≠ 0 := by
    have : 1 ≤ (N + 1) / w := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  have : 2 ^ i ≤ (N + 1) / w := (Nat.le_div_iff_mul_le (by omega)).mpr hi
  exact Nat.lt_succ_of_le ((Nat.le_log2 hq).mpr this)

/- ## The enumeration, in continuation-passing style -/

section Enum

variable {keep : ℕ → Bool} {visit : ℕ → List ℕ → ℕ → Bool}

theorem emitW_spec {g : List ℕ} {e : ℕ} : ∀ f w k, emitW keep visit g e f w k = true →
    k = true ∧ ∀ i < f, eligibleLit keep (2 ^ i * w - 1) = true →
      visit (2 ^ i * w - 1) g e = true := by
  intro f
  induction f with
  | zero => intro w k h; exact ⟨h, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ f ih =>
    intro w k h
    change Bool.rec (motive := fun _ => Bool) (emitW keep visit g e f (2 * w) k)
      (Bool.rec (motive := fun _ => Bool) false (emitW keep visit g e f (2 * w) k)
        (visit (w - 1) g e)) (eligibleLit keep (w - 1)) = true at h
    have step : ∀ i < f, eligibleLit keep (2 ^ (i + 1) * w - 1) = true →
        visit (2 ^ (i + 1) * w - 1) g e = true → True := fun _ _ _ _ => trivial
    clear step
    cases hE : eligibleLit keep (w - 1)
    · rw [hE] at h; dsimp only at h
      obtain ⟨hk, hrow⟩ := ih (2 * w) k h
      refine ⟨hk, fun i hi he => ?_⟩
      rcases i with _ | i
      · simp only [pow_zero, one_mul] at he; rw [hE] at he; exact absurd he (by simp)
      · have e2 : 2 ^ (i + 1) * w = 2 ^ i * (2 * w) := by ring
        rw [e2] at he ⊢
        exact hrow i (by omega) he
    · rw [hE] at h; dsimp only at h
      obtain ⟨hv, hrest⟩ := sel_and h
      obtain ⟨hk, hrow⟩ := ih (2 * w) k hrest
      refine ⟨hk, fun i hi he => ?_⟩
      rcases i with _ | i
      · simpa using hv
      · have e2 : 2 ^ (i + 1) * w = 2 ^ i * (2 * w) := by ring
        rw [e2] at he ⊢
        exact hrow i (by omega) he

theorem emitR_spec {D N : ℕ} {g : List ℕ} {e w0 : ℕ} {k : Bool} (hw : 1 ≤ w0)
    (h : emitR keep visit D N g e w0 k = true) :
    k = true ∧ ∀ i, D + 1 < 2 ^ i * w0 → 2 ^ i * w0 ≤ N + 1 →
      eligibleLit keep (2 ^ i * w0 - 1) = true → visit (2 ^ i * w0 - 1) g e = true := by
  change emitW keep visit g e (count N (start D w0)) (start D w0) k = true at h
  obtain ⟨a, ha, hmin⟩ := start_spec D w0 hw
  have hs : 1 ≤ start D w0 := by rw [ha]; exact Nat.mul_pos (by positivity) hw
  obtain ⟨hk, hrow⟩ := emitW_spec _ _ _ h
  refine ⟨hk, fun i hlo hhi he => ?_⟩
  have hai := hmin i hlo
  have e2 : 2 ^ i * w0 = 2 ^ (i - a) * start D w0 := by
    rw [ha, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hai]
  rw [e2] at hhi he ⊢
  exact hrow (i - a) (count_spec N _ hs _ hhi) he

theorem emitV_spec {D N : ℕ} {g : List ℕ} : ∀ f e m k, emitV keep visit D N g f e m k = true →
    1 ≤ m → k = true ∧ ∀ c < f, ∀ i, D + 1 < 2 ^ i * (2 * (3 ^ c * m)) →
      2 ^ i * (2 * (3 ^ c * m)) ≤ N + 1 →
      eligibleLit keep (2 ^ i * (2 * (3 ^ c * m)) - 1) = true →
      visit (2 ^ i * (2 * (3 ^ c * m)) - 1) g (e + c) = true := by
  intro f
  induction f with
  | zero => intro e m k h _; exact ⟨h, fun c hc => absurd hc (Nat.not_lt_zero _)⟩
  | succ f ih =>
    intro e m k h hm
    change Bool.rec (motive := fun _ => Bool)
      (emitR keep visit D N g e (Nat.mul 2 m) (emitV keep visit D N g f (Nat.add e 1) (Nat.mul 3 m) k))
      k (Nat.blt (Nat.add N 1) (Nat.mul 2 m)) = true at h
    simp only [Nat.add_eq, Nat.mul_eq] at h
    by_cases hb : N + 1 < 2 * m
    · rw [blt_iff.mpr hb] at h; dsimp only at h
      refine ⟨h, fun c _ i _ hhi _ => ?_⟩
      have a : m ≤ 3 ^ c * m := Nat.le_mul_of_pos_left m (by positivity)
      have b : 2 * (3 ^ c * m) ≤ 2 ^ i * (2 * (3 ^ c * m)) :=
        Nat.le_mul_of_pos_left _ (by positivity)
      omega
    · rw [blt_false hb] at h; dsimp only at h
      obtain ⟨hrest, hrow⟩ := emitR_spec (by omega) h
      obtain ⟨hk, hrows⟩ := ih _ _ _ hrest (by omega)
      refine ⟨hk, fun c hc i hlo hhi he => ?_⟩
      rcases c with _ | c
      · simp only [pow_zero, one_mul, Nat.add_zero] at hlo hhi he ⊢
        exact hrow i hlo hhi he
      · have e3 : 3 ^ (c + 1) * m = 3 ^ c * (3 * m) := by ring
        rw [e3] at hlo hhi he ⊢
        rw [show e + (c + 1) = (e + 1) + c by omega]
        exact hrows c (by omega) i hlo hhi he

theorem le_prod_of_mem_le {t : ℕ} : ∀ s : List ℕ, s ≠ [] → (∀ x ∈ s, t ≤ x) →
    (∀ x ∈ s, 1 ≤ x) → t ≤ s.prod
  | [], h, _, _ => absurd rfl h
  | x :: s, _, hle, hpos => by
    rw [List.prod_cons]
    have hp : 1 ≤ s.prod := Nat.one_le_iff_ne_zero.mpr (List.prod_ne_zero (by
      intro h0; have := hpos 0 (List.mem_cons_of_mem _ h0); omega))
    have := hle x (List.mem_cons_self ..)
    calc t ≤ x := this
      _ ≤ x * s.prod := Nat.le_mul_of_pos_right _ hp

theorem comb_spec {D N b : ℕ} : ∀ (ts : List ℕ) m g k, comb keep visit D N b ts m g k = true →
    1 ≤ m → (∀ t ∈ ts, 1 ≤ t) → ts.Pairwise (· < ·) →
    k = true ∧ ∀ s : List ℕ, s.Sublist ts → s ≠ [] → ∀ c < b, ∀ i,
      D + 1 < 2 ^ i * (2 * (3 ^ c * (m * s.prod))) →
      2 ^ i * (2 * (3 ^ c * (m * s.prod))) ≤ N + 1 →
      eligibleLit keep (2 ^ i * (2 * (3 ^ c * (m * s.prod))) - 1) = true →
      visit (2 ^ i * (2 * (3 ^ c * (m * s.prod))) - 1) (s.reverse ++ g) c = true := by
  intro ts
  induction ts with
  | nil =>
    intro m g k h _ _ _
    exact ⟨h, fun s hs hne => absurd (List.sublist_nil.mp hs) hne⟩
  | cons t rest ih =>
    intro m g k h hm hpos hsort
    have hpos' : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have ht : 1 ≤ t := hpos t (List.mem_cons_self ..)
    have hsort' := (List.pairwise_cons.mp hsort).2
    have hgt := (List.pairwise_cons.mp hsort).1
    change Bool.rec (motive := fun _ => Bool)
      (emitV keep visit D N (t :: g) b 0 (Nat.mul m t)
        (comb keep visit D N b rest (Nat.mul m t) (t :: g) (comb keep visit D N b rest m g k)))
      k (Nat.blt (Nat.add N 1) (Nat.mul 2 (Nat.mul m t))) = true at h
    simp only [Nat.add_eq, Nat.mul_eq] at h
    by_cases hb : N + 1 < 2 * (m * t)
    · rw [blt_iff.mpr hb] at h; dsimp only at h
      refine ⟨h, fun s hs hne c _ i _ hhi _ => ?_⟩
      have hst : t ≤ s.prod := le_prod_of_mem_le s hne
        (fun x hx => by
          rcases List.mem_cons.mp (hs.subset hx) with rfl | hx'
          · exact le_rfl
          · exact (hgt x hx').le)
        (fun x hx => hpos x (hs.subset hx))
      have a : m * t ≤ m * s.prod := Nat.mul_le_mul_left m hst
      have b : m * s.prod ≤ 3 ^ c * (m * s.prod) := Nat.le_mul_of_pos_left _ (by positivity)
      have c' : 2 * (3 ^ c * (m * s.prod)) ≤ 2 ^ i * (2 * (3 ^ c * (m * s.prod))) :=
        Nat.le_mul_of_pos_left _ (by positivity)
      omega
    · rw [blt_false hb] at h; dsimp only at h
      have hmt : 1 ≤ m * t := Nat.mul_pos (by omega) (by omega)
      obtain ⟨hmid, hrow⟩ := emitV_spec _ _ _ _ h hmt
      obtain ⟨hin, hinc⟩ := ih _ _ _ hmid hmt hpos' hsort'
      obtain ⟨hk, hexc⟩ := ih _ _ _ hin hm hpos' hsort'
      refine ⟨hk, fun s hs hne c hc i hlo hhi he => ?_⟩
      cases hs with
      | cons _ hs' => exact hexc s hs' hne c hc i hlo hhi he
      | cons_cons _ hs' =>
        rename_i s'
        have hrev : (t :: s').reverse ++ g = s'.reverse ++ (t :: g) := by simp
        have hp : m * (t :: s').prod = m * t * s'.prod := by rw [List.prod_cons]; ring
        rw [hp] at hlo hhi he
        rw [hrev, hp]
        rcases s' with _ | ⟨a, s''⟩
        · simp only [List.prod_nil, mul_one, List.reverse_nil, List.nil_append] at hlo hhi he ⊢
          have := hrow c hc i hlo hhi he
          rwa [Nat.zero_add] at this
        · exact hinc (a :: s'') hs' (by simp) c hc i hlo hhi he

/-- Every eligible candidate of the window is visited, with its used tops listed. -/
theorem every_spec {ts : List ℕ} {D N b p j e : ℕ} {U : Finset ℕ}
    (h : every keep visit ts D N b = true) (hpos : ∀ t ∈ ts, 1 ≤ t) (hsort : ts.Pairwise (· < ·))
    (hU : U ⊆ ts.toFinset) (hj : 1 ≤ j) (hp : p + 1 = 2 ^ j * 3 ^ e * ∏ t ∈ U, t)
    (hlo : D < p) (hhi : p ≤ N) (he : e < b) (hel : eligible keep p = true) :
    ∃ g : List ℕ, (∀ t, t ∈ g ↔ t ∈ U) ∧ visit p g e = true := by
  classical
  have hnd : ts.Nodup := hsort.imp (fun h => Nat.ne_of_lt h)
  let s := ts.filter (· ∈ U)
  have hs : s.Sublist ts := List.filter_sublist
  have hsU : ∀ t, t ∈ s ↔ t ∈ U := by
    intro t
    simp only [s, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hU h), h⟩⟩
  have hsnd : s.Nodup := hnd.filter _
  have hUs : U = s.toFinset := by ext t; simp [hsU]
  have hprod : ∏ t ∈ U, t = s.prod := by rw [hUs, List.prod_toFinset _ hsnd]; simp
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hw : p + 1 = 2 ^ i * (2 * (3 ^ e * (1 * s.prod))) := by rw [hp, hprod]; ring
  have hp1 : p = p - 1 + 1 := by omega
  have hel' : eligibleLit keep (2 ^ i * (2 * (3 ^ e * (1 * s.prod))) - 1) = true := by
    rw [← hw, Nat.add_sub_cancel, hp1, eligibleLit_eq, ← hp1]; exact hel
  change emitV keep visit D N [] b 0 1 (comb keep visit D N b ts 1 [] true) = true at h
  obtain ⟨hcomb, hroot⟩ := emitV_spec _ _ _ _ h le_rfl
  by_cases hne : s = []
  · refine ⟨[], fun t => by rw [← hsU, hne], ?_⟩
    have hw0 : 2 ^ i * (2 * (3 ^ e * 1)) = p + 1 := by rw [hw, hne]; simp
    have hel0 : eligibleLit keep (2 ^ i * (2 * (3 ^ e * 1)) - 1) = true := by
      rw [hw0, Nat.add_sub_cancel, hp1, eligibleLit_eq, ← hp1]; exact hel
    have := hroot e he i (by rw [hw0]; omega) (by rw [hw0]; omega) hel0
    rwa [hw0, Nat.add_sub_cancel, Nat.zero_add] at this
  · obtain ⟨_, hsub⟩ := comb_spec ts 1 [] true hcomb le_rfl hpos hsort
    refine ⟨s.reverse ++ [], fun t => by simp [hsU], ?_⟩
    have := hsub s hs hne e he i (by rw [← hw]; omega) (by rw [← hw]; omega) hel'
    rwa [← hw, Nat.add_sub_cancel] at this

end Enum

/- ## Lists and frontier states -/

theorem memNat_iff {g : List ℕ} {t : ℕ} : memNat g t = true ↔ t ∈ g := by
  induction g with
  | nil => exact ⟨fun h => absurd h (by simp [memNat]), fun h => absurd h (by simp)⟩
  | cons x g ih =>
    change Bool.rec (motive := fun _ => Bool) (memNat g t) true (Nat.beq x t) = true ↔ _
    by_cases h : x = t
    · subst h; rw [Nat.beq_refl]; simp
    · rw [beq_false h]; dsimp only; rw [ih]; simp [Ne.symm h]

theorem lenL_eq (ts : List ℕ) : lenL ts = ts.length := by
  induction ts with
  | nil => rfl
  | cons x ts ih => change Nat.succ (lenL ts) = _; rw [ih]; rfl

theorem update_eq (ts g : List ℕ) (p : ℕ) :
    update ts g p = ts.filter (fun t => !memNat g t) ++ [p] := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change Bool.rec (motive := fun _ => List ℕ) (t :: update ts g p) (update ts g p)
      (memNat g t) = _
    rw [ih]
    cases h : memNat g t <;> simp [List.filter_cons, h]

theorem eqList_eq : ∀ a b : List ℕ, eqList a b = true → a = b := by
  intro a
  induction a with
  | nil =>
    intro b h
    cases b with
    | nil => rfl
    | cons y b => change false = true at h; exact absurd h (by simp)
  | cons x a ih =>
    intro b h
    cases b with
    | nil => change false = true at h; exact absurd h (by simp)
    | cons y b =>
      change Bool.rec (motive := fun _ => Bool) false (eqList a b) (Nat.beq x y) = true at h
      obtain ⟨hxy, hab⟩ := sel_and h
      rw [Nat.eq_of_beq_eq_true hxy, ih b hab]

theorem eqState_eq {a b : State} (h : eqState a b = true) : a = b := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  unfold eqState at h
  dsimp only at h
  obtain ⟨h1, h⟩ := sel_and h
  obtain ⟨h2, h⟩ := sel_and h
  obtain ⟨h4, h⟩ := sel_and h
  obtain ⟨h5, h3⟩ := sel_and h
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, eqList_eq _ _ h3,
    Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5]

theorem memState_mem {fr : List State} {st : State} (h : memState fr st = true) : st ∈ fr := by
  induction fr with
  | nil => exact absurd h (by simp [memState])
  | cons x fr ih =>
    change Bool.rec (motive := fun _ => Bool) (memState fr st) true (eqState x st) = true at h
    rcases sel_or h with hx | hr
    · rw [eqState_eq hx]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih hr)

/- ## The envelope and the window -/

theorem upperLt_spec {s v bits num den T f N : ℕ} (hden : 0 < den)
    (h : upperLt s v bits num den T f N = true) :
    4 ≤ N ∧ (2 : ℚ) ^ s * (2 ^ bits + 1) *
      ((num : ℚ) / den * (((N : ℚ) + 2) / N) ^ T * (((N : ℚ) + 2) / ((N : ℚ) - 2)) ^ f) <
      3 ^ v * 2 ^ bits := by
  unfold upperLt at h
  obtain ⟨h4, h⟩ := sel_and h
  have hN := ble_iff.mp h4
  refine ⟨hN, ?_⟩
  have hc : ((num * (N + 2) ^ T * (N + 2) ^ f * (2 ^ s * (2 ^ bits + 1)) : ℕ) : ℚ) <
      ((3 ^ v * 2 ^ bits * den * N ^ T * (N - 2) ^ f : ℕ) : ℚ) := by
    exact_mod_cast blt_iff.mp h
  push_cast [Nat.cast_sub (by omega : 2 ≤ N)] at hc
  have hNq : (4 : ℚ) ≤ N := by exact_mod_cast hN
  have hdq : (0 : ℚ) < den := by exact_mod_cast hden
  have hY : (0 : ℚ) < den * (N : ℚ) ^ T * ((N : ℚ) - 2) ^ f := by
    have : (0 : ℚ) < (N : ℚ) - 2 := by linarith
    have : (0 : ℚ) < N := by linarith
    positivity
  have e : (2 : ℚ) ^ s * (2 ^ bits + 1) *
      ((num : ℚ) / den * (((N : ℚ) + 2) / N) ^ T * (((N : ℚ) + 2) / ((N : ℚ) - 2)) ^ f) =
      (num * ((N : ℚ) + 2) ^ T * ((N : ℚ) + 2) ^ f * (2 ^ s * (2 ^ bits + 1))) /
        (den * (N : ℚ) ^ T * ((N : ℚ) - 2) ^ f) := by
    have : (N : ℚ) - 2 ≠ 0 := by linarith
    have : (N : ℚ) ≠ 0 := by linarith
    rw [div_pow, div_pow]
    field_simp
  rw [e, div_lt_iff₀ hY]
  linarith

theorem findN_spec {s v bits num den T f : ℕ} : ∀ k N0 N, findN s v bits num den T f k N0 = some N →
    upperLt s v bits num den T f N = true ∧ N < 2 ^ bits := by
  intro k
  induction k with
  | zero => intro N0 N h; exact absurd h (by simp [findN])
  | succ k ih =>
    intro N0 N h
    change Bool.rec (motive := fun _ => Option ℕ) (findN s v bits num den T f k (Nat.mul 2 N0))
      (Bool.rec (motive := fun _ => Option ℕ) none (some N0) (Nat.blt N0 (Nat.pow 2 bits)))
      (upperLt s v bits num den T f N0) = some N at h
    cases hu : upperLt s v bits num den T f N0
    · rw [hu] at h; exact ih _ _ h
    · rw [hu] at h
      cases hb : Nat.blt N0 (Nat.pow 2 bits)
      · rw [hb] at h; exact absurd h (by simp)
      · rw [hb] at h
        cases h
        exact ⟨hu, blt_iff.mp hb⟩

theorem window_spec {s v bits num den T f D nlin N : ℕ}
    (h : window s v bits num den T f D nlin = some N) :
    upperLt s v bits num den T f N = true ∧ N < 2 ^ bits := by
  unfold window at h
  dsimp only at h
  cases hc : Bool.rec (motive := fun _ => Bool) false
      (Nat.blt (Nat.add (Nat.add nlin (Nat.div nlin 64)) 16) (Nat.pow 2 bits))
      (upperLt s v bits num den T f (Nat.add (Nat.add nlin (Nat.div nlin 64)) 16))
  · rw [hc] at h; exact findN_spec _ _ _ h
  · rw [hc] at h
    cases h
    obtain ⟨hu, hb⟩ := sel_and hc
    exact ⟨hu, blt_iff.mp hb⟩

/- ## The node invariant -/

/-- The known part of a node: all primes of `X` up to `H`. -/
def Kset (X : Finset ℕ) (H : ℕ) : Finset ℕ := X.filter (· ≤ H)

/-- Node invariant; the tops list ascends. -/
def Inv (X : Finset ℕ) (num den : ℕ) (ts : List ℕ) (H sp : ℕ) : Prop :=
  0 < den ∧ (num : ℚ) / den = weight (Kset X H) ∧ ts.Pairwise (· < ·) ∧
    (∀ t, t ∈ ts ↔ t ∈ tops (Kset X H)) ∧ sp ≤ spent (Kset X H)

theorem weight_insert {K : Finset ℕ} {p : ℕ} (hp : p ∉ K) :
    weight (insert p K) = (1 + 1 / (p : ℚ)) * weight K := by
  unfold weight; rw [Finset.prod_insert hp]

theorem weight_mono {K X : Finset ℕ} (h : K ⊆ X) : weight K ≤ weight X := by
  unfold weight
  apply Finset.prod_le_prod_of_subset_of_one_le h
  · intro i _; positivity
  · intro i _ _
    have : (0 : ℚ) ≤ 1 / (i : ℚ) := by positivity
    linarith

theorem tops_insert {s v bits : ℕ} {X K U : Finset ℕ} (c : Steps s v bits X) (hKX : K ⊆ X)
    {p j w : ℕ} (hpX : p ∈ X) (hlt : ∀ t ∈ K, t < p) (hU : U ⊆ tops K)
    (hshift : p + 1 = 2 ^ j * 3 ^ w * ∏ t ∈ U, t) :
    tops (insert p K) = insert p ((tops K).filter (· ∉ U)) := by
  have hpo := c.prime p hpX
  ext t
  simp only [tops, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨ht, hno⟩
    rcases ht with ht | htK
    · exact Or.inl ht
    · right
      refine ⟨⟨htK, fun r hr => hno r (Or.inr hr)⟩, fun htU => hno p (Or.inl rfl) ?_⟩
      rw [hshift]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ htU) _
  · rintro (ht | ⟨⟨htK, hno⟩, htU⟩)
    · subst ht
      refine ⟨Or.inl rfl, ?_⟩
      rintro r (hr | hr) hdvd
      · subst hr
        have := (Nat.dvd_add_right (dvd_refl r)).mp hdvd
        exact hpo.1.one_lt.ne' (Nat.dvd_one.mp this)
      · have hro := c.prime r (hKX hr)
        have hrp := hlt r hr
        obtain ⟨a, ha⟩ := hro.1.odd_of_ne_two (by omega)
        obtain ⟨b, hb⟩ := hpo.1.odd_of_ne_two (by omega)
        obtain ⟨k, hk⟩ := hdvd
        rcases k with _ | _ | k
        · omega
        · omega
        · nlinarith
    · refine ⟨Or.inr htK, ?_⟩
      have hto := c.prime t (hKX htK)
      rintro r (hr | hr) hdvd
      · subst hr
        rw [hshift] at hdvd
        rcases (Nat.Prime.dvd_mul hto.1).mp hdvd with h23 | hU'
        · rcases (Nat.Prime.dvd_mul hto.1).mp h23 with h2 | h3
          · have := (Nat.prime_dvd_prime_iff_eq hto.1 Nat.prime_two).mp (hto.1.dvd_of_dvd_pow h2)
            omega
          · have := (Nat.prime_dvd_prime_iff_eq hto.1 Nat.prime_three).mp (hto.1.dvd_of_dvd_pow h3)
            omega
        · obtain ⟨u, hu, htu⟩ := (Prime.dvd_finsetProd_iff hto.1.prime _).mp hU'
          have huK := (Finset.mem_filter.mp (hU hu)).1
          have hup := (c.prime u (hKX huK)).1
          have := (Nat.prime_dvd_prime_iff_eq hto.1 hup).mp htu
          exact htU (this ▸ hu)
      · exact hno r hr hdvd

/- ## Nodes, chunks and the root -/

/-- One node is sound once its children are. -/
theorem node_sound {keep : ℕ → Bool} (hkeep : ∀ r, r.Prime → keep r = true) {s v bits : ℕ}
    {X : Finset ℕ} (c : Steps s v bits X) (gap : Gap s v bits X)
    {rec : ℕ → ℕ → List ℕ → ℕ → ℕ → Bool}
    (hrec : ∀ n d t h q, rec n d t h q = true → Inv X n d t h q → False)
    {num den : ℕ} {ts : List ℕ} {H sp : ℕ} (hn : node keep s v bits rec num den ts H sp = true)
    (hI : Inv X num den ts H sp) : False := by
  classical
  obtain ⟨hden, hw, hsort, hts, hsp⟩ := hI
  set K := Kset X H with hKdef
  have hKX : K ⊆ X := Finset.filter_subset _ _
  have hdq : (0 : ℚ) < den := by exact_mod_cast hden
  have h2s : (0 : ℚ) < 2 ^ s := by positivity
  have hWX : (2 : ℚ) ^ s * weight K ≤ 2 ^ s * weight X :=
    mul_le_mul_of_nonneg_left (weight_mono hKX) h2s.le
  unfold node at hn
  simp only [Nat.mul_eq, Nat.pow_eq, Nat.add_eq, Nat.sub_eq] at hn
  by_cases h1 : 3 ^ v * den ≤ num * 2 ^ s
  · have h1q : ((3 ^ v * den : ℕ) : ℚ) ≤ ((num * 2 ^ s : ℕ) : ℚ) := by exact_mod_cast h1
    push_cast at h1q
    have : (3 : ℚ) ^ v ≤ 2 ^ s * weight K := by
      rw [← hw, ← mul_div_assoc, le_div_iff₀ hdq]; linarith
    linarith [c.upper]
  rw [ble_false h1] at hn; dsimp only at hn
  by_cases h2 : 3 ^ v * 2 ^ bits * den ≤ num * 2 ^ s * (2 ^ bits + 1)
  · rw [ble_iff.mpr h2] at hn; dsimp only at hn; exact absurd hn (by simp)
  rw [ble_false h2] at hn; dsimp only at hn
  unfold expand at hn
  dsimp only at hn
  generalize hD : lower s v num den H = D at hn
  generalize hnl : linear s v bits num den (lenL ts) (v - sp) = nlin at hn
  cases hN : window s v bits num den (lenL ts) (v - sp) D nlin with
  | none => rw [hN] at hn; exact absurd hn (by simp)
  | some N =>
    rw [hN] at hn
    dsimp only at hn
    obtain ⟨hup, hNb⟩ := window_spec hN
    have hcard : (tops K).card = lenL ts := by
      rw [lenL_eq, ← List.toFinset_card_of_nodup (hsort.imp (fun h => Nat.ne_of_lt h))]
      congr 1; ext t; simp [hts]
    -- the envelope at `M` contradicts `Gap` once every unseen prime exceeds `M`
    have env : ∀ M, upperLt s v bits num den (lenL ts) (v - sp) M = true → M < 2 ^ bits →
        (∀ p ∈ X \ K, M < p) → False := by
      intro M hM hMb hmiss
      obtain ⟨h4, hlt⟩ := upperLt_spec hden hM
      have hg := gap K hKX M h4 hMb hmiss
      rw [hcard, ← hw] at hg
      have hM4 : (4 : ℚ) ≤ M := by exact_mod_cast h4
      have hB : (1 : ℚ) ≤ ((M : ℚ) + 2) / ((M : ℚ) - 2) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have hpow := pow_le_pow_right₀ hB (show v - spent K ≤ v - sp by omega)
      have hA : (0 : ℚ) ≤ (num : ℚ) / den * (((M : ℚ) + 2) / M) ^ lenL ts := by
        have : (0 : ℚ) < M := by linarith
        positivity
      have h3 := mul_le_mul_of_nonneg_left hpow hA
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℚ) ≤ 2 ^ s * (2 ^ bits + 1))
      linarith
    by_cases hex : ∃ p ∈ X \ K, p ≤ N
    · have hne : (X \ K).Nonempty := let ⟨p, hp, _⟩ := hex; ⟨p, hp⟩
      obtain ⟨p, hpdef⟩ : ∃ p, p = (X \ K).min' hne := ⟨_, rfl⟩
      have hpmem : p ∈ X \ K := hpdef ▸ Finset.min'_mem _ hne
      have hpmin : ∀ t ∈ X \ K, p ≤ t := fun t ht => hpdef ▸ Finset.min'_le _ _ ht
      have hpN : p ≤ N := let ⟨r, hr, hrN⟩ := hex; (hpmin r hr).trans hrN
      have hpX := (Finset.mem_sdiff.mp hpmem).1
      have hpK := (Finset.mem_sdiff.mp hpmem).2
      have hHp : H < p := by
        by_contra h; exact hpK (Finset.mem_filter.mpr ⟨hpX, by omega⟩)
      have hlt : ∀ t ∈ K, t < p := fun t ht => by
        have := (Finset.mem_filter.mp ht).2; omega
      have hpD : D < p := by
        rw [← hD]
        show max H _ < p
        refine max_lt hHp ?_
        by_contra hle
        push Not at hle
        have hmul : p * (3 ^ v * den - num * 2 ^ s) ≤ num * 2 ^ s :=
          (Nat.le_div_iff_mul_le (by omega)).mp hle
        have hle2 : num * 2 ^ s ≤ 3 ^ v * den := by omega
        have hmq : (p : ℚ) * (3 ^ v * den - num * 2 ^ s) ≤ num * 2 ^ s := by
          have : ((p * (3 ^ v * den - num * 2 ^ s) : ℕ) : ℚ) ≤ ((num * 2 ^ s : ℕ) : ℚ) := by
            exact_mod_cast hmul
          push_cast [Nat.cast_sub hle2] at this
          linarith
        have hins := weight_mono (Finset.insert_subset hpX hKX)
        rw [weight_insert hpK, ← hw] at hins
        have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
        have : (3 : ℚ) ^ v ≤ 2 ^ s * ((1 + 1 / (p : ℚ)) * (num / den)) := by
          rw [show (2 : ℚ) ^ s * ((1 + 1 / (p : ℚ)) * (num / den)) =
              (2 ^ s * num * (p + 1)) / (den * p) by field_simp]
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        have := mul_le_mul_of_nonneg_left hins h2s.le
        linarith [c.upper]
      obtain ⟨j, w, hj, hbud, U, hU, hshift⟩ :=
        c.least K hKX p hpmem hlt hpmin (by omega)
      have hpo := c.prime p hpX
      have hel := eligible_of_prime hkeep hpo.1 hpo.2.1 hpo.2.2
      have hUts : U ⊆ ts.toFinset := fun u hu => List.mem_toFinset.mpr ((hts u).mpr (hU hu))
      have hpos : ∀ t ∈ ts, 1 ≤ t := fun t ht => by
        have := (Finset.mem_filter.mp ((hts t).mp ht)).1
        exact (c.prime t (hKX this)).1.one_lt.le
      obtain ⟨g, hgU, hv⟩ := every_spec hn hpos hsort hUts hj hshift hpD hpN
        (show w < v - sp by omega) hel
      rcases sel_or hv with hcut | hchild
      · obtain ⟨_, hcut⟩ := sel_and hcut
        exact env (p - 1) hcut (by omega) (fun t ht => by have := hpmin t ht; omega)
      have hK' : Kset X p = insert p K := by
        ext x
        simp only [Kset, Finset.mem_filter, Finset.mem_insert, hKdef]
        constructor
        · rintro ⟨hxX, hxp⟩
          by_cases hxH : x ≤ H
          · exact Or.inr ⟨hxX, hxH⟩
          · left
            have := hpmin x (Finset.mem_sdiff.mpr ⟨hxX, fun h =>
              hxH (Finset.mem_filter.mp h).2⟩)
            omega
        · rintro (rfl | ⟨hxX, hxH⟩)
          · exact ⟨hpX, le_rfl⟩
          · exact ⟨hxX, by omega⟩
      have hw3 : w ≤ (p + 1).factorization 3 := by
        have hd : 3 ^ w ∣ p + 1 := ⟨2 ^ j * ∏ t ∈ U, t, by rw [hshift]; ring⟩
        exact (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp hd
      simp only [Nat.mul_eq, Nat.add_eq] at hchild
      refine hrec _ _ _ _ _ hchild ⟨Nat.mul_pos hden (by omega), ?_, ?_, ?_, ?_⟩
      · rw [hK', weight_insert hpK, ← hw]
        have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
        push_cast
        field_simp
      · rw [update_eq]
        refine List.pairwise_append.mpr ⟨hsort.filter _, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton] at hb
        subst hb
        exact hlt a (Finset.mem_filter.mp ((hts a).mp (List.mem_of_mem_filter ha))).1
      · intro t
        rw [hK', tops_insert c hKX hpX hlt hU hshift, update_eq]
        simp only [List.mem_append, List.mem_filter, List.mem_singleton, Bool.not_eq_true',
          Finset.mem_insert, Finset.mem_filter, hts]
        constructor
        · rintro (⟨h1, h2⟩ | h)
          · right
            refine ⟨h1, fun htU => ?_⟩
            have : memNat g t = true := memNat_iff.mpr ((hgU t).mpr htU)
            rw [this] at h2; exact absurd h2 (by simp)
          · left; exact h
        · rintro (h | ⟨h1, h2⟩)
          · right; exact h
          · left
            refine ⟨h1, ?_⟩
            cases hm : memNat g t
            · rfl
            · exact absurd ((hgU t).mp (memNat_iff.mp hm)) h2
      · rw [hK']
        unfold spent at hsp ⊢
        rw [Finset.sum_insert hpK]
        omega
    · push Not at hex
      exact env N hup hNb (fun p hp => hex p hp)

theorem closed_sound {keep : ℕ → Bool} (hkeep : ∀ r, r.Prime → keep r = true) {s v bits : ℕ}
    {X : Finset ℕ} (c : Steps s v bits X) (gap : Gap s v bits X) :
    ∀ f num den (ts : List ℕ) H sp, closed keep s v bits f num den ts H sp = true →
      Inv X num den ts H sp → False := by
  intro f
  induction f with
  | zero => intro num den ts H sp h; exact absurd h (by simp [closed])
  | succ f ih =>
    intro num den ts H sp h hI
    exact node_sound hkeep c gap ih h hI

/-- No admissible `X` reaches the state `st`. -/
def Refuted (s v bits : ℕ) (st : State) : Prop :=
  ∀ X : Finset ℕ, Steps s v bits X → Gap s v bits X →
    Inv X st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

/-- A chunk check refutes its root once every frontier state is refuted. -/
theorem chunk_refuted {keep : ℕ → Bool} (hkeep : ∀ r, r.Prime → keep r = true) {s v bits : ℕ}
    {fr : List State} (hfr : ∀ st ∈ fr, Refuted s v bits st) {num den : ℕ} {ts : List ℕ}
    {H sp : ℕ} (h : chunk keep s v bits fr num den ts H sp = true) :
    Refuted s v bits (num, den, ts, H, sp) := by
  intro X c gap hI
  refine node_sound hkeep c gap ?_ h hI
  intro n d t q r hr hI'
  rcases sel_or hr with hm | hc
  · exact hfr _ (memState_mem hm) X c gap hI'
  · exact closed_sound hkeep c gap 64 n d t q r hc hI'

theorem root_inv {s v bits : ℕ} {X : Finset ℕ} (c : Steps s v bits X) : Inv X 1 1 [] 3 0 := by
  have hK : Kset X 3 = ∅ := by
    ext x
    simp only [Kset, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
    intro hx; exact (c.prime x hx).2.1
  refine ⟨one_pos, ?_, List.Pairwise.nil, ?_, Nat.zero_le _⟩
  · rw [hK]; simp [weight]
  · intro t; rw [hK]; simp [tops]

theorem finite_of_refuted {s v bits : ℕ} (h : Refuted s v bits (1, 1, [], 3, 0)) :
    Finite s v bits :=
  fun X c gap => h X c gap (root_inv c)

/-- A whole search in one check. -/
theorem finite_of_root {keep : ℕ → Bool} (hkeep : ∀ r, r.Prime → keep r = true) {s v bits : ℕ}
    (h : root keep s v bits = true) : Finite s v bits :=
  fun X c gap => closed_sound hkeep c gap 64 1 1 [] 3 0 h (root_inv c)

end OddIndexFast


/- ## OddIndexRoots -/


namespace OddIndexFast

/-- All 18,967 nodes close with the weaker odd-index budget. -/
theorem root_52040 : root OddIndexFactorHints.keep 6 4 56 = true := by decide +kernel

end OddIndexFast

/- ## OddIndexCert -/


namespace OddIndexCert

theorem finite : OddIndexData.Finite 6 4 56 :=
  OddIndexFast.finite_of_root (fun _ h => OddIndexFactorHints.keep_of_prime h)
    OddIndexFast.root_52040

end OddIndexCert

/- A bound for odd indices in the four-unit ternary balance of #52040. -/

open scoped BigOperators

namespace OddIndexStructure

open OddIndexData (weight spent tops)

theorem two_mul_le_succ {t p : ℕ} (ht : t.Prime) (ht2 : t ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : t ∣ p+1) : 2*t ≤ p+1 := by
  have h2 : 2 ∣ p+1 := even_iff_two_dvd.mp ((hp.odd_of_ne_two hp2).add_one)
  have hc : Nat.Coprime 2 t := (Nat.coprime_primes Nat.prime_two ht).mpr (Ne.symm ht2)
  exact Nat.le_of_dvd (by omega) (hc.mul_dvd_of_dvd_of_dvd h2 hd)

section Graham

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti one_add_le_B)

/-- Same body as `SparseCard.chainWeight`. -/
def chainWeight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

/-- A partial search configuration consists of known primes K, possible attachment points T,
and a lower bound Y on each unknown parent at an attachment point.
(Verbatim `SparseCard.partial_weight_of_leaf_bound` of the merged proof of
`Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H1`.) -/
theorem partial_weight_of_leaf_bound {P S K T : Finset ℕ} {Y : ℕ → ℕ} {C : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : K ⊆ P) (hY : ∀ t ∈ T, 2 ≤ Y t)
    (hchild : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ S → r ∣ p+1 → r ∈ P)
    (huniq : ∀ t ∈ P, ∀ p ∈ P, ∀ q ∈ P, t ∣ p+1 → t ∣ q+1 → p=q)
    (hattach : ∀ p ∈ P \ K, ∀ c ∈ K, c ∣ p+1 → c ∈ T ∧ Y c ≤ p)
    (hbound : ∀ F ⊆ P \ K, (∀ p ∈ F, 2 ∣ p+1 ∧ ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ S) →
      (∏ p ∈ F, chainWeight p) ≤ C) :
    (∏ p ∈ P, (1+1/(p:ℚ))) ≤ (∏ p ∈ K, (1+1/(p:ℚ))) * (∏ t ∈ T, chainWeight (Y t)) * C := by
  classical
  let R := P \ K
  obtain ⟨g,hg⟩ := exists_child S
  have hRP {p} (hp : p ∈ R) : p ∈ P := (Finset.mem_sdiff.mp hp).1
  have hdouble {p} (hp : p ∈ R) (hgp : g p ∈ P) : 2 * g p ≤ p+1 :=
    two_mul_le (hP _ hgp).1 (hP _ hgp).2 (hP _ (hRP hp)).1 (hP _ (hRP hp)).2 (hg p).1
  have hinj {p q} (hp : p ∈ R) (hq : q ∈ R) (hgp : g p ∈ P) (he : g p = g q) : p=q :=
    huniq _ hgp _ (hRP hp) _ (hRP hq) (hg p).1 (he ▸ (hg q).1)
  let L := R.filter (fun p => g p ∉ R)
  have hpath : (∏ p ∈ R, (1+1/(p:ℚ))) ≤ ∏ p ∈ L, chainWeight p :=
    path_bound g chainWeight R.card R rfl (fun p hp => (hP _ (hRP hp)).1.pos)
      (fun p hp hgp => by have := hdouble hp (hRP hgp); have := (hP _ (hRP hgp)).1.two_le; omega)
      (fun _ hp _ hq hgp he => hinj hp hq (hRP hgp) he)
      (fun _ hp => one_add_le_B (hP _ (hRP hp)).1.two_le)
      (fun _ hp hgp => B_step (hP _ (hRP hgp)).1.two_le (hdouble hp (hRP hgp)))
  let A := L.filter (fun p => g p ∈ K)
  let F := L.filter (fun p => g p ∉ K)
  have hAL {p} (hp : p ∈ A) : p ∈ R ∧ g p ∈ K := by
    obtain ⟨hl,hc⟩ := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_filter.mp hl).1,hc⟩
  have hopen {p} (hp : p ∈ A) : g p ∈ T ∧ Y (g p) ≤ p :=
    hattach _ (hAL hp).1 _ (hAL hp).2 (hg p).1
  have hweight {p} (hp : 2 ≤ p) : 1 ≤ chainWeight p :=
    (show (1:ℚ) ≤ 1+1/(p:ℚ) by linarith [show (0:ℚ) ≤ 1/(p:ℚ) by positivity]).trans (one_add_le_B hp)
  have ha : (∏ p ∈ A, chainWeight p) ≤ ∏ t ∈ T, chainWeight (Y t) := calc
    _ ≤ ∏ p ∈ A, chainWeight (Y (g p)) := Finset.prod_le_prod
      (fun p hp => (hweight (hP _ (hRP (hAL hp).1)).1.two_le).trans' zero_le_one)
      (fun p hp => B_anti (hY _ (hopen hp).1) (hopen hp).2)
    _ = ∏ t ∈ A.image g, chainWeight (Y t) := by
      rw [Finset.prod_image (fun p hp q hq he =>
        hinj (hAL hp).1 (hAL hq).1 (hK (hAL hp).2) he)]
    _ ≤ _ := by
      have ht : A.image g ⊆ T := fun t ht => by
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht; exact (hopen hp).1
      exact Finset.prod_le_prod_of_subset_of_one_le ht (fun t ht' => zero_le_one.trans (hweight (hY _ (ht ht'))))
        (fun t ht' _ => hweight (hY _ ht'))
  have hFR {p} (hp : p ∈ F) : p ∈ R ∧ g p = 1 := by
    obtain ⟨hl,hgK⟩ := Finset.mem_filter.mp hp
    obtain ⟨hr,hnr⟩ := Finset.mem_filter.mp hl
    refine ⟨hr, by_contra (fun h => ?_)⟩
    obtain ⟨hpr,h2,hs⟩ := (hg p).2.2.1 h
    exact hnr (Finset.mem_sdiff.mpr ⟨hchild _ (hRP hr) _ hpr h2 hs (hg p).1,hgK⟩)
  have hf := hbound F (fun p hp => (hFR hp).1) (fun p hp => by
    have hpm := hP _ (hRP (hFR hp).1)
    exact ⟨even_iff_two_dvd.mp ((hpm.1.odd_of_ne_two hpm.2).add_one), (hg p).2.1 (hFR hp).2⟩)
  have hf0 : 0 ≤ ∏ p ∈ F, chainWeight p := Finset.prod_nonneg (fun p hp =>
    zero_le_one.trans (hweight (hP _ (hRP (hFR hp).1)).1.two_le))
  have ht0 : 0 ≤ ∏ t ∈ T, chainWeight (Y t) := Finset.prod_nonneg (fun t ht => zero_le_one.trans (hweight (hY _ ht)))
  have hsplit : (∏ p ∈ A, chainWeight p) * (∏ p ∈ F, chainWeight p) = ∏ p ∈ L, chainWeight p :=
    Finset.prod_filter_mul_prod_filter_not L (fun p => g p ∈ K) chainWeight
  rw [← hsplit] at hpath
  have h := hpath.trans (mul_le_mul ha hf hf0 ht0)
  have hK0 : 0 ≤ ∏ p ∈ K, (1+1/(p:ℚ)) := Finset.prod_nonneg (fun p hp => by positivity)
  have hfull := mul_le_mul_of_nonneg_right h hK0
  rw [Finset.prod_sdiff hK] at hfull
  calc
    _ ≤ ((∏ t ∈ T, chainWeight (Y t)) * C) *
        (∏ p ∈ K, (1+1/(p:ℚ))) := hfull
    _ = _ := by ring

/-- A ternary leaf: `p+1` is even and `3` is its only odd prime factor. -/
abbrev IsLeaf (p : ℕ) : Prop :=
  2 ∣ p+1 ∧ ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ ({3} : Finset ℕ)

/-- Canonical leaf form `p+1 = 2^v₂(p+1) 3^v₃(p+1)` (after `FixedLeaf.leaf_form` with `q = 3`). -/
theorem leaf_form {p : ℕ} (hp : IsLeaf p) :
    p+1 = 2^(p+1).factorization 2 * 3^(p+1).factorization 3 := by
  have hm : p+1 ≠ 0 := by omega
  set c := ordCompl[2] (p+1) with hc
  have he : 2^(p+1).factorization 2 * c = p+1 := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, mul_zero] at he; omega
  have hcq : c = 3 ^ c.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd hc0
    intro d hd hdc
    have hd2 : d ≠ 2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two hm hdc
    exact Finset.mem_singleton.mp (hp.2 d hd hd2 (hdc.trans (Dvd.intro_left _ he)))
  obtain ⟨n, hn⟩ : ∃ n, c = 3^n := ⟨_, hcq⟩
  have h3 : (p+1).factorization 3 = n := by
    rw [← he, hn, Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
      Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization]
    simp
  rw [h3, ← hn, he]

/-- Equal ternary exponent and `p < p'` force `2p+1 ≤ p'` (the shifts double). -/
theorem fiber_double {p p' : ℕ} (hp : IsLeaf p) (hp' : IsLeaf p')
    (hv : (p+1).factorization 3 = (p'+1).factorization 3) (hlt : p < p') : 2*p+1 ≤ p' := by
  have e := leaf_form hp
  have e' := leaf_form hp'
  rw [hv] at e
  set Q := 3 ^ (p'+1).factorization 3
  set h := (p+1).factorization 2
  set h' := (p'+1).factorization 2
  have hQ : 0 < Q := pow_pos (by norm_num) _
  have hhh : h < h' := by
    by_contra hge
    rw [not_lt] at hge
    have h1 := Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by norm_num : 0 < 2) hge)
    omega
  have h2 := Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by norm_num : 0 < 2) hhh)
  have h3 : 2*(p+1) ≤ p'+1 := by
    calc 2*(p+1) = 2^(h+1) * Q := by rw [e, pow_succ]; ring
      _ ≤ 2^h' * Q := h2
      _ = p'+1 := e'.symm
  omega

/-- Leaves above `N` with ternary exponents summing to at most `m`: one doubling chain per
exponent and at most `m+1` exponents. -/
theorem budget_leaf_bound {N m : ℕ} (hN : 4 ≤ N) {F : Finset ℕ}
    (hmin : ∀ p ∈ F, N < p) (hform : ∀ p ∈ F, IsLeaf p)
    (hsum : ∑ p ∈ F, (p+1).factorization 3 ≤ m) :
    ∏ p ∈ F, chainWeight p ≤ (((N:ℚ)+2)/((N:ℚ)-2))^(m+1) := by
  classical
  let v : ℕ → ℕ := fun p => (p+1).factorization 3
  let J := F.image v
  have hN' : (4:ℚ) ≤ N := by exact_mod_cast hN
  have hc : (1:ℚ) ≤ ((N:ℚ)+2)/((N:ℚ)-2) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hfib : ∀ j ∈ J, ∏ p ∈ F.filter (fun p => v p = j), chainWeight p ≤
      ((N:ℚ)+2)/((N:ℚ)-2) := by
    intro j _
    set G := F.filter (fun p => v p = j)
    have hG (p) (hp : p ∈ G) := Finset.mem_filter.mp hp
    have h := tail_bound G.card G (N+1) rfl (by omega)
      (fun p hp => hmin p (hG p hp).1)
      (fun p hp p' hp' hlt => fiber_double (hform p (hG p hp).1) (hform p' (hG p' hp').1)
        ((hG p hp).2.trans (hG p' hp').2.symm) hlt)
    have eq : (((N+1:ℕ):ℚ)+1)/(((N+1:ℕ):ℚ)-3) = ((N:ℚ)+2)/((N:ℚ)-2) := by
      push_cast; ring
    rw [eq] at h
    exact h
  have hJ : J.card ≤ m+1 := by
    have hpos : (J.filter (fun j => j ≠ 0)).card ≤ m := calc
      (J.filter (fun j => j ≠ 0)).card = ∑ j ∈ J.filter (fun j => j ≠ 0), 1 :=
          Finset.card_eq_sum_ones _
      _ ≤ ∑ j ∈ J.filter (fun j => j ≠ 0), j :=
          Finset.sum_le_sum (fun j hj => by have := (Finset.mem_filter.mp hj).2; omega)
      _ ≤ ∑ j ∈ J, j := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ ∑ j ∈ J, ∑ p ∈ F.filter (fun p => v p = j), v p := Finset.sum_le_sum (fun j hj => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨hp, rfl⟩))
      _ = ∑ p ∈ F, v p := Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem v hp) v
      _ ≤ m := hsum
    have hzero : (J.filter (fun j => ¬ j ≠ 0)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun a ha b hb => by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega)
    have := Finset.card_filter_add_card_filter_not (s := J) (fun j => j ≠ 0)
    omega
  rw [← Finset.prod_fiberwise_of_maps_to (g := v) (t := J) (fun p hp => Finset.mem_image_of_mem v hp)]
  calc _ ≤ ∏ j ∈ J, ((N:ℚ)+2)/((N:ℚ)-2) := Finset.prod_le_prod
        (fun j _ => Finset.prod_nonneg (fun p hp => by
          have : (N:ℚ) < p := by exact_mod_cast hmin p (Finset.mem_filter.mp hp).1
          exact div_nonneg (by linarith) (by linarith))) hfib
    _ = (((N:ℚ)+2)/((N:ℚ)-2))^J.card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ hc hJ

end Graham

def target (s v : ℕ) : ℚ := (3:ℚ)^v / 2^s

structure Data (s v B : ℕ) (X : Finset ℕ) : Prop where
  prime : ∀ r ∈ X, r.Prime ∧ 3 < r
  excl : ∀ r ∈ X, r ∉ OddIndexData.excl
  closed : ∀ r ∈ X, ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ r+1 → t ∈ X ∧ ¬ t*t ∣ r+1
  unique : ∀ t ∈ X, ∀ r ∈ X, ∀ u ∈ X, t ∣ r+1 → t ∣ u+1 → r = u
  budget : spent X ≤ v - 1
  window : (B:ℚ) * target s v < ((B:ℚ)+1) * weight X ∧ weight X < target s v

/-- Attachment factor per open top times one doubling leaf chain per possible ternary exponent. -/
def envelope (v N : ℕ) (K : Finset ℕ) : ℚ :=
  (((N:ℚ)+2)/N)^(tops K).card * (((N:ℚ)+2)/((N:ℚ)-2))^(v - spent K)

/-- What the structural half supplies for every `K ⊆ X` and horizon `N` (no upper limit on `N`). -/
def Gap (v : ℕ) (X : Finset ℕ) : Prop := ∀ K ⊆ X, ∀ N : ℕ, 4 ≤ N →
  (∀ r ∈ X \ K, N < r) → weight X ≤ weight K * envelope v N K

/-- The finite certificate for a terminal pair `(s,v)`. -/
def Finite (s v B : ℕ) : Prop := ∀ X : Finset ℕ, Data s v B X → Gap v X → False

/-- The least unseen prime `r` of `X` (above the known part `K`) has `r+1 = 2^h 3^j ∏ U` with
`h ≥ 1`, `j = v₃(r+1)` and `U` a set of tops of `K`. -/
theorem Data.least_shift {s v B r : ℕ} {X K : Finset ℕ} (c : Data s v B X)
    (hK : K ⊆ X) (hr : r ∈ X \ K) (hmin : ∀ t ∈ X \ K, r ≤ t) :
    ∃ h : ℕ, 1 ≤ h ∧ ∃ U ⊆ tops K, r+1 = 2^h * 3^(r+1).factorization 3 * ∏ t ∈ U, t := by
  classical
  let n := r+1
  have hrx := (Finset.mem_sdiff.mp hr).1
  have hro := c.prime r hrx
  have hr2 : r ≠ 2 := by have := hro.2; omega
  have hn : n ≠ 0 := by dsimp [n]; omega
  have h2d : 2 ∣ n := even_iff_two_dvd.mp ((hro.1.odd_of_ne_two hr2).add_one)
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hn⟩
  let A := n.primeFactors.erase 2
  let U := A.erase 3
  have ht {t} (hm : t ∈ U) : t ∈ tops K ∧ n.factorization t = 1 := by
    obtain ⟨ht3, hA⟩ := Finset.mem_erase.mp hm
    obtain ⟨ht2, hpf⟩ := Finset.mem_erase.mp hA
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hd := Nat.dvd_of_mem_primeFactors hpf
    obtain ⟨htX, hsq⟩ := c.closed r hrx t hpr ht2 ht3 hd
    have hh := two_mul_le_succ hpr ht2 hro.1 hr2 hd
    have htK : t ∈ K := by
      by_contra hnot
      have := hmin t (Finset.mem_sdiff.mpr ⟨htX, hnot⟩)
      have := hpr.two_le
      omega
    refine ⟨Finset.mem_filter.mpr ⟨htK, fun u hu hdu =>
      (Finset.mem_sdiff.mp hr).2 ((c.unique t htX r hrx u (hK hu) hd hdu).symm ▸ hu)⟩, ?_⟩
    have hpos := hpr.factorization_pos_of_dvd hn hd
    have hsq' : ¬ t^2 ∣ n := by simpa only [pow_two] using hsq
    have hlt : ¬ 2 ≤ n.factorization t := fun h => hsq' ((hpr.pow_dvd_iff_le_factorization hn).mpr h)
    omega
  have hprod : (∏ t ∈ U, t^n.factorization t) = ∏ t ∈ U, t :=
    Finset.prod_congr rfl (fun t hm => by rw [(ht hm).2, pow_one])
  have hself : (∏ t ∈ n.primeFactors, t^n.factorization t) = n :=
    Nat.prod_factorization_pow_eq_self hn
  rw [← Finset.mul_prod_erase _ _ h2mem] at hself
  change 2^n.factorization 2 * (∏ t ∈ A, t^n.factorization t) = n at hself
  refine ⟨_, Nat.prime_two.factorization_pos_of_dvd hn h2d, U, fun t hm => (ht hm).1, ?_⟩
  by_cases h3A : 3 ∈ A
  · rw [← Finset.mul_prod_erase _ _ h3A] at hself
    change 2^n.factorization 2 * (3^n.factorization 3 * ∏ t ∈ U, t^n.factorization t) = n at hself
    simpa only [← mul_assoc, hprod] using hself.symm
  · have hu : U = A := Finset.erase_eq_of_notMem h3A
    have h30 : n.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (fun h3 =>
      h3A (Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn⟩⟩))
    rw [← hu, hprod] at hself
    change n = 2^n.factorization 2 * 3^n.factorization 3 * ∏ t ∈ U, t
    rw [h30, pow_zero, mul_one]
    exact hself.symm

/-- The coarse Graham envelope for every `Data` set. -/
theorem gap {s v B : ℕ} (hv : 1 ≤ v) {X : Finset ℕ} (c : Data s v B X) : Gap v X := by
  classical
  intro K hK N hN hmiss
  have hsplit : spent (X \ K) + spent K = spent X := Finset.sum_sdiff hK
  have hbudget := c.budget
  have hleaf : ∀ F ⊆ X \ K, (∀ p ∈ F, IsLeaf p) →
      (∏ p ∈ F, chainWeight p) ≤ (((N:ℚ)+2)/((N:ℚ)-2))^(v - spent K) := by
    intro F hF hform
    have h1 : ∑ p ∈ F, (p+1).factorization 3 ≤ spent (X \ K) := Finset.sum_le_sum_of_subset hF
    have h := budget_leaf_bound (m := v - 1 - spent K) hN (fun p hp => hmiss p (hF hp)) hform
      (by omega)
    rwa [show v - 1 - spent K + 1 = v - spent K by omega] at h
  have hbound := partial_weight_of_leaf_bound (P := X) (S := ({3} : Finset ℕ)) (K := K)
    (T := tops K) (Y := fun _ => N+1) (C := (((N:ℚ)+2)/((N:ℚ)-2))^(v - spent K))
    (fun r hr => ⟨(c.prime r hr).1, by have := (c.prime r hr).2; omega⟩) hK (fun _ _ => by omega)
    (fun r hr t ht ht2 ht3 hd => (c.closed r hr t ht ht2 (by simpa using ht3) hd).1)
    c.unique
    (fun r hr t ht hd => ⟨Finset.mem_filter.mpr ⟨ht, fun u hu hdu =>
      (Finset.mem_sdiff.mp hr).2
        ((c.unique t (hK ht) r (Finset.mem_sdiff.mp hr).1 u (hK hu) hd hdu).symm ▸ hu)⟩,
      hmiss r hr⟩)
    hleaf
  have chain : chainWeight (N+1) = ((N:ℚ)+2)/N := by simp [chainWeight]; ring
  rw [Finset.prod_const, chain] at hbound
  calc weight X ≤ _ := hbound
    _ = weight K * envelope v N K := by unfold weight envelope; ring

/-- Every odd source consumes at least one of the terminal ternary units. -/
theorem extract {p s v B : ℕ} (hodd : Odd p) (hs : s ≤ p) (hB : B < 2^p) {T : Finset ℕ}
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (E : (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-s)*3^v*(∏ r ∈ T, r)) : Data s v B T := by
  classical
  -- Match the merged balance lemma by moving a binary factor to the left.
  have hpow : 2^(p+1) = 2^(p-s) * 2^(s+1) := by rw [← pow_add]; congr 1; omega
  have E' : (2^p+1) * 2^(s+1) * ∏ r ∈ T, (r+1) = 2^(p+1) * 3^v * ∏ r ∈ T, r := by
    rw [hpow, mul_right_comm, E]; ring
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^v → c ∈ ({3} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp
      (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
    (fun r hr => ⟨(hT r hr).1, by have := (hT r hr).2.1; omega⟩) hK E'
  have hn3 {t : ℕ} (ht : t ≠ 3) : t ∉ ({3} : Finset ℕ) := by simpa using ht
  obtain ⟨d, hsource, _⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z := 2) hodd
  change 1+2^p = 3*d at hsource
  -- the ternary count `v₃(2^p+1) + spent T = v`
  have hA0 : ∀ r ∈ T, r+1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
  have hP0 : (∏ r ∈ T, (r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hA0
  have hD0 : (∏ r ∈ T, r) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun r hr => (hT r hr).1.ne_zero)
  have hA3 : (∏ r ∈ T, (r+1)).factorization 3 = spent T := by
    rw [Nat.factorization_prod hA0, Finsupp.finsetSum_apply]; rfl
  have hD3 : (∏ r ∈ T, r).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain ⟨q, hq, hd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hT q hq).1).mp hd
    have := (hT q hq).2.1
    omega
  have h3seed : 1 ≤ (2^p+1).factorization 3 :=
    (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp ⟨d, by rw [Nat.add_comm]; exact hsource⟩
  have hcount : (2^p+1).factorization 3 + spent T = v := by
    have h := congrArg (fun n => n.factorization 3) E
    rw [Nat.factorization_mul (by positivity) hP0, Nat.factorization_mul (by positivity) hD0,
      Nat.factorization_mul (by positivity) (by positivity)] at h
    simp only [Finsupp.coe_add, Pi.add_apply, hA3, hD3, Nat.factorization_pow,
      Nat.prime_two.factorization, Nat.prime_three.factorization, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul] at h
    norm_num at h
    omega
  -- the weight window: `(2^p+1) · weight T = (3^v/2^s) · 2^p`
  have hEq : ((2:ℚ)^p+1) * ∏ r ∈ T, ((r:ℚ)+1) = 2^(p-s) * 3^v * ∏ r ∈ T, (r:ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have hDpos : (0:ℚ) < ∏ r ∈ T, (r:ℚ) :=
    Finset.prod_pos (fun r hr => by exact_mod_cast (hT r hr).1.pos)
  have hw : weight T * ∏ r ∈ T, (r:ℚ) = ∏ r ∈ T, ((r:ℚ)+1) := by
    rw [weight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun r hr => ?_)
    have : (r:ℚ) ≠ 0 := by exact_mod_cast (hT r hr).1.ne_zero
    field_simp
  have h2p : (2:ℚ)^p = 2^(p-s) * 2^s := by rw [← pow_add, Nat.sub_add_cancel hs]
  have key : ((2:ℚ)^p+1) * weight T = target s v * 2^p := by
    apply mul_right_cancel₀ hDpos.ne'
    rw [mul_assoc, hw, hEq, target, h2p]
    field_simp
  have ht : 0 < target s v := by unfold target; positivity
  have hBp : (B:ℚ) < 2^p := by exact_mod_cast hB
  have h2pos : (0:ℚ) < 2^p := by positivity
  refine ⟨fun r hr => ⟨(hT r hr).1, (hT r hr).2.1⟩, fun r hr => (hT r hr).2.2,
    fun r hr t ht ht2 ht3 hd => ⟨F1 t ht ht2 (hn3 ht3) r hr hd, F6 t ht ht2 (hn3 ht3) r hr⟩,
    fun t ht r hr u hu hd hd' => F3 t (hT t ht).1 (by have := (hT t ht).2.1; omega)
      (hn3 (by have := (hT t ht).2.1; omega)) r hr u hu hd hd',
    by omega, ?_, ?_⟩
  · have hpos : 0 < ((2:ℚ)^p+1) * (((B:ℚ)+1) * weight T - B * target s v) := by
      have e : ((2:ℚ)^p+1) * (((B:ℚ)+1) * weight T - B * target s v) = target s v * (2^p - B) := by
        linear_combination ((B:ℚ)+1) * key
      rw [e]
      exact mul_pos ht (by linarith)
    have := pos_of_mul_pos_right hpos (by positivity)
    linarith
  · nlinarith

theorem steps {s v bits : ℕ} (hv : 2 ≤ v) {X : Finset ℕ} (c : Data s v (2^bits) X) :
    OddIndexData.Steps s v bits X := by
  classical
  refine ⟨fun p hp => ⟨(c.prime p hp).1, (c.prime p hp).2, c.excl p hp⟩, ?_, ?_⟩
  · change (2:ℚ)^s * weight X < 3^v
    have hu : weight X < (3:ℚ)^v / 2^s := c.window.2
    simpa [mul_comm] using (lt_div_iff₀ (by positivity)).mp hu
  · intro K hK p hp hlt hmin hbits
    obtain ⟨j, hj, U, hU, he⟩ := c.least_shift hK hp hmin
    refine ⟨j, (p+1).factorization 3, hj, ?_, U, hU, he⟩
    have hsub : insert p K ⊆ X := Finset.insert_subset (Finset.mem_sdiff.mp hp).1 hK
    have hsum : spent (insert p K) ≤ v-1 := (Finset.sum_le_sum_of_subset hsub).trans c.budget
    unfold OddIndexData.spent at hsum
    rw [Finset.sum_insert (Finset.mem_sdiff.mp hp).2] at hsum
    change spent K + (p+1).factorization 3 + 1 ≤ v
    unfold OddIndexData.spent
    omega

theorem search_gap {s v bits : ℕ} {X : Finset ℕ} (c : Data s v (2^bits) X) (g : Gap v X) :
    OddIndexData.Gap s v bits X := by
  intro K hK N hN _ hmiss
  have w := c.window.1
  change ((2^bits : ℕ):ℚ) * ((3:ℚ)^v / 2^s) < (((2^bits : ℕ):ℚ)+1) * weight X at w
  push_cast at w
  field_simp at w
  have low : (3:ℚ)^v * 2^bits < 2^s * (2^bits+1) * weight X := by linarith only [w]
  have h := mul_le_mul_of_nonneg_left (g K hK N hN hmiss) (by positivity : (0:ℚ) ≤ 2^s * (2^bits+1))
  change (3:ℚ)^v * 2^bits < 2^s * (2^bits+1) *
    (weight K * (((N:ℚ)+2)/N)^(tops K).card * (((N:ℚ)+2)/((N:ℚ)-2))^(v-spent K))
  simpa only [envelope, mul_assoc] using low.trans_le h

theorem bound {d s v bits : ℕ} (hs : s ≤ d) (hv : 2 ≤ v) (hd : Odd d) (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ OddIndexData.excl)
    (E : (2^d+1)*(∏ r ∈ T, (r+1)) = 2^(d-s)*3^v*(∏ r ∈ T, r))
    (finite : OddIndexData.Finite s v bits) : d ≤ bits := by
  by_contra! large
  have hB := Nat.pow_lt_pow_right (by decide : 1 < 2) large
  have c := extract hd hs hB hT E
  exact finite T (steps hv c) (search_gap c (gap (by omega) c))

theorem H1_of_finite (finite : OddIndexData.Finite 6 4 56) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2.H1 := by
  refine ⟨56, ?_⟩
  intro d hd odd _ T hT E
  exact bound (by omega) (by decide) odd T hT E finite

end OddIndexStructure

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2.H1 :=
  OddIndexStructure.H1_of_finite OddIndexCert.finite

