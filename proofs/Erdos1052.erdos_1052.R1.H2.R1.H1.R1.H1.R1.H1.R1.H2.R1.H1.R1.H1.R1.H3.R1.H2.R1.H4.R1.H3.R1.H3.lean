import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1

/-! Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H3 (5, 7, 11 peeled, 17 not in R, 3-weight 2).
Uses an accelerated dyadic search with exact Mersenne tail bounds up to 2^89 - 1,
gap teleportation, ordered-parent modular/trial-division bounds, and sharp child bounds,
building on the framework of @aroth01, @Raimo33, and @Saevarl. -/

namespace OMA.H3H2_H4_H3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

-- Section 1. Kernel-evaluated search functions.

def P47 : ℕ := 307444891294245705
def P97 : ℕ := 1152783981972759212376551073665878035
def NGAP_CAP : ℕ := 170141183460469231731687303715884105728

def MN0 : ℕ := 13803492693581127574869511724554050904902217944340773110325048447598592
def MD0 : ℕ := 12735221875782361632346668674483447062915938651074492134639552640840625
def MN1 : ℕ := 862718293348820473429344482784628181556388621521298319395315527974912
def MD1 : ℕ := 849014791718824108823111244965563137527729243404966142309303509389375
def MN2 : ℕ := 13479973333575319897333507543509815336818572211270286240551805124608
def MD2 : ℕ := 13476425265378160457509702301040684722662368942935970512846087450625
def MN3 : ℕ := 3291009114642412084309938365114701009965471731267159726697218048
def MD3 : ℕ := 3290946340751687535411404713318848528122678618543582542819557375
def MN4 : ℕ := 50216813883093446110686315385661331328818843555712276103168
def MD4 : ℕ := 50216622274382963842395738358416854018809470031946021863425
def MN5 : ℕ := 191561942608236107294793378393788647952342390272950272
def MD5 : ℕ := 191561942429830145540394892705190884436393380833918975
def MN6 : ℕ := 178405961588244985132285746181186892047843328
def MD6 : ℕ := 178405961588244984977543240117592853078605825
def MN7 : ℕ := 154742504910672534362390528
def MD7 : ℕ := 154742504910672534362390527

def smallComp (v : ℕ) : Bool :=
  cond (Nat.blt 97 v) (not (Nat.beq (Nat.gcd v P97) 1))
    (cond (Nat.blt 47 v) (not (Nat.beq (Nat.gcd v P47) 1))
      (cond (Nat.blt 7 v) (not (Nat.beq (Nat.gcd v 105) 1)) false))

def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => Nat.mod 1 v
  | Nat.succ _, _, 0 => Nat.mod 1 v
  | Nat.succ f, b, Nat.succ e0 =>
    Nat.mod (Nat.mul (Nat.pow (powMod v f b (Nat.div (Nat.succ e0) 256)) 256)
      (Nat.pow b (Nat.mod (Nat.succ e0) 256))) v

def comp (fu v : ℕ) : Bool :=
  and (Nat.blt 3 v) (not (Nat.beq (powMod v fu 3 (Nat.sub v 1)) 1))

def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => or (Nat.beq v x) (memB v t)

def isBad (v : ℕ) : Bool := or (Nat.beq v 17) (or (Nat.beq v 47) (or (Nat.beq v 61) (Nat.beq v 191)))
def isMust (v : ℕ) : Bool := Nat.beq v 9343
def mustKill (N Pi : ℕ) : Bool := and (Nat.blt 9343 N) (not (Nat.beq (Nat.mod Pi 9343) 0))

def stepP (N cw pc pw : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul (Nat.div pw pc) cw) (Nat.mul 2 N)) (Nat.div pw pc) (Nat.div (Nat.div pw pc) 2)

def genLeaf (N : ℕ) (acc : List ℕ) : ℕ → List ℕ
  | 0 => acc
  | Nat.succ y =>
    cond (and (Nat.blt N (Nat.succ y)) (Nat.blt (Nat.succ y) (Nat.mul 2 N)))
      (cond (smallComp y) acc (y :: acc))
      acc

def gen (N : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → List ℕ → List ℕ
  | [], w, pw, acc => genLeaf N acc (Nat.mul pw w)
  | e :: t, w, pw, acc =>
    cond (Nat.ble (Nat.mul e.1 w) N)
      (gen N t (Nat.mul e.1 w) (stepP N (Nat.mul e.1 w) e.2 pw) (gen N t w pw acc))
      (gen N t w pw acc)

def genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | Nat.succ k, w, pw, acc =>
    cond (and (Nat.ble w N) (not (Nat.beq (Nat.mod (Nat.mul w S) (Nat.pow 3 7)) 0)))
      (genZ N OQ S k (Nat.mul 3 w) (stepP N (Nat.mul 3 w) 2 pw) (gen N OQ w pw acc))
      acc

def dead (fu ng : ℕ) (F : List ℕ) (v : ℕ) : Bool :=
  or (Nat.blt v ng) (or (comp fu v) (or (isBad v) (memB v F)))

def firstLive (fu ng : ℕ) (F : List ℕ) : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | v :: r => cond (dead fu ng F v) (firstLive fu ng F r) (some (v, r))

def keepO (y1 : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: t => cond (Nat.beq (Nat.mod y1 e.1) 0) (keepO y1 t) (e :: keepO y1 t)

def isClosed (y : ℕ) : Bool := Nat.beq y 547

def consO (y PN : ℕ) (OQ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cond (isClosed y) OQ ((y, cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN) :: OQ)

def insOQ (e : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [e]
  | a :: t => cond (Nat.blt e.1 a.1) (e :: a :: t) (a :: insOQ e t)

def sortOQ : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: t => insOQ e (sortOQ t)

def keepR (y D S2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | v :: t =>
    cond (and (not (Nat.beq v y)) (and (Nat.beq (Nat.gcd (Nat.succ v) D) 1)
        (not (Nat.beq (Nat.mod (Nat.mul (Nat.succ v) S2) (Nat.pow 3 7)) 0))))
      (v :: keepR y D S2 t) (keepR y D S2 t)

def keepGe (N : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: t => cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t)

def upOkA (Pi S : ℕ) : Bool := Nat.ble (Nat.mul 4374 Pi) (Nat.mul 2188 S)

def ledgerGo (S : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | Nat.succ k, r =>
    cond (Nat.beq (Nat.mod (Nat.mul (Nat.pow 3 (Nat.succ r)) S) (Nat.pow 3 7)) 0) r (ledgerGo S k (Nat.succ r))

def ledgerLeftA (S : ℕ) : ℕ := ledgerGo S 6 0

def mPair (N : ℕ) : ℕ × ℕ :=
  cond (Nat.ble N 524287)
    (cond (Nat.ble N 127)
      (cond (Nat.ble N 31) (MN0, MD0) (MN1, MD1))
      (cond (Nat.ble N 8191) (MN2, MD2)
        (cond (Nat.ble N 131071) (MN3, MD3) (MN4, MD4))))
    (cond (Nat.ble N 2305843009213693951)
      (cond (Nat.ble N 2147483647) (MN5, MD5) (MN6, MD6))
      (cond (Nat.ble N 618970019642690137449562111) (MN7, MD7) (Nat.succ N, Nat.sub N 3)))

def minNat (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
def maxNat (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

def ngap (Pi S : ℕ) : ℕ :=
  minNat (Nat.succ (Nat.div (Nat.mul 2188 S) (Nat.sub (Nat.mul 4374 Pi) (Nat.mul 2188 S)))) NGAP_CAP

def pow2Go (n : ℕ) : List ℕ → ℕ → ℕ
  | [], p => p
  | s :: rest, p =>
    cond (Nat.ble (Nat.mul p s) n) (pow2Go n rest (Nat.mul p s)) (pow2Go n rest p)

def pow2Of (n : ℕ) : ℕ :=
  pow2Go n [18446744073709551616, 4294967296, 65536, 256, 16, 4, 2] 1

def fuGo (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, fu, _ => fu
  | Nat.succ k, fu, p256 =>
    cond (Nat.ble (Nat.mul 2 n) p256) fu (fuGo n k (Nat.succ fu) (Nat.mul 256 p256))

def fuOf (n : ℕ) : ℕ := fuGo n 16 1 256

def liftQAux (N v1 : ℕ) : ℕ := cond (Nat.blt N v1) v1 (Nat.mul 2 v1)

def liftQ (N PN q pq : ℕ) : ℕ :=
  cond (Nat.blt N (Nat.mul 2 q)) (Nat.mul 2 q) (liftQAux N (Nat.mul (Nat.div PN pq) q))

def mod3Pair (Ljoint v : ℕ) : ℕ × ℕ :=
  cond (Nat.beq (Nat.mod (Nat.sub v 1) 3) 0)
    (cond (and (not (Nat.beq Ljoint 0)) (Nat.ble Ljoint (Nat.sub (Nat.mul 2 v) 1)))
      (Nat.succ Ljoint, Nat.sub Ljoint 1)
      (Nat.mul 2 v, Nat.sub (Nat.mul 2 v) 2))
    (cond (and (not (Nat.beq Ljoint 0)) (Nat.ble Ljoint (Nat.sub v 1)))
      (Nat.succ Ljoint, Nat.sub Ljoint 1)
      (v, Nat.sub v 2))

def lowMod3Loop (N PN : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], num, den => Nat.blt num den
  | [(q, pq)], num, den =>
    match mod3Pair 0 (liftQ N PN q pq) with
    | (fn, fd) => Nat.blt (Nat.mul num fn) (Nat.mul den fd)
  | (q, pq) :: (q2, pq2) :: rest, num, den =>
    cond (Nat.ble (Nat.sub (Nat.mul 2 (Nat.mul q q2)) 1) N)
      (lowMod3Loop N PN ((q2, pq2) :: rest) (Nat.mul num (Nat.succ N)) (Nat.mul den (Nat.sub N 1)))
      (match mod3Pair (Nat.sub (Nat.mul 2 (Nat.mul q q2)) 1) (liftQ N PN q pq) with
       | (fn, fd) => lowMod3Loop N PN ((q2, pq2) :: rest) (Nat.mul num fn) (Nat.mul den fd))

def badSolo (F : List ℕ) (y : ℕ) : Bool :=
  or (Nat.beq (Nat.mod y 3) 0) (or (isBad y) (or (memB y F) (smallComp y)))

def gcd3Pair (F : List ℕ) (Ljoint : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, v =>
    cond (and (not (Nat.beq Ljoint 0)) (Nat.ble Ljoint (Nat.sub v 1)))
      (Nat.succ Ljoint, Nat.sub Ljoint 1)
      (v, Nat.sub v 2)
  | Nat.succ k, v =>
    cond (and (not (Nat.beq Ljoint 0)) (Nat.ble Ljoint (Nat.sub v 1)))
      (Nat.succ Ljoint, Nat.sub Ljoint 1)
      (cond (badSolo F (Nat.sub v 1))
        (gcd3Pair F Ljoint k (Nat.mul 2 v))
        (cond (and (Nat.ble 8 (Nat.sub v 1))
              (and (or (Nat.beq Ljoint 0) (Nat.ble (Nat.mul 2 (Nat.sub v 1)) Ljoint))
                (smallComp (Nat.sub (Nat.mul 2 (Nat.sub v 1)) 1))))
          (Nat.mul 4 v, Nat.sub (Nat.mul 4 (Nat.sub v 1)) 1)
          (v, Nat.sub v 2)))

def lowGcd3Loop (N PN : ℕ) (F : List ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], num, den => Nat.blt num den
  | [(q, pq)], num, den =>
    match gcd3Pair F 0 3 (liftQ N PN q pq) with
    | (fn, fd) => Nat.blt (Nat.mul num fn) (Nat.mul den fd)
  | (q, pq) :: (q2, pq2) :: rest, num, den =>
    cond (Nat.ble (Nat.sub (Nat.mul 2 (Nat.mul q q2)) 1) N)
      (lowGcd3Loop N PN F ((q2, pq2) :: rest) (Nat.mul num (Nat.succ N)) (Nat.mul den (Nat.sub N 1)))
      (match gcd3Pair F (Nat.sub (Nat.mul 2 (Nat.mul q q2)) 1) 3 (liftQ N PN q pq) with
       | (fn, fd) => lowGcd3Loop N PN F ((q2, pq2) :: rest) (Nat.mul num fn) (Nat.mul den fd))

def lowOkFast (OQ : List (ℕ × ℕ)) (S Pi L : ℕ) : Bool :=
  and (Nat.ble 8 L)
    (match mPair L with
    | (mn, md) =>
      Nat.blt
        (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 256) 1) 2188) S) mn)
          (Nat.pow (Nat.succ L) (Nat.add (List.length OQ) (ledgerLeftA S))))
        (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 256)) 2187) Pi) md)
          (Nat.pow (Nat.sub L 1) (Nat.add (List.length OQ) (ledgerLeftA S)))))

def lowOkBoundary (OQ : List (ℕ × ℕ)) (F : List ℕ) (S Pi N PN ng : ℕ) : Bool :=
  and (Nat.ble 8 N)
    (match mPair N with
    | (mn, md) =>
      or
        (Nat.blt
          (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 256) 1) 2188) S) mn)
            (Nat.pow (Nat.succ N) (Nat.add (List.length OQ) (ledgerLeftA S))))
          (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 256)) 2187) Pi) md)
            (Nat.pow (Nat.sub N 1) (Nat.add (List.length OQ) (ledgerLeftA S)))))
        (and (Nat.beq (ledgerLeftA S) 0)
          (or (lowMod3Loop N PN (sortOQ OQ)
                (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 256) 1) 2188) S) mn)
                (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 256)) 2187) Pi) md))
            (and (Nat.ble (Nat.mul 2 ng) N)
              (lowGcd3Loop N PN F (sortOQ OQ)
                (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 256) 1) 2188) S) mn)
                (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 256)) 2187) Pi) md))))))

def advN (N : ℕ) : ℕ := Nat.sub (Nat.mul 2 N) 1
def advP (PN N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 PN) N') (Nat.mul 2 PN) PN
def advFu (fu N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 N') (Nat.pow 256 fu)) fu (Nat.succ fu)

def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a b) (eqL s t)
  | _, _ => false

def eqP : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a.1 b.1) (and (Nat.beq a.2 b.2) (eqP s t))
  | _, _ => false

abbrev Hole := ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)

def isHole : List Hole → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → Bool
  | [], _, _, _, _, _, _, _ => false
  | h :: t, Pi, N, S, PN, fu, F, OQ =>
    or (and (Nat.beq h.1 Pi) (and (Nat.beq h.2.1 N) (and (Nat.beq h.2.2.1 S) (and (Nat.beq h.2.2.2.1 PN)
        (and (Nat.beq h.2.2.2.2.1 fu) (and (eqL h.2.2.2.2.2.1 F) (eqP h.2.2.2.2.2.2 OQ)))))))
      (isHole t Pi N S PN fu F OQ)

def search (holes : List Hole) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | Nat.succ f, N, PN, fu, F, OQ, S, Pi, l =>
    or (upOkA Pi S)
      (match ngap Pi S with
      | 0 => false
      | Nat.succ ng0 =>
        cond (Nat.ble (advN N) (Nat.succ ng0))
          (match pow2Of (Nat.succ ng0), fuOf (Nat.succ ng0) with
          | 0, _ => false
          | _, 0 => false
          | Nat.succ pn0, Nat.succ fu0 =>
            or (mustKill (Nat.succ ng0) Pi)
              (or (lowOkBoundary OQ (keepGe (Nat.succ ng0) F) S Pi (Nat.succ ng0) (Nat.succ pn0) (Nat.succ ng0))
                (or (isHole holes Pi (Nat.succ ng0) S (Nat.succ pn0) (Nat.succ fu0) (keepGe (Nat.succ ng0) F) OQ)
                  (search holes f (Nat.succ ng0) (Nat.succ pn0) (Nat.succ fu0) (keepGe (Nat.succ ng0) F) OQ S Pi
                    (genZ (Nat.succ ng0) OQ S 7 1 (Nat.mul 2 (Nat.succ pn0)) [])))))
          (or (lowOkFast OQ S Pi (maxNat N (Nat.succ ng0)))
            (match firstLive fu (Nat.succ ng0) F l with
            | none =>
              match advN N with
              | 0 => false
              | Nat.succ n20 =>
                match advP PN (Nat.succ n20), advFu fu (Nat.succ n20) with
                | 0, _ => false
                | _, 0 => false
                | Nat.succ pn0, Nat.succ fu0 =>
                  or (mustKill (Nat.succ n20) Pi)
                    (or (lowOkBoundary OQ (keepGe (Nat.succ n20) F) S Pi (Nat.succ n20) (Nat.succ pn0) (Nat.succ ng0))
                      (or (isHole holes Pi (Nat.succ n20) S (Nat.succ pn0) (Nat.succ fu0) (keepGe (Nat.succ n20) F) OQ)
                        (search holes f (Nat.succ n20) (Nat.succ pn0) (Nat.succ fu0) (keepGe (Nat.succ n20) F) OQ S Pi
                          (genZ (Nat.succ n20) OQ S 7 1 (Nat.mul 2 (Nat.succ pn0)) []))))
            | some (y, r) =>
              and (search holes f N PN fu F (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi)
                    (keepR y (Nat.gcd (Nat.succ y) Pi) (Nat.mul (Nat.succ y) S) r))
                (or (isMust y) (search holes f N PN fu F OQ S Pi r)))))

-- Section 2. Unfolding lemmas.

theorem powMod_zero (v b e : ℕ) : powMod v 0 b e = 1 % v := rfl
theorem powMod_succ_zero (v f b : ℕ) : powMod v (f + 1) b 0 = 1 % v := rfl
theorem powMod_succ_succ (v f b e0 : ℕ) :
    powMod v (f + 1) b (e0 + 1) = (powMod v f b ((e0 + 1) / 256)) ^ 256 * b ^ ((e0 + 1) % 256) % v := rfl
theorem comp_eq (fu v : ℕ) : comp fu v = (Nat.blt 3 v && !(Nat.beq (powMod v fu 3 (v - 1)) 1)) := rfl
theorem memB_cons (v x : ℕ) (t : List ℕ) : memB v (x :: t) = (Nat.beq v x || memB v t) := rfl
theorem stepP_eq (N cw pc pw : ℕ) :
    stepP N cw pc pw = cond (Nat.ble (pw / pc * cw) (2 * N)) (pw / pc) (pw / pc / 2) := rfl
theorem genLeaf_zero (N : ℕ) (acc : List ℕ) : genLeaf N acc 0 = acc := rfl
theorem genLeaf_succ (N : ℕ) (acc : List ℕ) (y : ℕ) : genLeaf N acc (y + 1) =
    cond (Nat.blt N (y + 1) && Nat.blt (y + 1) (2 * N)) (cond (smallComp y) acc (y :: acc)) acc := rfl
theorem gen_nil (N w pw : ℕ) (acc : List ℕ) : gen N [] w pw acc = genLeaf N acc (pw * w) := rfl
theorem gen_cons (N : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) : gen N (e :: t) w pw acc =
    cond (Nat.ble (e.1 * w) N) (gen N t (e.1 * w) (stepP N (e.1 * w) e.2 pw) (gen N t w pw acc))
      (gen N t w pw acc) := rfl
theorem genZ_zero (N : ℕ) (OQ : List (ℕ × ℕ)) (S w pw : ℕ) (acc : List ℕ) : genZ N OQ S 0 w pw acc = acc := rfl
theorem genZ_succ (N : ℕ) (OQ : List (ℕ × ℕ)) (S k w pw : ℕ) (acc : List ℕ) : genZ N OQ S (k + 1) w pw acc =
    cond (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0))
      (genZ N OQ S k (3 * w) (stepP N (3 * w) 2 pw) (gen N OQ w pw acc)) acc := rfl
theorem dead_eq (fu ng : ℕ) (F : List ℕ) (v : ℕ) :
    dead fu ng F v = (Nat.blt v ng || (comp fu v || (isBad v || memB v F))) := rfl
theorem firstLive_cons (fu ng : ℕ) (F : List ℕ) (v : ℕ) (r : List ℕ) :
    firstLive fu ng F (v :: r) = cond (dead fu ng F v) (firstLive fu ng F r) (some (v, r)) := rfl
theorem keepO_cons (y1 : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    keepO y1 (e :: t) = cond (Nat.beq (y1 % e.1) 0) (keepO y1 t) (e :: keepO y1 t) := rfl
theorem consO_eq (y PN : ℕ) (OQ : List (ℕ × ℕ)) :
    consO y PN OQ = cond (isClosed y) OQ ((y, cond (Nat.ble (2 * PN) y) (2 * PN) PN) :: OQ) := rfl
theorem insOQ_nil (e : ℕ × ℕ) : insOQ e [] = [e] := rfl
theorem insOQ_cons (e a : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    insOQ e (a :: t) = cond (Nat.blt e.1 a.1) (e :: a :: t) (a :: insOQ e t) := rfl
theorem sortOQ_nil : sortOQ [] = [] := rfl
theorem sortOQ_cons (e : ℕ × ℕ) (t : List (ℕ × ℕ)) : sortOQ (e :: t) = insOQ e (sortOQ t) := rfl
theorem keepR_cons (y D S2 v : ℕ) (t : List ℕ) : keepR y D S2 (v :: t) =
    cond (!(Nat.beq v y) && (Nat.beq (Nat.gcd (v + 1) D) 1 && !(Nat.beq ((v + 1) * S2 % 3 ^ 7) 0)))
      (v :: keepR y D S2 t) (keepR y D S2 t) := rfl
theorem keepGe_cons (N x : ℕ) (t : List ℕ) :
    keepGe N (x :: t) = cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t) := rfl
theorem upOkA_eq (Pi S : ℕ) : upOkA Pi S = Nat.ble (4374 * Pi) (2188 * S) := rfl
theorem ledgerGo_succ (S k r : ℕ) : ledgerGo S (k + 1) r =
    cond (Nat.beq (3 ^ (r + 1) * S % 3 ^ 7) 0) r (ledgerGo S k (r + 1)) := rfl
theorem ngap_eq (Pi S : ℕ) : ngap Pi S = minNat (2188 * S / (4374 * Pi - 2188 * S) + 1) NGAP_CAP := rfl
theorem advN_eq (N : ℕ) : advN N = 2 * N - 1 := rfl
theorem advP_eq (PN N' : ℕ) : advP PN N' = cond (Nat.ble (2 * PN) N') (2 * PN) PN := rfl
theorem advFu_eq (fu N' : ℕ) : advFu fu N' = cond (Nat.ble (2 * N') (256 ^ fu)) fu (fu + 1) := rfl
theorem liftQ_eq (N PN q pq : ℕ) :
    liftQ N PN q pq = cond (Nat.blt N (2 * q)) (2 * q) (liftQAux N (PN / pq * q)) := rfl
theorem liftQAux_eq (N v1 : ℕ) : liftQAux N v1 = cond (Nat.blt N v1) v1 (2 * v1) := rfl
theorem mod3Pair_eq (Ljoint v : ℕ) : mod3Pair Ljoint v =
    cond (Nat.beq ((v - 1) % 3) 0)
      (cond (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (2 * v - 1)) (Ljoint + 1, Ljoint - 1) (2 * v, 2 * v - 2))
      (cond (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (v - 1)) (Ljoint + 1, Ljoint - 1) (v, v - 2)) := rfl
theorem gcd3Pair_zero (F : List ℕ) (Ljoint v : ℕ) : gcd3Pair F Ljoint 0 v =
    cond (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (v - 1)) (Ljoint + 1, Ljoint - 1) (v, v - 2) := rfl
theorem gcd3Pair_succ (F : List ℕ) (Ljoint k v : ℕ) : gcd3Pair F Ljoint (k + 1) v =
    cond (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (v - 1))
      (Ljoint + 1, Ljoint - 1)
      (cond (badSolo F (v - 1))
        (gcd3Pair F Ljoint k (2 * v))
        (cond (Nat.ble 8 (v - 1) && ((Nat.beq Ljoint 0 || Nat.ble (2 * (v - 1)) Ljoint) && smallComp (2 * (v - 1) - 1)))
          (4 * v, 4 * (v - 1) - 1) (v, v - 2))) := rfl
theorem lowOkFast_eq (OQ : List (ℕ × ℕ)) (S Pi L : ℕ) : lowOkFast OQ S Pi L =
    (Nat.ble 8 L &&
      Nat.blt ((2 ^ 256 + 1) * 2188 * S * (mPair L).1 * (L + 1) ^ (OQ.length + ledgerLeftA S))
        (2 * 2 ^ 256 * 2187 * Pi * (mPair L).2 * (L - 1) ^ (OQ.length + ledgerLeftA S))) := by
  unfold lowOkFast; rcases mPair L with ⟨mn, md⟩; rfl
theorem lowOkBoundary_eq (OQ : List (ℕ × ℕ)) (F : List ℕ) (S Pi N PN ng : ℕ) :
    lowOkBoundary OQ F S Pi N PN ng =
    (Nat.ble 8 N &&
      (Nat.blt ((2 ^ 256 + 1) * 2188 * S * (mPair N).1 * (N + 1) ^ (OQ.length + ledgerLeftA S))
          (2 * 2 ^ 256 * 2187 * Pi * (mPair N).2 * (N - 1) ^ (OQ.length + ledgerLeftA S)) ||
        (Nat.beq (ledgerLeftA S) 0 &&
          (lowMod3Loop N PN (sortOQ OQ) ((2 ^ 256 + 1) * 2188 * S * (mPair N).1)
              (2 * 2 ^ 256 * 2187 * Pi * (mPair N).2) ||
            (Nat.ble (2 * ng) N &&
              lowGcd3Loop N PN F (sortOQ OQ) ((2 ^ 256 + 1) * 2188 * S * (mPair N).1)
                (2 * 2 ^ 256 * 2187 * Pi * (mPair N).2)))))) := by
  unfold lowOkBoundary; rcases mPair N with ⟨mn, md⟩; rfl

theorem beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h he; rw [he, Nat.beq_refl] at h; exact absurd h (by simp)
  · intro h
    cases hb : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem ble_false {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  constructor
  · intro h; by_contra hlt; rw [Nat.ble_eq_true_of_le (not_lt.mp hlt)] at h; exact absurd h (by simp)
  · intro h
    cases hb : Nat.ble a b
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) (not_le.mpr h)

theorem blt_false {a b : ℕ} : Nat.blt a b = false ↔ b ≤ a := by
  constructor
  · intro h; by_contra hlt
    have h2 : Nat.blt a b = true := by rw [Nat.blt_eq]; exact not_le.mp hlt
    rw [h2] at h; exact absurd h (by simp)
  · intro h
    cases hb : Nat.blt a b
    · rfl
    · rw [Nat.blt_eq] at hb; exact absurd hb (not_lt.mpr h)

theorem minNat_eq (a b : ℕ) : minNat a b = min a b := by
  unfold minNat
  cases hb : Nat.ble a b
  · rw [cond_false]; have := ble_false.mp hb; omega
  · rw [cond_true]; have := Nat.le_of_ble_eq_true hb; omega

theorem maxNat_eq (a b : ℕ) : maxNat a b = max a b := by
  unfold maxNat
  cases hb : Nat.ble a b
  · rw [cond_false]; have := ble_false.mp hb; omega
  · rw [cond_true]; have := Nat.le_of_ble_eq_true hb; omega

-- Section 3. The setting.

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => !(isClosed c) && X.all (fun x => (x + 1) % c != 0))

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hz : 3 ∉ P
  hbad : ∀ p ∈ P, isBad p = false
  hmust : ∀ y, isMust y = true → y ∈ P
  hmust_kill : ∀ (N Pi : ℕ) (X : List ℕ), Pi = X.prod → (∀ p ∈ P, p < N → p ∈ X) → mustKill N Pi = true → False
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc547 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  led : ¬ 3 ^ 7 ∣ ∏ p ∈ P, (p + 1)
  hm : 256 ≤ m

structure Base (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  xP : ∀ x ∈ X, x ∈ P
  nd : X.Nodup
  hS : S = succProd X
  hPi : Pi = X.prod
  oq : ∀ e ∈ OQ, e.1 ∈ X ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2
  oq_nd : (OQ.map Prod.fst).Nodup
  op : ∀ c ∈ opens X, ∃ e ∈ OQ, e.1 = c
  fX : ∀ x ∈ F, x ∈ X
  pn : ∃ k, PN = 2 ^ k
  pn1 : PN ≤ N
  pn2 : N < 2 * PN
  hfu : 2 * N ≤ 256 ^ fu

structure Inv (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  base : Base P X N PN fu F OQ S Pi
  cl : ∀ p ∈ P, p < N → p ∈ X
  fge : ∀ x ∈ X, N ≤ x → x ∈ F

structure Win (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ)
    (l : List ℕ) : Prop where
  base : Base P X N PN fu F OQ S Pi
  cov : ∀ p ∈ P, p + 1 < 2 * N → p ∈ X ∨ p ∈ l
  xb : ∀ x ∈ X, x ∈ F ∨ x + 1 < 2 * N
  lX : ∀ v ∈ l, v ∈ X → v ∈ F
  lb : ∀ v ∈ l, N ≤ v ∧ v + 1 < 2 * N

-- Section 4. Elementary lemmas.

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by rw [pow_zero] at h; omega
    rw [he, pow_zero, powMod_zero]
  | f + 1, b, 0, _ => by rw [powMod_succ_zero, pow_zero]
  | f + 1, b, e0 + 1, h => by
    have hlt : (e0 + 1) / 256 < 256 ^ f := by rw [pow_succ] at h; omega
    rw [powMod_succ_succ, powMod_eq v f b ((e0 + 1) / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod (e0 + 1) 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem prim105_coprime {p : ℕ} (hp : p.Prime) (h7 : 7 < p) : Nat.gcd p 105 = 1 := by
  have hP : (105 : ℕ) = ([3, 5, 7] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7] : List ℕ), 0 < a ∧ a ≤ 7 := by decide
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hp)).mp hd
  have h1 := Nat.le_of_dvd (hsm a ha).1 hpa
  have h2 := (hsm a ha).2
  omega

theorem prim47_coprime {p : ℕ} (hp : p.Prime) (h47 : 47 < p) : Nat.gcd p P47 = 1 := by
  have hP : P47 = ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ), 0 < a ∧ a ≤ 47 := by decide
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hp)).mp hd
  have h1 := Nat.le_of_dvd (hsm a ha).1 hpa
  have h2 := (hsm a ha).2
  omega

theorem prim97_coprime {p : ℕ} (hp : p.Prime) (h97 : 97 < p) : Nat.gcd p P97 = 1 := by
  have hP : P97 = ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ), 0 < a ∧ a ≤ 97 := by decide
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hp)).mp hd
  have h1 := Nat.le_of_dvd (hsm a ha).1 hpa
  have h2 := (hsm a ha).2
  omega

theorem not_smallComp {p : ℕ} (hp : p.Prime) : smallComp p = false := by
  unfold smallComp
  cases h97 : Nat.blt 97 p
  · rw [cond_false]
    cases h47 : Nat.blt 47 p
    · rw [cond_false]
      cases h7 : Nat.blt 7 p
      · rfl
      · rw [cond_true, prim105_coprime hp (Nat.blt_eq.mp h7)]; rfl
    · rw [cond_true, prim47_coprime hp (Nat.blt_eq.mp h47)]; rfl
  · rw [cond_true, prim97_coprime hp (Nat.blt_eq.mp h97)]; rfl

theorem not_comp {p fu : ℕ} (hp : p.Prime) (hfu : p - 1 < 256 ^ fu) : comp fu p = false := by
  rw [comp_eq, Bool.and_eq_false_iff]
  by_cases h3 : 3 < p
  · right
    have hcop : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    have h1 : 3 ^ (p - 1) % p = 1 := by
      have h2 : 3 ^ (p - 1) % p = 1 % p := h
      rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at h2
      exact h2
    rw [powMod_eq p fu 3 (p - 1) hfu, h1]
    rfl
  · left; rw [blt_false]; omega

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    rw [memB_cons, Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem firstLive_none (fu ng : ℕ) (F : List ℕ) :
    ∀ l : List ℕ, firstLive fu ng F l = none → ∀ v ∈ l, dead fu ng F v = true
  | [], _, v, hv => absurd hv List.not_mem_nil
  | u :: r, h, v, hv => by
    rw [firstLive_cons] at h
    cases hd : dead fu ng F u
    · rw [hd, cond_false] at h; exact absurd h (by simp)
    · rw [hd, cond_true] at h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact firstLive_none fu ng F r h v hv

theorem firstLive_some (fu ng : ℕ) (F : List ℕ) : ∀ (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive fu ng F l = some (y, r) →
    ∃ pre : List ℕ, l = pre ++ y :: r ∧ (∀ v ∈ pre, dead fu ng F v = true) ∧ dead fu ng F y = false
  | [], y, r, h => by
    have h0 : firstLive fu ng F [] = none := rfl
    rw [h0] at h; exact absurd h (by simp)
  | u :: t, y, r, h => by
    rw [firstLive_cons] at h
    cases hd : dead fu ng F u
    · rw [hd, cond_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, fun v hv => absurd hv List.not_mem_nil, hd⟩
    · rw [hd, cond_true] at h
      obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu ng F t y r h
      refine ⟨u :: pre, by rw [hl]; rfl, fun v hv => ?_, hy⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact hpre v hv

theorem mem_keepO (y1 : ℕ) : ∀ (t : List (ℕ × ℕ)) (e : ℕ × ℕ), e ∈ keepO y1 t ↔ e ∈ t ∧ ¬ e.1 ∣ y1
  | [], e => by
    have h0 : keepO y1 [] = [] := rfl
    rw [h0]; simp
  | a :: t, e => by
    rw [keepO_cons]
    cases hd : Nat.beq (y1 % a.1) 0
    · have hna : ¬ a.1 ∣ y1 := fun hdv => beq_false_iff.mp hd (Nat.mod_eq_zero_of_dvd hdv)
      rw [cond_false, List.mem_cons, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, hna⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩
    · have ha : a.1 ∣ y1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hd)
      rw [cond_true, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd ha h2
        · exact ⟨h, h2⟩

theorem nodup_keepO (y1 : ℕ) : ∀ {t : List (ℕ × ℕ)},
    (t.map Prod.fst).Nodup → ((keepO y1 t).map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [keepO_cons]
    cases Nat.beq (y1 % a.1) 0
    · rw [cond_false, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => h.1 ?_, nodup_keepO y1 h.2⟩
      obtain ⟨e, he, hea⟩ := List.mem_map.mp hm
      exact List.mem_map.mpr ⟨e, ((mem_keepO y1 t e).mp he).1, hea⟩
    · rw [cond_true]; exact nodup_keepO y1 h.2

theorem mem_insOQ (e : ℕ × ℕ) : ∀ (t : List (ℕ × ℕ)) (x : ℕ × ℕ), x ∈ insOQ e t ↔ x = e ∨ x ∈ t
  | [], x => by simp [insOQ_nil]
  | a :: t, x => by
    rw [insOQ_cons]
    cases Nat.blt e.1 a.1
    · rw [cond_false, List.mem_cons, List.mem_cons, mem_insOQ e t x]; tauto
    · rw [cond_true, List.mem_cons, List.mem_cons]

theorem pairwise_insOQ {e : ℕ × ℕ} : ∀ {t : List (ℕ × ℕ)},
    t.Pairwise (fun a b => a.1 < b.1) → (∀ a ∈ t, e.1 ≠ a.1) →
    (insOQ e t).Pairwise (fun a b => a.1 < b.1)
  | [], _, _ => List.pairwise_singleton _ _
  | a :: t, h, hne => by
    rw [List.pairwise_cons] at h
    rw [insOQ_cons]
    cases hb : Nat.blt e.1 a.1
    · have hle : a.1 ≤ e.1 := blt_false.mp hb
      have hlt : a.1 < e.1 := lt_of_le_of_ne hle (Ne.symm (hne a List.mem_cons_self))
      rw [cond_false, List.pairwise_cons]
      refine ⟨fun b hb' => ?_, pairwise_insOQ h.2 (fun b hb' => hne b (List.mem_cons_of_mem _ hb'))⟩
      rcases (mem_insOQ e t b).mp hb' with rfl | hb'
      · exact hlt
      · exact h.1 b hb'
    · have hlt : e.1 < a.1 := Nat.blt_eq.mp hb
      rw [cond_true, List.pairwise_cons]
      refine ⟨fun b hb' => ?_, List.pairwise_cons.mpr h⟩
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact hlt
      · exact lt_trans hlt (h.1 b hb')

theorem mem_sortOQ : ∀ (t : List (ℕ × ℕ)) (x : ℕ × ℕ), x ∈ sortOQ t ↔ x ∈ t
  | [], x => by simp [sortOQ_nil]
  | a :: t, x => by rw [sortOQ_cons, mem_insOQ, mem_sortOQ t x, List.mem_cons]

theorem pairwise_sortOQ : ∀ (t : List (ℕ × ℕ)),
    (t.map Prod.fst).Nodup → (sortOQ t).Pairwise (fun a b => a.1 < b.1)
  | [], _ => List.Pairwise.nil
  | a :: t, h => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [sortOQ_cons]
    refine pairwise_insOQ (pairwise_sortOQ t h.2) fun b hb heq => ?_
    exact h.1 (List.mem_map.mpr ⟨b, (mem_sortOQ t b).mp hb, heq.symm⟩)

theorem mem_keepR (y D S2 : ℕ) : ∀ (t : List ℕ) (v : ℕ), v ∈ keepR y D S2 t ↔
    v ∈ t ∧ v ≠ y ∧ Nat.gcd (v + 1) D = 1 ∧ ¬ 3 ^ 7 ∣ (v + 1) * S2
  | [], v => by
    have h0 : keepR y D S2 [] = [] := rfl
    rw [h0]; simp
  | a :: t, v => by
    rw [keepR_cons]
    cases hd : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 && !(Nat.beq ((a + 1) * S2 % 3 ^ 7) 0)))
    · have hna : ¬ (a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 7 ∣ (a + 1) * S2) := by
        rintro ⟨h1, h2, h3⟩
        have hb : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 &&
            !(Nat.beq ((a + 1) * S2 % 3 ^ 7) 0))) = true := by
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff]
          exact ⟨h1, by rw [h2]; rfl, fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)⟩
        rw [hb] at hd; exact absurd hd (by simp)
      rw [cond_false, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff] at hd
      have ha : a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 7 ∣ (a + 1) * S2 :=
        ⟨hd.1, Nat.eq_of_beq_eq_true hd.2.1, fun h0 => hd.2.2 (Nat.mod_eq_zero_of_dvd h0)⟩
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem mem_keepGe (N : ℕ) : ∀ (t : List ℕ) (x : ℕ), x ∈ keepGe N t ↔ x ∈ t ∧ N ≤ x
  | [], x => by
    have h0 : keepGe N [] = [] := rfl
    rw [h0]; simp
  | a :: t, x => by
    rw [keepGe_cons]
    cases hd : Nat.ble N a
    · have hna : ¬ N ≤ a := not_le.mpr (ble_false.mp hd)
      rw [cond_false, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · have ha : N ≤ a := Nat.le_of_ble_eq_true hd
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem eqL_eq : ∀ (s t : List ℕ), eqL s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by have h0 : eqL [] (b :: t) = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | a :: s, [], h => by have h0 : eqL (a :: s) [] = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | a :: s, b :: t, h => by
    have h0 : eqL (a :: s) (b :: t) = (Nat.beq a b && eqL s t) := rfl
    rw [h0, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_eq s t h.2]

theorem eqP_eq : ∀ (s t : List (ℕ × ℕ)), eqP s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by have h0 : eqP [] (b :: t) = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | a :: s, [], h => by have h0 : eqP (a :: s) [] = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | (a1, a2) :: s, (b1, b2) :: t, h => by
    have h0 : eqP ((a1, a2) :: s) ((b1, b2) :: t) = (Nat.beq a1 b1 && (Nat.beq a2 b2 && eqP s t)) := rfl
    rw [h0, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, eqP_eq s t h.2.2]

theorem isHole_mem : ∀ (hs : List Hole) (Pi N S PN fu : ℕ) (F : List ℕ)
    (OQ : List (ℕ × ℕ)), isHole hs Pi N S PN fu F OQ = true → (Pi, N, S, PN, fu, F, OQ) ∈ hs
  | [], Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole [] Pi N S PN fu F OQ = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | (a1, a2, a3, a4, a5, a6, a7) :: t, Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole ((a1, a2, a3, a4, a5, a6, a7) :: t) Pi N S PN fu F OQ =
        ((Nat.beq a1 Pi && (Nat.beq a2 N && (Nat.beq a3 S && (Nat.beq a4 PN && (Nat.beq a5 fu &&
          (eqL a6 F && eqP a7 OQ)))))) || isHole t Pi N S PN fu F OQ) := rfl
    rw [h0, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
        Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5, eqL_eq _ _ h6, eqP_eq _ _ h7]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (isHole_mem t _ _ _ _ _ _ _ h)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]; exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢; exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 547 := by
  unfold isClosed; exact beq_false_iff

theorem mem_opens_iff {X : List ℕ} {c : ℕ} :
    c ∈ opens X ↔ c ∈ X ∧ isClosed c = false ∧ ∀ x ∈ X, ¬ c ∣ x + 1 := by
  unfold opens
  rw [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx hd => ?_⟩
    have h4 := h3 x hx; rw [bne_iff_ne] at h4
    exact h4 (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx => ?_⟩
    rw [bne_iff_ne]; exact fun h0 => h3 x hx (Nat.dvd_of_mod_eq_zero h0)

theorem succProd_cons (y : ℕ) (X : List ℕ) : succProd (y :: X) = (y + 1) * succProd X := by
  unfold succProd; rw [List.map_cons, List.prod_cons]

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 7 ∣ 3 ^ a * s) :
    3 ^ 7 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

theorem ledgerGo_spec (S : ℕ) : ∀ (k r c : ℕ), ¬ 3 ^ 7 ∣ 3 ^ c * S → c ≤ r + k → c ≤ ledgerGo S k r
  | 0, r, c, _, hc => by have h0 : ledgerGo S 0 r = r := rfl; rw [h0]; omega
  | k + 1, r, c, h, hc => by
    rw [ledgerGo_succ]
    cases hb : Nat.beq (3 ^ (r + 1) * S % 3 ^ 7) 0
    · rw [cond_false]; exact ledgerGo_spec S k (r + 1) c h (by omega)
    · rw [cond_true]; by_contra hlt
      exact h (pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)))

theorem ledger_spec {S c : ℕ} (h : ¬ 3 ^ 7 ∣ 3 ^ c * S) : c ≤ ledgerLeftA S := by
  refine ledgerGo_spec S 6 0 c h ?_
  by_contra hlt
  exact h (Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) S)

-- Section 5. Candidates.

theorem pow_unique {N w a i : ℕ} (h1 : N < 2 ^ a * w) (h2 : 2 ^ a * w ≤ 2 * N)
    (h3 : N < 2 ^ i * w) (h4 : 2 ^ i * w < 2 * N) : 2 ^ a * w = 2 ^ i * w := by
  rcases Nat.lt_trichotomy a i with h | h | h
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (a + 1) * w = 2 * (2 ^ a * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5; omega
  · rw [h]
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (i + 1) * w = 2 * (2 ^ i * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5; omega

theorem stepP_inv {N c pc w pw k : ℕ} (hpw : ∃ a, pw = 2 ^ a) (h1 : N < pw * w) (h2 : pw * w ≤ 2 * N)
    (hk : pc = 2 ^ k) (hk1 : pc ≤ c) (hk2 : c < 2 * pc) (hcw : c * w ≤ N) :
    (∃ a', stepP N (c * w) pc pw = 2 ^ a') ∧ N < stepP N (c * w) pc pw * (c * w) ∧
      stepP N (c * w) pc pw * (c * w) ≤ 2 * N := by
  obtain ⟨a, rfl⟩ := hpw; subst hk
  have hka : k < a := by
    by_contra hge
    have h3 : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    have h4 : 2 ^ a * w ≤ c * w := Nat.mul_le_mul_right w (h3.trans hk1)
    omega
  obtain ⟨b, rfl⟩ : ∃ b, a = k + (b + 1) := ⟨a - k - 1, by omega⟩
  have hdiv : 2 ^ (k + (b + 1)) / 2 ^ k = 2 ^ (b + 1) := by
    rw [pow_add]; exact Nat.mul_div_cancel_left _ (by positivity)
  have hlow : 2 ^ (k + (b + 1)) * w ≤ 2 ^ (b + 1) * (c * w) := by
    have e : 2 ^ (k + (b + 1)) * w = 2 ^ (b + 1) * (2 ^ k * w) := by rw [pow_add]; ring
    rw [e]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w hk1)
  rw [stepP_eq, hdiv]
  cases hg : Nat.ble (2 ^ (b + 1) * (c * w)) (2 * N)
  · have hgt : 2 * N < 2 ^ (b + 1) * (c * w) := ble_false.mp hg
    have hhalf : 2 ^ (b + 1) / 2 = 2 ^ b := by rw [pow_succ]; exact Nat.mul_div_cancel _ (by norm_num)
    rw [cond_false, hhalf]
    refine ⟨⟨b, rfl⟩, ?_, ?_⟩
    · have e : 2 ^ (b + 1) * (c * w) = 2 * (2 ^ b * (c * w)) := by rw [pow_succ]; ring
      rw [e] at hgt; omega
    · have h5 : 2 ^ b * (c * w) ≤ 2 ^ b * (2 * 2 ^ k * w) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w (Nat.le_of_lt hk2))
      have e : 2 ^ b * (2 * 2 ^ k * w) = 2 ^ (k + (b + 1)) * w := by rw [pow_add, pow_succ]; ring
      rw [e] at h5; exact h5.trans h2
  · rw [cond_true]
    exact ⟨⟨b + 1, rfl⟩, lt_of_lt_of_le h1 hlow, Nat.le_of_ble_eq_true hg⟩

theorem acc_sub_genLeaf (N : ℕ) (acc : List ℕ) (v : ℕ) : ∀ m : ℕ, v ∈ acc → v ∈ genLeaf N acc m
  | 0, h => h
  | y + 1, h => by
    rw [genLeaf_succ]
    cases (Nat.blt N (y + 1) && Nat.blt (y + 1) (2 * N))
    · rw [cond_false]; exact h
    · rw [cond_true]
      cases smallComp y
      · rw [cond_false]; exact List.mem_cons_of_mem _ h
      · rw [cond_true]; exact h

theorem genLeaf_bounds (N : ℕ) (acc : List ℕ) (v : ℕ) : ∀ m : ℕ,
    v ∈ genLeaf N acc m → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | 0, h => Or.inl h
  | y + 1, h => by
    rw [genLeaf_succ] at h
    cases hb : (Nat.blt N (y + 1) && Nat.blt (y + 1) (2 * N))
    · rw [hb, cond_false] at h; exact Or.inl h
    · rw [hb, cond_true] at h
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hb
      cases hs : smallComp y
      · rw [hs, cond_false] at h
        rcases List.mem_cons.mp h with rfl | h
        · right; omega
        · exact Or.inl h
      · rw [hs, cond_true] at h; exact Or.inl h

theorem acc_sub_gen (N : ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ gen N t w pw acc
  | [], w, pw, acc, v, h => by rw [gen_nil]; exact acc_sub_genLeaf N acc v (pw * w) h
  | e :: t, w, pw, acc, v, h => by
    rw [gen_cons]
    cases Nat.ble (e.1 * w) N
    · rw [cond_false]; exact acc_sub_gen N t w pw acc v h
    · rw [cond_true]; exact acc_sub_gen N t _ _ _ v (acc_sub_gen N t w pw acc v h)

theorem gen_bounds (N : ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ gen N t w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | [], w, pw, acc, v, h => by rw [gen_nil] at h; exact genLeaf_bounds N acc v (pw * w) h
  | e :: t, w, pw, acc, v, h => by
    rw [gen_cons] at h
    cases hb : Nat.ble (e.1 * w) N
    · rw [hb, cond_false] at h; exact gen_bounds N t w pw acc v h
    · rw [hb, cond_true] at h
      rcases gen_bounds N t _ _ _ v h with h | h
      · exact gen_bounds N t w pw acc v h
      · exact Or.inr h

theorem mem_gen (N : ℕ) : ∀ (t : List (ℕ × ℕ)),
    (∀ e ∈ t, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) →
    ∀ (w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ d : ℕ, d ∣ (t.map Prod.fst).prod → d * w ≤ N →
    ∀ (T i : ℕ), T = 2 ^ i * (d * w) → N < T → T < 2 * N → (T - 1).Prime → T - 1 ∈ gen N t w pw acc
  | [], _, w, pw, acc, ⟨a, ha⟩, h1, h2, d, hd, _, T, i, hT, hNT, hT2, hTp => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd; subst hd; rw [one_mul] at hT
    have hEq : pw * w = T := by
      rw [ha, hT]; rw [ha] at h1 h2; rw [hT] at hNT hT2; exact pow_unique h1 h2 hNT hT2
    obtain ⟨y, rfl⟩ : ∃ y, T = y + 1 := ⟨T - 1, by omega⟩
    have hg : (Nat.blt N (y + 1) && Nat.blt (y + 1) (2 * N)) = true := by
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]; exact ⟨hNT, hT2⟩
    rw [Nat.add_sub_cancel] at hTp ⊢
    rw [gen_nil, hEq, genLeaf_succ, hg, cond_true, not_smallComp hTp, cond_false]
    exact List.mem_cons_self
  | e :: t, hl, w, pw, acc, hpw, h1, h2, d, hd, hle, T, i, hT, hNT, hT2, hTp => by
    have he := hl e List.mem_cons_self
    have ht : ∀ x ∈ t, x.1.Prime ∧ ∃ k, x.2 = 2 ^ k ∧ x.2 ≤ x.1 ∧ x.1 < 2 * x.2 :=
      fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.prod_cons] at hd; rw [gen_cons]
    by_cases hcd : e.1 ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd' : d' ∣ (t.map Prod.fst).prod := Nat.dvd_of_mul_dvd_mul_left he.1.pos hd
      have hd'0 : 0 < d' := by
        rcases Nat.eq_zero_or_pos d' with h0 | h0
        · rw [h0, mul_zero, zero_mul, mul_zero] at hT; omega
        · exact h0
      have hcw : e.1 * w ≤ N := (Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right e.1 hd'0)).trans hle
      have hg : Nat.ble (e.1 * w) N = true := Nat.ble_eq_true_of_le hcw
      obtain ⟨k, hk, hk1, hk2⟩ := he.2
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv hpw h1 h2 hk hk1 hk2 hcw
      rw [hg, cond_true]
      refine mem_gen N t ht (e.1 * w) (stepP N (e.1 * w) e.2 pw) _ hpw' h1' h2' d' hd' ?_ T i ?_ hNT hT2 hTp
      · have e2 : d' * (e.1 * w) = e.1 * d' * w := by ring
        rw [e2]; exact hle
      · rw [hT]; ring
    · have hcop : Nat.Coprime d e.1 := ((Nat.Prime.coprime_iff_not_dvd he.1).mpr hcd).symm
      rw [mul_comm] at hd
      have hd' : d ∣ (t.map Prod.fst).prod := Nat.Coprime.dvd_of_dvd_mul_right hcop hd
      have ih := mem_gen N t ht w pw acc hpw h1 h2 d hd' hle T i hT hNT hT2 hTp
      cases hg : Nat.ble (e.1 * w) N
      · rw [cond_false]; exact ih
      · rw [cond_true]; exact acc_sub_gen N t _ _ _ _ ih

theorem acc_sub_genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ genZ N OQ S k w pw acc
  | 0, _, _, _, _, h => h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ]
    cases (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0))
    · rw [cond_false]; exact h
    · rw [cond_true]; exact acc_sub_genZ N OQ S k _ _ _ v (acc_sub_gen N OQ w pw acc v h)

theorem genZ_bounds (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ genZ N OQ S k w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | 0, _, _, _, _, h => Or.inl h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ] at h
    cases hb : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0))
    · rw [hb, cond_false] at h; exact Or.inl h
    · rw [hb, cond_true] at h
      rcases genZ_bounds N OQ S k _ _ _ v h with h | h
      · exact gen_bounds N OQ w pw acc v h
      · exact Or.inr h

theorem mem_genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ)
    (hOQ : ∀ e ∈ OQ, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) :
    ∀ (k w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ (j d : ℕ), j < k → d ∣ (OQ.map Prod.fst).prod → 3 ^ j * w * d ≤ N →
    ¬ 3 ^ 7 ∣ 3 ^ j * w * S →
    ∀ (T i : ℕ), T = 2 ^ i * (3 ^ j * w * d) → N < T → T < 2 * N → (T - 1).Prime →
      T - 1 ∈ genZ N OQ S k w pw acc
  | 0, _, _, _, _, _, _, _, _, hj, _, _, _, _, _, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, w, pw, acc, hpw, h1, h2, j, d, hj, hd, hle, hled, T, i, hT, hNT, hT2, hTp => by
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0, mul_zero, mul_zero] at hT; omega
      · exact h0
    have hw0 : 0 < w := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · rw [h0, mul_zero, zero_mul, mul_zero] at hT; omega
      · exact h0
    have hzj : 0 < 3 ^ j := by positivity
    have hwN : w ≤ N := by
      have h3 : w ≤ 3 ^ j * w := Nat.le_mul_of_pos_left w hzj
      exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
    have hguard : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0)) = true := by
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff]
      refine ⟨Nat.ble_eq_true_of_le hwN, fun h0 => hled ?_⟩
      have e : 3 ^ j * w * S = 3 ^ j * (w * S) := by ring
      rw [e]; exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h0) _
    rw [genZ_succ, hguard, cond_true]
    rcases j with _ | j
    · apply acc_sub_genZ
      rw [pow_zero, one_mul] at hT hle
      refine mem_gen N OQ hOQ w pw acc hpw h1 h2 d hd ?_ T i ?_ hNT hT2 hTp
      · rw [mul_comm]; exact hle
      · rw [hT, mul_comm d w]
    · have hZw : 3 * w ≤ N := by
        have h3 : 3 * w ≤ 3 ^ (j + 1) * w :=
          Nat.mul_le_mul_right w (Nat.le_self_pow (by omega) 3)
        exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv (c := 3) (pc := 2) (k := 1) hpw h1 h2 (by norm_num)
        (by norm_num) (by norm_num) hZw
      have e : 3 ^ j * (3 * w) = 3 ^ (j + 1) * w := by rw [pow_succ]; ring
      refine mem_genZ N OQ S hOQ k (3 * w) (stepP N (3 * w) 2 pw) _ hpw' h1' h2' j d (by omega) hd ?_ ?_
        T i ?_ hNT hT2 hTp
      · rw [e]; exact hle
      · rw [e]; exact hled
      · rw [e]; exact hT

theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ genZ N OQ S 7 1 (2 * PN) [] := by
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hp2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hiu; omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun e => C.hc547 p hp (e ▸ hcp)), fun x hx hcx => ?_⟩
    exact hpX ((C.s3 c hc hc2 hcz p hp x (b.xP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (OQ.map Prod.fst).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => by
      obtain ⟨e, he, hec⟩ := b.op c (hopen c hc hcd)
      exact hec ▸ List.dvd_prod (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 7 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 7 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hpw : p + 1 = 2 ^ i * (3 ^ j * 1 * d) := by rw [hiu, hjd]; ring
  have hwN : 3 ^ j * 1 * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * 1 * d) ≤ 2 ^ i * (3 ^ j * 1 * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hled : ¬ 3 ^ 7 ∣ 3 ^ j * 1 * S := fun h2 => by
    rw [mul_one, b.hS] at h2
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd b.xP b.nd (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  obtain ⟨kp, hkp⟩ := b.pn
  have hmem := mem_genZ N OQ S
    (fun e he => ⟨(C.hP _ (b.xP _ (b.oq e he).1)).1, (b.oq e he).2⟩) 7 1 (2 * PN) []
    ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩ (by have := b.pn2; omega) (by have := b.pn1; omega)
    j d hjL hdD hwN hled (p + 1) i hpw (by omega) hpN' (by simpa using hpp)
  rwa [Nat.add_sub_cancel] at hmem

theorem live_of_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N fu ng : ℕ} {F : List ℕ}
    (hfu : 2 * N ≤ 256 ^ fu) (hng : ∀ q ∈ P, q ∉ X → ng ≤ q) (hfX : ∀ x ∈ F, x ∈ X)
    {p : ℕ} (hp : p ∈ P) (hpb : p + 1 < 2 * N) (hd : dead fu ng F p = true) : p ∈ X := by
  rw [dead_eq, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hd
  rcases hd with hlt | hd | hd | hd
  · by_contra hpX
    have := hng p hp hpX
    rw [Nat.blt_eq] at hlt; omega
  · rw [not_comp (C.hP p hp).1 (by omega)] at hd; exact absurd hd (by simp)
  · rw [C.hbad p hp] at hd; exact absurd hd (by simp)
  · exact hfX p ((memB_iff p F).mp hd)

-- Section 6. Upper bound, gap teleportation, and Mersenne tail.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hchk : upOkA Pi S = true) : False := by
  have hXP := b.xP; have hXn := b.nd
  rw [upOkA_eq, b.hS, b.hPi, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1; rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (4374 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem ngap_bounds (Pi S : ℕ) : 1 ≤ ngap Pi S ∧ ngap Pi S ≤ NGAP_CAP := by
  rw [ngap_eq, minNat_eq]
  exact ⟨le_min (Nat.succ_pos _) (by decide), min_le_right _ _⟩

theorem ngap_le {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hup : upOkA Pi S = false)
    {q : ℕ} (hqP : q ∈ P) (hqX : q ∉ X) : ngap Pi S ≤ q := by
  have hlt : 2188 * S < 4374 * Pi := by
    rw [upOkA_eq] at hup; exact ble_false.mp hup
  have hF : X.toFinset ⊆ P := fun x hx => b.xP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq b.nd, ← b.hS] at h1
  rw [prod_eq b.nd, ← b.hPi] at h2
  have hqS : q ∈ P \ X.toFinset := Finset.mem_sdiff.mpr ⟨hqP, fun h => hqX (List.mem_toFinset.mp h)⟩
  have hrest_le : ∏ p ∈ (P \ X.toFinset).erase q, p ≤ ∏ p ∈ (P \ X.toFinset).erase q, (p + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hq_ineq : (∏ p ∈ P \ X.toFinset, p) * (q + 1) ≤ q * ∏ p ∈ P \ X.toFinset, (p + 1) := by
    rw [← Finset.mul_prod_erase _ _ hqS, ← Finset.mul_prod_erase _ _ hqS]
    calc q * (∏ p ∈ (P \ X.toFinset).erase q, p) * (q + 1)
        = q * (q + 1) * (∏ p ∈ (P \ X.toFinset).erase q, p) := by ring
      _ ≤ q * (q + 1) * (∏ p ∈ (P \ X.toFinset).erase q, (p + 1)) :=
          Nat.mul_le_mul_left _ hrest_le
      _ = q * ((q + 1) * ∏ p ∈ (P \ X.toFinset).erase q, (p + 1)) := by ring
  have hSpos : 0 < S := by
    rw [b.hS]; unfold succProd
    exact List.prod_pos (fun a ha => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; exact Nat.succ_pos x)
  have hE := C.E
  rw [← h1, ← h2] at hE
  have hgt : 2 ^ m * (2188 * S * ∏ p ∈ P \ X.toFinset, (p + 1)) <
      2 ^ m * (4374 * Pi * ∏ p ∈ P \ X.toFinset, p) := by
    have h1' : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * Pi) =
        2 ^ m * (4374 * Pi * ∏ p ∈ P \ X.toFinset, p) := by rw [pow_succ]; ring
    have h2' : (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * S) =
        2 ^ m * (2188 * S * ∏ p ∈ P \ X.toFinset, (p + 1)) +
          2188 * S * ∏ p ∈ P \ X.toFinset, (p + 1) := by ring
    have hpos2 : 0 < 2188 * S * ∏ p ∈ P \ X.toFinset, (p + 1) :=
      Nat.mul_pos (Nat.mul_pos (by norm_num) hSpos) (Finset.prod_pos fun p _ => Nat.succ_pos p)
    rw [h1', h2'] at hE; omega
  have hgt2 : 2188 * S * ∏ p ∈ P \ X.toFinset, (p + 1) < 4374 * Pi * ∏ p ∈ P \ X.toFinset, p :=
    Nat.lt_of_mul_lt_mul_left hgt
  have hqpos : 0 < q := (C.hP q hqP).1.pos
  have hmul : 2188 * S * (q + 1) * ∏ p ∈ P \ X.toFinset, p <
      4374 * Pi * q * ∏ p ∈ P \ X.toFinset, p :=
    calc 2188 * S * (q + 1) * ∏ p ∈ P \ X.toFinset, p
        = 2188 * S * ((∏ p ∈ P \ X.toFinset, p) * (q + 1)) := by ring
      _ ≤ 2188 * S * (q * ∏ p ∈ P \ X.toFinset, (p + 1)) := Nat.mul_le_mul_left _ hq_ineq
      _ = q * (2188 * S * ∏ p ∈ P \ X.toFinset, (p + 1)) := by ring
      _ < q * (4374 * Pi * ∏ p ∈ P \ X.toFinset, p) := Nat.mul_lt_mul_of_pos_left hgt2 hqpos
      _ = 4374 * Pi * q * ∏ p ∈ P \ X.toFinset, p := by ring
  have hq_strict : 2188 * S * (q + 1) < 4374 * Pi * q :=
    Nat.lt_of_mul_lt_mul_right hmul
  have hdiv_lt : 2188 * S / (4374 * Pi - 2188 * S) < q := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 4374 * Pi - 2188 * S)]
    have hsub : q * (4374 * Pi - 2188 * S) + q * (2188 * S) = q * (4374 * Pi) := by
      rw [Nat.mul_sub_left_distrib, Nat.sub_add_cancel (Nat.mul_le_mul_left q (by omega))]
    linarith
  rw [ngap_eq, minNat_eq]
  exact (min_le_left _ _).trans (by omega)

theorem pow2Go_step {n p k e : ℕ} (hp : p = 2 ^ k) (h1 : p ≤ n) (h2 : n < 2 ^ (2 * e) * p) :
    let p' := cond (Nat.ble (p * 2 ^ e) n) (p * 2 ^ e) p
    (∃ k', p' = 2 ^ k') ∧ p' ≤ n ∧ n < 2 ^ e * p' := by
  dsimp only
  cases hb : Nat.ble (p * 2 ^ e) n
  · rw [cond_false]
    have hgt := ble_false.mp hb
    exact ⟨⟨k, hp⟩, h1, by linarith⟩
  · rw [cond_true]
    have hle := Nat.le_of_ble_eq_true hb
    refine ⟨⟨k + e, by rw [hp, pow_add]⟩, hle, ?_⟩
    have e2 : 2 ^ e * (p * 2 ^ e) = 2 ^ (2 * e) * p := by
      rw [show 2 * e = e + e by omega, pow_add]; ring
    rw [e2]; exact h2

theorem pow2Of_spec {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < 2 ^ 128) :
    (∃ k, pow2Of n = 2 ^ k) ∧ pow2Of n ≤ n ∧ n < 2 * pow2Of n := by
  have step : ∀ (e : ℕ) (rest : List ℕ) (p : ℕ),
      (∃ k, p = 2 ^ k) → p ≤ n → n < 2 ^ (2 * e) * p →
      (∀ p', (∃ k', p' = 2 ^ k') → p' ≤ n → n < 2 ^ e * p' →
        (∃ k, pow2Go n rest p' = 2 ^ k) ∧ pow2Go n rest p' ≤ n ∧ n < 2 * pow2Go n rest p') →
      (∃ k, pow2Go n (2 ^ e :: rest) p = 2 ^ k) ∧ pow2Go n (2 ^ e :: rest) p ≤ n ∧
        n < 2 * pow2Go n (2 ^ e :: rest) p := by
    intro e rest p ⟨k, hk⟩ h1 h2 hnext
    have h0 : pow2Go n (2 ^ e :: rest) p =
        cond (Nat.ble (p * 2 ^ e) n) (pow2Go n rest (p * 2 ^ e)) (pow2Go n rest p) := rfl
    rw [h0]
    have hs := pow2Go_step hk h1 h2
    cases hb : Nat.ble (p * 2 ^ e) n
    · rw [hb, cond_false] at hs; rw [cond_false]; exact hnext p hs.1 hs.2.1 hs.2.2
    · rw [hb, cond_true] at hs; rw [cond_true]; exact hnext (p * 2 ^ e) hs.1 hs.2.1 hs.2.2
  have hbase : ∀ p', (∃ k', p' = 2 ^ k') → p' ≤ n → n < 2 ^ 1 * p' →
      (∃ k, pow2Go n [] p' = 2 ^ k) ∧ pow2Go n [] p' ≤ n ∧ n < 2 * pow2Go n [] p' := by
    intro p' h1 h2 h3; simpa [pow2Go] using ⟨h1, h2, h3⟩
  unfold pow2Of
  have e64 : (18446744073709551616 : ℕ) = 2 ^ 64 := by norm_num
  have e32 : (4294967296 : ℕ) = 2 ^ 32 := by norm_num
  have e16 : (65536 : ℕ) = 2 ^ 16 := by norm_num
  have e8 : (256 : ℕ) = 2 ^ 8 := by norm_num
  have e4 : (16 : ℕ) = 2 ^ 4 := by norm_num
  have e2 : (4 : ℕ) = 2 ^ 2 := by norm_num
  have e1 : (2 : ℕ) = 2 ^ 1 := by norm_num
  rw [e64, e32, e16, e8, e4, e2, e1]
  exact step 64 _ 1 ⟨0, rfl⟩ hn1 (by simpa using hn2) fun _ h1 h2 h3 =>
    step 32 _ _ h1 h2 h3 fun _ h1 h2 h3 =>
      step 16 _ _ h1 h2 h3 fun _ h1 h2 h3 =>
        step 8 _ _ h1 h2 h3 fun _ h1 h2 h3 =>
          step 4 _ _ h1 h2 h3 fun _ h1 h2 h3 =>
            step 2 _ _ h1 h2 h3 fun _ h1 h2 h3 =>
              step 1 _ _ h1 h2 h3 hbase

theorem fuGo_spec (n : ℕ) : ∀ (k fu : ℕ), 2 * n ≤ 256 ^ (fu + k) → 2 * n ≤ 256 ^ fuGo n k fu (256 ^ fu)
  | 0, fu, h => by simpa [fuGo] using h
  | k + 1, fu, h => by
    have h0 : fuGo n (k + 1) fu (256 ^ fu) =
        cond (Nat.ble (2 * n) (256 ^ fu)) fu (fuGo n k (fu + 1) (256 * 256 ^ fu)) := rfl
    rw [h0]
    cases hb : Nat.ble (2 * n) (256 ^ fu)
    · rw [cond_false, show 256 * 256 ^ fu = 256 ^ (fu + 1) by rw [pow_succ]; ring]
      exact fuGo_spec n k (fu + 1) (by rw [show fu + 1 + k = fu + (k + 1) by omega]; exact h)
    · rw [cond_true]; exact Nat.le_of_ble_eq_true hb

theorem fuOf_spec {n : ℕ} (hn : n ≤ NGAP_CAP) : 2 * n ≤ 256 ^ fuOf n := by
  unfold fuOf
  have h : 2 * n ≤ 256 ^ (1 + 16) := by unfold NGAP_CAP at hn; omega
  simpa using fuGo_spec n 16 1 h

-- Mersenne prime tail bound up to 2^89 - 1.

theorem mersenne_dvd {a : ℕ} (ha : 1 ≤ a) : ∀ b : ℕ, 2 ^ a - 1 ∣ 2 ^ (a * b) - 1
  | 0 => by simp
  | b + 1 => by
    have ih := mersenne_dvd ha b
    have h1 : 1 ≤ 2 ^ (a * b) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
    have h12 : 1 ≤ 2 ^ a * 2 ^ (a * b) := Nat.mul_pos h2 h1
    have hsplit : 2 ^ (a * (b + 1)) - 1 = 2 ^ a * (2 ^ (a * b) - 1) + (2 ^ a - 1) := by
      have e : 2 ^ (a * (b + 1)) = 2 ^ a * 2 ^ (a * b) := by rw [mul_add, mul_one, pow_add, mul_comm]
      rw [e]; zify [h1, h2, h12]; ring
    rw [hsplit]
    exact Nat.dvd_add (ih.mul_left _) (dvd_refl _)

theorem mersenne_exp_prime {k : ℕ} (hp : (2 ^ k - 1).Prime) : k.Prime := by
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl <;> exact absurd hp (by decide)
  by_contra hnp
  set a := k.minFac
  have ha_prime : a.Prime := Nat.minFac_prime (by omega)
  have ha2 : 2 ≤ a := ha_prime.two_le
  have ha_dvd : a ∣ k := Nat.minFac_dvd k
  have ha_lt : a < k := lt_of_le_of_ne (Nat.le_of_dvd (by omega) ha_dvd) fun he =>
    hnp (he ▸ ha_prime)
  obtain ⟨b, hb⟩ := ha_dvd
  have hdvd : 2 ^ a - 1 ∣ 2 ^ k - 1 := hb ▸ mersenne_dvd (by omega) b
  have hd1 : 1 < 2 ^ a - 1 := by
    have : 4 ≤ 2 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha2)
    omega
  have hdlt : 2 ^ a - 1 < 2 ^ k - 1 := by
    have : 2 ^ a < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) ha_lt
    have : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
    omega
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h2 <;> omega

theorem not_prime_of_dvd {n d : ℕ} (hd1 : 1 < d) (hdn : d < n) (hdvd : d ∣ n) : ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

theorem mersenne_lt_89 {k : ℕ} (hp : (2 ^ k - 1).Prime) (hk3 : 3 < k) (hk89 : k < 89) :
    k ∈ ({5, 7, 13, 17, 19, 31, 61} : Finset ℕ) := by
  have hkp := mersenne_exp_prime hp
  interval_cases k
  all_goals first
    | decide
    | exact absurd hkp (by decide)
    | exact absurd hp (not_prime_of_dvd (d := 23) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 47) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 233) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 223) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 13367) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 431) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 2351) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 6361) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 179951) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 193707721) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 228479) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 439) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 2687) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 167) (by decide) (by decide) (by decide))

def MSET : Finset ℕ := {31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951}

theorem one_le_prod_rat {s : Finset ℕ} {f : ℕ → ℚ} (h1 : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs1 := ih fun x hx => h1 x (Finset.mem_insert_of_mem hx)
    nlinarith

theorem prod_le_of_subset_one_le {s t : Finset ℕ} {f : ℕ → ℚ} (hst : s ⊆ t)
    (h1 : ∀ x ∈ t, 1 ≤ f x) : ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  have hs0 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => le_trans zero_le_one (h1 x (hst hx))
  have hd1 : 1 ≤ ∏ x ∈ t \ s, f x := one_le_prod_rat fun x hx => h1 x (Finset.mem_sdiff.mp hx).1
  rw [← Finset.prod_sdiff hst]
  calc ∏ x ∈ s, f x = 1 * ∏ x ∈ s, f x := (one_mul _).symm
    _ ≤ (∏ x ∈ t \ s, f x) * ∏ x ∈ s, f x := mul_le_mul_of_nonneg_right hd1 hs0

theorem mPair_bound {N : ℕ} (hN : 8 ≤ N) {C : Finset ℕ} (hCp : ∀ q ∈ C, q.Prime)
    (hCN : ∀ q ∈ C, N ≤ q) (hCpow : ∀ q ∈ C, ∃ k, q + 1 = 2 ^ k) :
    ∏ q ∈ C, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((mPair N).1 : ℚ) / ((mPair N).2 : ℚ) ∧ 0 < (mPair N).2 := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not C (fun q => q < 618970019642690137449562111)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsub : C.filter (fun q => q < 618970019642690137449562111) ⊆ MSET.filter (fun p => N ≤ p) := by
    intro q hq
    obtain ⟨hqC, hq89⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, hk⟩ := hCpow q hqC
    have hq_eq : q = 2 ^ k - 1 := by omega
    have hqN := hCN q hqC
    have hk3 : 3 < k := by
      by_contra hle
      have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (show k ≤ 3 by omega)
      omega
    have hk89 : k < 89 := by
      by_contra hge
      have h1 : 2 ^ 89 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (show 89 ≤ k by omega)
      have h2 : (2 ^ 89 : ℕ) = 618970019642690137449562112 := by norm_num
      omega
    have hkm := mersenne_lt_89 (hq_eq ▸ hCp q hqC) hk3 hk89
    refine Finset.mem_filter.mpr ⟨?_, hqN⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hkm
    rcases hkm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hq_eq]; decide)
  have hlo : ∏ q ∈ C.filter (fun q => q < 618970019642690137449562111), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ∏ p ∈ MSET.filter (fun p => N ≤ p), (((p : ℚ) + 1) / ((p : ℚ) - 1)) := by
    refine prod_le_of_subset_one_le hsub fun p hp => ?_
    have hpM := (Finset.mem_filter.mp hp).1
    have hp2 : (2 : ℚ) ≤ p := by
      have : 31 ≤ p := by
        simp only [MSET, Finset.mem_insert, Finset.mem_singleton] at hpM
        rcases hpM with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      exact_mod_cast (by omega : 2 ≤ p)
    rw [le_div_iff₀ (by linarith)]; linarith
  have hhi_bound : ∀ M : ℕ, 4 ≤ M → (∀ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), M ≤ q) →
      ∏ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ((M : ℚ) + 1) / ((M : ℚ) - 3) := by
    intro M hM4 hM
    refine tail_bound _ _ M rfl hM4 hM fun q hq q' hq' hlt => ?_
    obtain ⟨k, hk⟩ := hCpow q (Finset.mem_filter.mp hq).1
    obtain ⟨k', hk'⟩ := hCpow q' (Finset.mem_filter.mp hq').1
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge); omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this; omega
  have hhi0 : 0 ≤ ∏ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_nonneg fun q hq => B_nonneg (hCp q (Finset.mem_filter.mp hq).1).pos
  have hlo0 : 0 ≤ ∏ p ∈ MSET.filter (fun p => N ≤ p), (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
    Finset.prod_nonneg fun p hp => by
      have hpM := (Finset.mem_filter.mp hp).1
      have : 2 ≤ p := by
        simp only [MSET, Finset.mem_insert, Finset.mem_singleton] at hpM
        rcases hpM with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      exact B_nonneg (by omega)
  have hcomb : ∀ M : ℕ, 4 ≤ M → (∀ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), M ≤ q) →
      ∏ q ∈ C, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (∏ p ∈ MSET.filter (fun p => N ≤ p), (((p : ℚ) + 1) / ((p : ℚ) - 1))) * (((M : ℚ) + 1) / ((M : ℚ) - 3)) := by
    intro M hM4 hM
    rw [← hsplit]
    exact mul_le_mul hlo (hhi_bound M hM4 hM) hhi0 hlo0
  have hhi89 : ∀ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), 618970019642690137449562111 ≤ q :=
    fun q hq => not_lt.mp (Finset.mem_filter.mp hq).2
  unfold mPair
  cases h524 : Nat.ble N 524287
  · rw [cond_false]
    have hgt524 := ble_false.mp h524
    cases h61 : Nat.ble N 2305843009213693951
    · rw [cond_false]
      have hgt61 := ble_false.mp h61
      have hfil : MSET.filter (fun p => N ≤ p) = ∅ := by
        ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> omega
      cases h89 : Nat.ble N 618970019642690137449562111
      · rw [cond_false]
        have hgt89 := ble_false.mp h89
        refine ⟨?_, by change 0 < N - 3; omega⟩
        have hc := hcomb N (by omega) (fun q hq => hCN q (Finset.mem_filter.mp hq).1)
        rw [hfil, Finset.prod_empty, one_mul] at hc
        change ∏ q ∈ C, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N + 1 : ℕ) : ℚ) / ((N - 3 : ℕ) : ℚ)
        have e : ((N + 1 : ℕ) : ℚ) / ((N - 3 : ℕ) : ℚ) = ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 3 ≤ N)]; norm_num
        rw [e]; exact hc
      · rw [cond_true]
        refine ⟨?_, by unfold MD7; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil, Finset.prod_empty, one_mul] at hc
        exact hc.trans (by unfold MN7 MD7; norm_num)
    · rw [cond_true]
      have hle61 := Nat.le_of_ble_eq_true h61
      cases h31 : Nat.ble N 2147483647
      · rw [cond_false]
        have hgt31 := ble_false.mp h31
        have hfil : MSET.filter (fun p => N ≤ p) = {2305843009213693951} := by
          ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | rfl | omega
          · rintro rfl; exact ⟨by decide, hle61⟩
        refine ⟨?_, by unfold MD6; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil] at hc
        exact hc.trans (by unfold MN6 MD6; norm_num)
      · rw [cond_true]
        have hle31 := Nat.le_of_ble_eq_true h31
        have hfil : MSET.filter (fun p => N ≤ p) = {2147483647, 2305843009213693951} := by
          ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
          · rintro (rfl | rfl) <;> exact ⟨by decide, by omega⟩
        refine ⟨?_, by unfold MD5; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil] at hc
        exact hc.trans (by unfold MN5 MD5; norm_num)
  · rw [cond_true]
    have hle524 := Nat.le_of_ble_eq_true h524
    cases h127 : Nat.ble N 127
    · rw [cond_false]
      have hgt127 := ble_false.mp h127
      cases h8191 : Nat.ble N 8191
      · rw [cond_false]
        have hgt8191 := ble_false.mp h8191
        cases h131 : Nat.ble N 131071
        · rw [cond_false]
          have hgt131 := ble_false.mp h131
          have hfil : MSET.filter (fun p => N ≤ p) = {524287, 2147483647, 2305843009213693951} := by
            ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
            · rintro (rfl | rfl | rfl) <;> exact ⟨by decide, by omega⟩
          refine ⟨?_, by unfold MD4; omega⟩
          have hc := hcomb 618970019642690137449562111 (by omega) hhi89
          rw [hfil] at hc
          exact hc.trans (by unfold MN4 MD4; norm_num)
        · rw [cond_true]
          have hle131 := Nat.le_of_ble_eq_true h131
          have hfil : MSET.filter (fun p => N ≤ p) = {131071, 524287, 2147483647, 2305843009213693951} := by
            ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
            · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by omega⟩
          refine ⟨?_, by unfold MD3; omega⟩
          have hc := hcomb 618970019642690137449562111 (by omega) hhi89
          rw [hfil] at hc
          exact hc.trans (by unfold MN3 MD3; norm_num)
      · rw [cond_true]
        have hle8191 := Nat.le_of_ble_eq_true h8191
        have hfil : MSET.filter (fun p => N ≤ p) = {8191, 131071, 524287, 2147483647, 2305843009213693951} := by
          ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
          · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by omega⟩
        refine ⟨?_, by unfold MD2; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil] at hc
        exact hc.trans (by unfold MN2 MD2; norm_num)
    · rw [cond_true]
      have hle127 := Nat.le_of_ble_eq_true h127
      cases h31 : Nat.ble N 31
      · rw [cond_false]
        have hgt31 := ble_false.mp h31
        have hfil : MSET.filter (fun p => N ≤ p) = {127, 8191, 131071, 524287, 2147483647, 2305843009213693951} := by
          ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by omega⟩
        refine ⟨?_, by unfold MD1; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil] at hc
        exact hc.trans (by unfold MN1 MD1; norm_num)
      · rw [cond_true]
        have hle31 := Nat.le_of_ble_eq_true h31
        have hfil : MSET.filter (fun p => N ≤ p) = MSET := by
          ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h, _⟩; exact h
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by omega⟩
        refine ⟨?_, by unfold MD0; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil] at hc
        exact hc.trans (by unfold MSET MN0 MD0; norm_num)

-- Section 7. Lower bounds: Fast, Mod3, and Gcd3+Sharp.

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 2188 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E; push_cast at h; exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]; field_simp; rw [pow_succ] at hcast; linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast; field_simp

theorem base_ratio_eq {S Pi mn md : ℕ} (hPi : 0 < Pi) (hmd : 0 < md) :
    (((2 ^ 256 + 1) * 2188 * S * mn : ℕ) : ℚ) / (((2 * 2 ^ 256 * 2187 * Pi * md : ℕ) : ℚ)) =
      (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) * ((S : ℚ) / Pi) * ((mn : ℚ) / md) / 2 := by
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hmdq : (0 : ℚ) < md := by exact_mod_cast hmd
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  field_simp

theorem contra_from_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi mn md : ℕ} (b : Base P X N PN fu F OQ S Pi) (hmd : 0 < md)
    {B : ℚ} (hQle : ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤ ((mn : ℚ) / md) * B)
    (_hB0 : 0 ≤ B)
    (hlt : (((2 ^ 256 + 1) * 2188 * S * mn : ℕ) : ℚ) / (((2 * 2 ^ 256 * 2187 * Pi * md : ℕ) : ℚ)) * B < 1) :
    False := by
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (b.xP x hx)).1.pos
  have hPipos : 0 < Pi := b.hPi ▸ List.prod_pos hXpos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x; rw [Finset.mem_filter, List.mem_toFinset]; exact ⟨fun h => h.2, fun h => ⟨b.xP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ b.nd, weight_list X hXpos, ← b.hS, ← b.hPi] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 256 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (S : ℚ) / Pi := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) ≤ (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) :=
    mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  have h2 : (S : ℚ) / Pi * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
      (S : ℚ) / Pi * (((mn : ℚ) / md) * B) := mul_le_mul_of_nonneg_left hQle hSq
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
      ((S : ℚ) / Pi * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) * ((S : ℚ) / Pi) * ((mn : ℚ) / md) * B := by
    calc (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
        ((S : ℚ) / Pi * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) * ((S : ℚ) / Pi * (((mn : ℚ) / md) * B)) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  rw [base_ratio_eq hPipos hmd] at hlt
  linarith

theorem lowOkFast_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi L : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < L → p ∈ X)
    (hL8 : 8 ≤ L)
    (hnum : (2 ^ 256 + 1) * 2188 * S * (mPair L).1 * (L + 1) ^ (OQ.length + ledgerLeftA S) <
      2 * 2 ^ 256 * 2187 * Pi * (mPair L).2 * (L - 1) ^ (OQ.length + ledgerLeftA S)) : False := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQL : ∀ q ∈ P.filter (fun p => p ∉ X), L ≤ q := fun q hq => by
    by_contra hlt; exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1; rw [h1] at this; exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le; omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ OQ.map Prod.fst := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by by_contra hcX; exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun e => C.hc547 q hqP (e ▸ (hg q).1)),
      fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (b.xP x hx) (hg q).1 hcx) ▸ hx)⟩
    obtain ⟨e, he, hec⟩ := b.op _ hop
    exact List.mem_map.mpr ⟨e, he, hec⟩
  have hβL : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((L : ℚ) + 1) / ((L : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQL q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hL2 : (2 : ℚ) ≤ L := by exact_mod_cast (by omega : 2 ≤ L)
  have hBL1 : (1 : ℚ) ≤ ((L : ℚ) + 1) / ((L : ℚ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ OQ.length := by
    have hlen : (OQ.map Prod.fst).toFinset.card ≤ OQ.length :=
      (List.toFinset_card_le _).trans (le_of_eq (List.length_map _))
    refine (Finset.card_le_card_of_injOn g (t := (OQ.map Prod.fst).toFinset) ?_ ?_).trans hlen
    · intro q hq; obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 7 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * S := fun hd => by
    rw [b.hS] at hd
    have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have h1 := prod_mul_dvd b.xP b.nd (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
      (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
    have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
        ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
    exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeftA S :=
    ledger_spec hledB
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k := fun q hq => by
    obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
    obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
    refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
    have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
    rw [Finset.mem_singleton] at this
    exact hzq (this ▸ hcd)
  obtain ⟨hprodC, hmd⟩ := mPair_bound hL8
    (fun q hq => (C.hP q (hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).1)
    (fun q hq => hQL q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)) hpow
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβL q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβL q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1) (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hB0 : (0 : ℚ) ≤ ((L : ℚ) + 1) / ((L : ℚ) - 1) := le_trans zero_le_one hBL1
  have hpowle : (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ (OQ.length + ledgerLeftA S) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hBL1 (Nat.add_le_add hcardA hcardB)
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((mPair L).1 : ℚ) / ((mPair L).2 : ℚ)) * (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ (OQ.length + ledgerLeftA S) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc, mul_comm (((mPair L).1 : ℚ) / _)]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_ (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  refine contra_from_bound C b hmd (hpath.trans hRbound) (pow_nonneg hB0 _) ?_
  have hPipos : 0 < Pi := b.hPi ▸ List.prod_pos (fun x hx => (C.hP x (b.xP x hx)).1.pos)
  have hLm1 : (0 : ℚ) < (L : ℚ) - 1 := by linarith
  have hden_pos : (0 : ℚ) < (((2 * 2 ^ 256 * 2187 * Pi * (mPair L).2 : ℕ) : ℚ)) * ((L : ℚ) - 1) ^ (OQ.length + ledgerLeftA S) :=
    mul_pos (by exact_mod_cast (show 0 < 2 * 2 ^ 256 * 2187 * Pi * (mPair L).2 by positivity)) (pow_pos hLm1 _)
  rw [div_pow, div_mul_div_comm, div_lt_one hden_pos]
  have hq := (Nat.cast_lt (α := ℚ)).mpr hnum
  have hLsub : ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hLadd : ((L + 1 : ℕ) : ℚ) = (L : ℚ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
  rw [Nat.cast_mul (m := (2 ^ 256 + 1) * 2188 * S * (mPair L).1),
      Nat.cast_mul (m := 2 * 2 ^ 256 * 2187 * Pi * (mPair L).2),
      Nat.cast_pow, Nat.cast_pow, hLadd, hLsub] at hq
  exact hq

theorem lowOkFast_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi L : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < L → p ∈ X)
    (hchk : lowOkFast OQ S Pi L = true) : False := by
  rw [lowOkFast_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  exact lowOkFast_kill C b hcl hchk.1 hchk.2

-- Ordered-parent and β_sharp infrastructure (when ledgerLeftA S = 0).

noncomputable def β_sharp (q : ℕ) : ℚ :=
  if smallComp (2 * q - 1) = true ∧ 8 ≤ q then
    (4 * ((q : ℚ) + 1)) / (4 * (q : ℚ) - 1)
  else
    ((q : ℚ) + 1) / ((q : ℚ) - 1)

theorem β_sharp_le_B {q : ℕ} (_hq : 2 ≤ q) : β_sharp q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
  unfold β_sharp
  split_ifs with h
  · have hq8 : (8 : ℚ) ≤ q := by exact_mod_cast h.2
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · exact le_refl _

theorem β_sharp_nonneg {q : ℕ} (hq : 1 ≤ q) : 0 ≤ β_sharp q := by
  unfold β_sharp
  split_ifs with h
  · have hq8 : (8 : ℚ) ≤ q := by exact_mod_cast h.2
    exact div_nonneg (by linarith) (by linarith)
  · exact B_nonneg (by omega)

theorem one_add_le_β_sharp {q : ℕ} (hq : 2 ≤ q) : 1 + 1 / (q : ℚ) ≤ β_sharp q := by
  unfold β_sharp
  split_ifs with h
  · have hq8 : (8 : ℚ) ≤ q := by exact_mod_cast h.2
    have e : 1 + 1 / (q : ℚ) = ((q : ℚ) + 1) / (q : ℚ) := by field_simp
    rw [e, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · exact one_add_le_B hq

theorem β_sharp_step {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpno3 : ¬ 3 ∣ p + 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hqno3 : ¬ 3 ∣ q + 1) (hdvd : q ∣ p + 1) :
    (1 + 1 / (q : ℚ)) * β_sharp p ≤ β_sharp q := by
  have h2q := two_mul_le hq hq2 hp hp2 hdvd
  have hble := β_sharp_le_B hp.two_le
  have h1q0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
  have hstepB : (1 + 1 / (q : ℚ)) * β_sharp p ≤ (1 + 1 / (q : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
    mul_le_mul_of_nonneg_left hble h1q0
  conv_rhs => unfold β_sharp
  split_ifs with h
  · obtain ⟨hsc, hq8⟩ := h
    have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
    have h2dvd : 2 ∣ p + 1 := ⟨(p + 1) / 2, by omega⟩
    have h2q_dvd : 2 * q ∣ p + 1 :=
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hqodd)).mul_dvd_of_dvd_of_dvd h2dvd hdvd
    obtain ⟨k, hk⟩ := h2q_dvd
    have hk4 : 4 ≤ k := by
      by_contra hlt
      have hqmod : q % 3 = 1 := by
        have h3nd : ¬ 3 ∣ q := fun hd => hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd).symm
        omega
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl
      · omega
      · have heq : p = 2 * q - 1 := by omega
        rw [← heq, not_smallComp hp] at hsc; exact absurd hsc (by simp)
      · have h3p : 3 ∣ p := by omega
        exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p).symm
      · exact hpno3 ⟨2 * q, by omega⟩
    have h8q : 8 * q - 1 ≤ p := by
      have : 2 * q * 4 ≤ 2 * q * k := Nat.mul_le_mul_left _ hk4
      omega
    have hB8 : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (((8 * q - 1 : ℕ) : ℚ) + 1) / (((8 * q - 1 : ℕ) : ℚ) - 1) :=
      B_anti (by omega) h8q
    have hqq : (8 : ℚ) ≤ q := by exact_mod_cast hq8
    have he8 : (1 + 1 / (q : ℚ)) * ((((8 * q - 1 : ℕ) : ℚ) + 1) / (((8 * q - 1 : ℕ) : ℚ) - 1)) =
        4 * ((q : ℚ) + 1) / (4 * (q : ℚ) - 1) := by
      have hsub : ((8 * q - 1 : ℕ) : ℚ) = 8 * (q : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hsub, show (8 * (q : ℚ) - 1) - 1 = 2 * (4 * (q : ℚ) - 1) by ring,
          show (8 * (q : ℚ) - 1) + 1 = 8 * (q : ℚ) by ring]
      field_simp; ring
    exact hstepB.trans ((mul_le_mul_of_nonneg_left hB8 h1q0).trans (le_of_eq he8))
  · exact hstepB.trans (B_step hq.two_le h2q)

theorem sharp_of_ge_two_mul {q l0 : ℕ} (hl0 : 8 ≤ l0) (hq : 2 * l0 ≤ q) :
    β_sharp q ≤ 4 * ((l0 : ℚ) + 1) / (4 * (l0 : ℚ) - 1) := by
  have h1 : β_sharp q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := β_sharp_le_B (by omega)
  have h2 : ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ (((2 * l0 : ℕ) : ℚ) + 1) / (((2 * l0 : ℕ) : ℚ) - 1) :=
    B_anti (by omega) hq
  have hlq : (8 : ℚ) ≤ l0 := by exact_mod_cast hl0
  have h3 : (((2 * l0 : ℕ) : ℚ) + 1) / (((2 * l0 : ℕ) : ℚ) - 1) ≤ 4 * ((l0 : ℚ) + 1) / (4 * (l0 : ℚ) - 1) := by
    push_cast
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  exact h1.trans (h2.trans h3)

theorem liftQ_spec {N PN q pq a : ℕ} (hPN : ∃ m, PN = 2 ^ m) (hPN1 : PN ≤ N) (hPN2 : N < 2 * PN)
    (hpq : ∃ k, pq = 2 ^ k) (hpq1 : pq ≤ q) (hpq2 : q < 2 * pq) (ha : 1 ≤ a) (hgt : N < 2 ^ a * q) :
    (∃ b, 1 ≤ b ∧ liftQ N PN q pq = 2 ^ b * q) ∧ N < liftQ N PN q pq ∧ liftQ N PN q pq ≤ 2 ^ a * q := by
  rw [liftQ_eq]
  cases h2q : Nat.blt N (2 * q)
  · rw [cond_false, liftQAux_eq]
    have h2qle : 2 * q ≤ N := blt_false.mp h2q
    obtain ⟨m, rfl⟩ := hPN; obtain ⟨k, rfl⟩ := hpq
    have hkm : k < m := by
      by_contra hge
      have : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
      omega
    obtain ⟨d, rfl⟩ : ∃ d, m = k + (d + 1) := ⟨m - k - 1, by omega⟩
    have hdiv : 2 ^ (k + (d + 1)) / 2 ^ k = 2 ^ (d + 1) := by
      rw [pow_add]; exact Nat.mul_div_cancel_left _ (by positivity)
    rw [hdiv]
    cases hv1 : Nat.blt N (2 ^ (d + 1) * q)
    · rw [cond_false]
      have hv1le : 2 ^ (d + 1) * q ≤ N := blt_false.mp hv1
      have hgt2 : N < 2 * (2 ^ (d + 1) * q) := by
        have h1 : 2 ^ (k + (d + 1)) * 2 = 2 * (2 ^ (d + 1) * 2 ^ k) := by rw [pow_add]; ring
        have h2 : 2 * (2 ^ (d + 1) * 2 ^ k) ≤ 2 * (2 ^ (d + 1) * q) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpq1)
        omega
      have ha2 : d + 2 ≤ a := by
        by_contra hlt
        have : 2 ^ a ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (show a ≤ d + 1 by omega)
        have : 2 ^ a * q ≤ 2 ^ (d + 1) * q := Nat.mul_le_mul_right q this
        omega
      have heq : 2 * (2 ^ (d + 1) * q) = 2 ^ (d + 2) * q := by rw [pow_succ]; ring
      refine ⟨⟨d + 2, by omega, heq⟩, hgt2, ?_⟩
      rw [heq]; exact Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by norm_num) ha2)
    · rw [cond_true]
      have hv1gt : N < 2 ^ (d + 1) * q := Nat.blt_eq.mp hv1
      have ha1 : d + 1 ≤ a := by
        by_contra hlt
        have h1 : 2 ^ a ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (show a ≤ d by omega)
        have h2 : 2 ^ a * q < 2 ^ d * (2 * 2 ^ k) :=
          lt_of_le_of_lt (Nat.mul_le_mul_right q h1) (Nat.mul_lt_mul_of_pos_left hpq2 (by positivity))
        have e : 2 ^ d * (2 * 2 ^ k) = 2 ^ (k + (d + 1)) := by rw [pow_add, pow_succ]; ring
        rw [e] at h2; omega
      exact ⟨⟨d + 1, by omega, rfl⟩, hv1gt, Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by norm_num) ha1)⟩
  · rw [cond_true]
    have h2qgt : N < 2 * q := Nat.blt_eq.mp h2q
    refine ⟨⟨1, le_refl 1, by ring⟩, h2qgt, ?_⟩
    have : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    exact Nat.mul_le_mul_right q (by omega)

theorem mod3Pair_spec {Ljoint v : ℕ} (hv : 4 ≤ v) (hLj : Ljoint = 0 ∨ 4 ≤ Ljoint) :
    0 < (mod3Pair Ljoint v).2 ∧
    (1 : ℚ) ≤ ((mod3Pair Ljoint v).1 : ℚ) / ((mod3Pair Ljoint v).2 : ℚ) ∧
    (∀ q : ℕ, q.Prime → q ≠ 3 →
      ((∃ k, q + 1 = 2 ^ k * v) ∨ (Ljoint ≠ 0 ∧ Ljoint ≤ q)) →
      β_sharp q ≤ ((mod3Pair Ljoint v).1 : ℚ) / ((mod3Pair Ljoint v).2 : ℚ)) := by
  rw [mod3Pair_eq]
  have hB : ∀ L : ℕ, 3 ≤ L → 0 < L - 1 ∧ (1 : ℚ) ≤ ((L + 1 : ℕ) : ℚ) / ((L - 1 : ℕ) : ℚ) ∧
      (∀ q : ℕ, L ≤ q → β_sharp q ≤ ((L + 1 : ℕ) : ℚ) / ((L - 1 : ℕ) : ℚ)) := by
    intro L hL
    have hsub : ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hLq : (3 : ℚ) ≤ L := by exact_mod_cast hL
    refine ⟨by omega, ?_, fun q hq => ?_⟩
    · rw [Nat.cast_succ, hsub, le_div_iff₀ (by linarith)]; linarith
    · rw [Nat.cast_succ, hsub]
      exact (β_sharp_le_B (by omega)).trans (B_anti (by omega) hq)
  cases hm3 : Nat.beq ((v - 1) % 3) 0
  · rw [cond_false]
    cases hb : (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (v - 1))
    · rw [cond_false]
      have hL := hB (v - 1) (by omega)
      have ep : (v, v - 2) = ((v - 1) + 1, (v - 1) - 1) := Prod.ext (by omega) (by omega)
      rw [ep]
      refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
      rcases hq with ⟨k, hk⟩ | ⟨hn0, hle⟩
      · have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
        have : v ≤ 2 ^ k * v := Nat.le_mul_of_pos_left _ h2k
        omega
      · rw [Bool.and_eq_false_iff, Bool.not_eq_false', Nat.beq_eq] at hb
        rcases hb with rfl | hgt
        · exact absurd rfl hn0
        · have := ble_false.mp hgt; omega
    · rw [cond_true]
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff, Nat.ble_eq] at hb
      have hLj4 : 4 ≤ Ljoint := hLj.resolve_left hb.1
      have hL := hB Ljoint (by omega)
      refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
      rcases hq with ⟨k, hk⟩ | ⟨_, hle⟩
      · have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
        have : v ≤ 2 ^ k * v := Nat.le_mul_of_pos_left _ h2k
        omega
      · exact hle
  · rw [cond_true]
    have hv03 : 3 ∣ v - 1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hm3)
    have hsolo_ge : ∀ q : ℕ, q.Prime → q ≠ 3 → (∃ k, q + 1 = 2 ^ k * v) → 2 * v - 1 ≤ q := by
      intro q hqp hq3 ⟨k, hk⟩
      rcases k with _ | k
      · rw [pow_zero, one_mul] at hk
        have hqeq : q = v - 1 := by omega
        exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp (hqeq ▸ hv03)).symm hq3
      · have h2k : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (show 1 ≤ k + 1 by omega)
        have : 2 * v ≤ 2 ^ (k + 1) * v := Nat.mul_le_mul_right _ (by omega)
        omega
    cases hb : (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (2 * v - 1))
    · rw [cond_false]
      have hL := hB (2 * v - 1) (by omega)
      have ep : (2 * v, 2 * v - 2) = ((2 * v - 1) + 1, (2 * v - 1) - 1) := Prod.ext (by omega) (by omega)
      rw [ep]
      refine ⟨hL.1, hL.2.1, fun q hqp hq3 hq => hL.2.2 q ?_⟩
      rcases hq with hs | ⟨hn0, hle⟩
      · exact hsolo_ge q hqp hq3 hs
      · rw [Bool.and_eq_false_iff, Bool.not_eq_false', Nat.beq_eq] at hb
        rcases hb with rfl | hgt
        · exact absurd rfl hn0
        · have := ble_false.mp hgt; omega
    · rw [cond_true]
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff, Nat.ble_eq] at hb
      have hLj4 : 4 ≤ Ljoint := hLj.resolve_left hb.1
      have hL := hB Ljoint (by omega)
      refine ⟨hL.1, hL.2.1, fun q hqp hq3 hq => hL.2.2 q ?_⟩
      rcases hq with hs | ⟨_, hle⟩
      · exact hb.2.trans (hsolo_ge q hqp hq3 hs)
      · exact hle

theorem badSolo_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {F : List ℕ}
    (hfX : ∀ x ∈ F, x ∈ X) {q : ℕ} (hqP : q ∈ P) (hqX : q ∉ X) : badSolo F q = false := by
  unfold badSolo
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff]
  refine ⟨?_, C.hbad q hqP, ?_, not_smallComp (C.hP q hqP).1⟩
  · rw [beq_false_iff]
    intro h0
    have h3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (C.hP q hqP).1).mp h3
    exact C.hz (this ▸ hqP)
  · cases hb : memB q F
    · rfl
    · exact absurd (hfX q ((memB_iff q F).mp hb)) hqX

theorem gcd3Pair_spec {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {F : List ℕ}
    (hfX : ∀ x ∈ F, x ∈ X) (Ljoint : ℕ) (hLj : Ljoint = 0 ∨ 4 ≤ Ljoint) :
    ∀ (k v : ℕ), 4 ≤ v →
    0 < (gcd3Pair F Ljoint k v).2 ∧
    (1 : ℚ) ≤ ((gcd3Pair F Ljoint k v).1 : ℚ) / ((gcd3Pair F Ljoint k v).2 : ℚ) ∧
    (∀ q : ℕ, q ∈ P → q ∉ X →
      ((∃ a, q + 1 = 2 ^ a * v) ∨ (Ljoint ≠ 0 ∧ Ljoint ≤ q)) →
      β_sharp q ≤ ((gcd3Pair F Ljoint k v).1 : ℚ) / ((gcd3Pair F Ljoint k v).2 : ℚ)) := by
  have hB : ∀ L : ℕ, 3 ≤ L → 0 < L - 1 ∧ (1 : ℚ) ≤ ((L + 1 : ℕ) : ℚ) / ((L - 1 : ℕ) : ℚ) ∧
      (∀ q : ℕ, L ≤ q → β_sharp q ≤ ((L + 1 : ℕ) : ℚ) / ((L - 1 : ℕ) : ℚ)) := by
    intro L hL
    have hsub : ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hLq : (3 : ℚ) ≤ L := by exact_mod_cast hL
    refine ⟨by omega, ?_, fun q hq => ?_⟩
    · rw [Nat.cast_succ, hsub, le_div_iff₀ (by linarith)]; linarith
    · rw [Nat.cast_succ, hsub]
      exact (β_sharp_le_B (by omega)).trans (B_anti (by omega) hq)
  intro k
  induction k with
  | zero =>
    intro v hv
    rw [gcd3Pair_zero]
    cases hb : (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (v - 1))
    · rw [cond_false]
      have hL := hB (v - 1) (by omega)
      have ep : (v, v - 2) = ((v - 1) + 1, (v - 1) - 1) := Prod.ext (by omega) (by omega)
      rw [ep]
      refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
      rcases hq with ⟨a, ha⟩ | ⟨hn0, hle⟩
      · have : v ≤ 2 ^ a * v := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by norm_num))
        omega
      · rw [Bool.and_eq_false_iff, Bool.not_eq_false', Nat.beq_eq] at hb
        rcases hb with rfl | hgt
        · exact absurd rfl hn0
        · have := ble_false.mp hgt; omega
    · rw [cond_true]
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff, Nat.ble_eq] at hb
      have hLj4 : 4 ≤ Ljoint := hLj.resolve_left hb.1
      have hL := hB Ljoint (by omega)
      refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
      rcases hq with ⟨a, ha⟩ | ⟨_, hle⟩
      · have : v ≤ 2 ^ a * v := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by norm_num))
        omega
      · exact hle
  | succ k ih =>
    intro v hv
    rw [gcd3Pair_succ]
    cases hb : (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (v - 1))
    · rw [cond_false]
      have hLj_gt : Ljoint ≠ 0 → v - 1 < Ljoint := by
        intro hn0
        rw [Bool.and_eq_false_iff, Bool.not_eq_false', Nat.beq_eq] at hb
        exact ble_false.mp (hb.resolve_left hn0)
      cases hbs : badSolo F (v - 1)
      · rw [cond_false]
        cases hsh : (Nat.ble 8 (v - 1) && ((Nat.beq Ljoint 0 || Nat.ble (2 * (v - 1)) Ljoint) && smallComp (2 * (v - 1) - 1)))
        · rw [cond_false]
          have hL := hB (v - 1) (by omega)
          have ep : (v, v - 2) = ((v - 1) + 1, (v - 1) - 1) := Prod.ext (by omega) (by omega)
          rw [ep]
          refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
          rcases hq with ⟨a, ha⟩ | ⟨hn0, hle⟩
          · have : v ≤ 2 ^ a * v := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by norm_num))
            omega
          · have := hLj_gt hn0; omega
        · rw [cond_true]
          simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hsh
          obtain ⟨hv8, hLj2, hsc⟩ := hsh
          set v0 := v - 1
          have hv_eq : v = v0 + 1 := by omega
          have hvq : (8 : ℚ) ≤ v0 := by exact_mod_cast hv8
          have he : ((4 * v : ℕ) : ℚ) / ((4 * v0 - 1 : ℕ) : ℚ) =
              4 * ((v0 : ℚ) + 1) / (4 * (v0 : ℚ) - 1) := by
            rw [hv_eq, Nat.cast_sub (by omega)]; push_cast; ring
          refine ⟨by omega, ?_, fun q _ _ hq => ?_⟩
          · rw [he, le_div_iff₀ (by linarith)]; linarith
          · rw [he]
            rcases hq with ⟨a, ha⟩ | ⟨hn0, hle⟩
            · rcases a with _ | a
              · rw [pow_zero, one_mul] at ha
                have hqv : q = v0 := by omega
                rw [hqv]; unfold β_sharp; rw [if_pos ⟨hsc, hv8⟩]
              · have h2a : 2 ^ 1 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (show 1 ≤ a + 1 by omega)
                have : 2 * v ≤ 2 ^ (a + 1) * v := Nat.mul_le_mul_right _ (by omega)
                exact sharp_of_ge_two_mul hv8 (by omega)
            · have h2le : 2 * v0 ≤ Ljoint := hLj2.resolve_left hn0
              exact sharp_of_ge_two_mul hv8 (h2le.trans hle)
      · rw [cond_true]
        have ih' := ih (2 * v) (by omega)
        refine ⟨ih'.1, ih'.2.1, fun q hqP hqX hq => ih'.2.2 q hqP hqX ?_⟩
        rcases hq with ⟨a, ha⟩ | hJ
        · left
          rcases a with _ | a
          · rw [pow_zero, one_mul] at ha
            have hqv : q = v - 1 := by omega
            rw [← hqv, badSolo_false C hfX hqP hqX] at hbs
            exact absurd hbs (by simp)
          · exact ⟨a, by rw [ha, pow_succ]; ring⟩
        · exact Or.inr hJ
    · rw [cond_true]
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff, Nat.ble_eq] at hb
      have hLj4 : 4 ≤ Ljoint := hLj.resolve_left hb.1
      have hL := hB Ljoint (by omega)
      refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
      rcases hq with ⟨a, ha⟩ | ⟨_, hle⟩
      · have : v ≤ 2 ^ a * v := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by norm_num))
        omega
      · exact hle

-- Unified ordered-parent setup when ledgerLeftA S = 0.

theorem led0_setup {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (hled0 : ledgerLeftA S = 0) :
    ∃ (g : ℕ → ℕ) (R : Finset ℕ),
      ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ R, β_sharp q ∧
      (∀ q ∈ R, q ∈ P ∧ q ∉ X ∧ N ≤ q) ∧
      (∀ q ∈ R, g q = 1 → ∃ k, q + 1 = 2 ^ k) ∧
      (∀ q ∈ R, g q ≠ 1 → g q ∈ OQ.map Prod.fst) ∧
      (∀ q ∈ R, ∀ q' ∈ R, g q ≠ 1 → g q = g q' → q = q') ∧
      (∀ q ∈ R, ∀ e ∈ OQ, g q = e.1 →
        (∃ a, 1 ≤ a ∧ q + 1 = 2 ^ a * e.1) ∨
        (∃ e' ∈ OQ, e.1 < e'.1 ∧ 2 * e.1 * e'.1 - 1 ≤ q)) := by
  classical
  set Q := P.filter (fun p => p ∉ X)
  have hQP : ∀ q ∈ Q, q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ Q, q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ Q, N ≤ q := fun q hq => by by_contra hlt; exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hno3 : ∀ q ∈ Q, ¬ 3 ∣ q + 1 := fun q hq h3 => by
    have h1 := prod_mul_dvd b.xP b.nd (T := {q}) (Finset.singleton_subset_iff.mpr (hQP q hq))
      (fun r hr => (Finset.mem_singleton.mp hr) ▸ hQX q hq)
    rw [Finset.prod_singleton, ← b.hS] at h1
    have h2 : ¬ 3 ^ 7 ∣ 3 ^ 1 * S := fun hd => by
      have h3' : 3 ^ 1 * S ∣ (q + 1) * S := Nat.mul_dvd_mul_right (by simpa using h3) S
      exact C.led (hd.trans (h3'.trans h1))
    have := ledger_spec h2
    omega
  let SQ : ℕ → Finset ℕ := fun q => (q + 1).primeFactors.filter (fun c => c ≠ 2 ∧ c ≠ 3 ∧ c ∉ X)
  let SX : ℕ → Finset ℕ := fun q => (q + 1).primeFactors.filter (fun c => c ≠ 2 ∧ c ≠ 3 ∧ c ∈ X)
  let g : ℕ → ℕ := fun q =>
    if h : (SQ q).Nonempty then (SQ q).min' h
    else if h' : (SX q).Nonempty then (SX q).min' h'
    else 1
  have hgdvd : ∀ q ∈ Q, g q ≠ 1 → (g q).Prime ∧ g q ≠ 2 ∧ g q ≠ 3 ∧ g q ∣ q + 1 ∧ g q ∈ P ∧ 2 * g q ≤ q + 1 := by
    intro q hq hg1
    have hmem : g q ∈ (q + 1).primeFactors ∧ g q ≠ 2 ∧ g q ≠ 3 := by
      dsimp only [g] at hg1 ⊢
      split_ifs at hg1 ⊢ with h1 h2
      · have hm := Finset.mem_filter.mp (Finset.min'_mem (SQ q) h1); exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
      · have hm := Finset.mem_filter.mp (Finset.min'_mem (SX q) h2); exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
      · exact absurd rfl hg1
    have hc := Nat.prime_of_mem_primeFactors hmem.1
    have hcd := Nat.dvd_of_mem_primeFactors hmem.1
    have hcP := C.s1 _ hc hmem.2.1 hmem.2.2 q (hQP q hq) hcd
    exact ⟨hc, hmem.2.1, hmem.2.2, hcd, hcP, two_mul_le hc hmem.2.1 (C.hP q (hQP q hq)).1 (C.hP q (hQP q hq)).2 hcd⟩
  have hgQ1 : ∀ q ∈ Q, g q ∈ Q → g q ≠ 1 := fun q _ hgq h1 => by
    have := (C.hP _ (hQP _ hgq)).1; rw [h1] at this; exact Nat.not_prime_one this
  have hpath := path_bound g β_sharp Q.card Q rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, -, h2⟩ := hgdvd q hq (hgQ1 q hq hgq)
      have := hc.two_le; omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hc3, hd, -, -⟩ := hgdvd q hq (hgQ1 q hq hgq)
      obtain ⟨-, -, -, hd', -, -⟩ := hgdvd q' hq' (he ▸ hgQ1 q hq hgq)
      exact C.s3 _ hc hc2 hc3 q (hQP q hq) q' (hQP q' hq') hd (he ▸ hd'))
    (fun q hq => one_add_le_β_sharp (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, hc2, hc3, hd, -, -⟩ := hgdvd q hq (hgQ1 q hq hgq)
      exact β_sharp_step (C.hP q (hQP q hq)).1 (C.hP q (hQP q hq)).2 (fun e => C.hz (e ▸ hQP q hq)) (hno3 q hq)
        hc hc2 hc3 (hno3 _ hgq) hd)
  set R := Q.filter (fun q => g q ∉ Q)
  have hRQ : ∀ q ∈ R, q ∈ Q := fun q hq => (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ Q := fun q hq => (Finset.mem_filter.mp hq).2
  have hSQ_empty : ∀ q ∈ R, ¬ (SQ q).Nonempty := fun q hq hne => by
    have hgq : g q = (SQ q).min' hne := by dsimp only [g]; rw [dif_pos hne]
    have hm := Finset.mem_filter.mp (Finset.min'_mem (SQ q) hne)
    have hc := Nat.prime_of_mem_primeFactors hm.1
    have hcd := Nat.dvd_of_mem_primeFactors hm.1
    have hcP := C.s1 _ hc hm.2.1 hm.2.2.1 q (hQP q (hRQ q hq)) hcd
    exact hRg q hq (hgq ▸ Finset.mem_filter.mpr ⟨hcP, hm.2.2.2⟩)
  refine ⟨g, R, hpath, fun q hq => ⟨hQP q (hRQ q hq), hQX q (hRQ q hq), hQN q (hRQ q hq)⟩, ?_, ?_, ?_, ?_⟩
  · intro q hq hg1
    refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
    by_cases hc3 : c = 3
    · exact hno3 q (hRQ q hq) (hc3 ▸ hcd)
    · have hpf : c ∈ (q + 1).primeFactors := Nat.mem_primeFactors.mpr ⟨hc, hcd, by omega⟩
      by_cases hcX : c ∈ X
      · have hne : (SX q).Nonempty := ⟨c, Finset.mem_filter.mpr ⟨hpf, hc2, hc3, hcX⟩⟩
        have hgq : g q = (SX q).min' hne := by dsimp only [g]; rw [dif_neg (hSQ_empty q hq), dif_pos hne]
        have hm := Finset.mem_filter.mp (Finset.min'_mem (SX q) hne)
        have hcp := Nat.prime_of_mem_primeFactors hm.1
        rw [hgq] at hg1; rw [hg1] at hcp; exact Nat.not_prime_one hcp
      · exact hSQ_empty q hq ⟨c, Finset.mem_filter.mpr ⟨hpf, hc2, hc3, hcX⟩⟩
  · intro q hq hg1
    obtain ⟨hc, hc2, hc3, hcd, hcP, -⟩ := hgdvd q (hRQ q hq) hg1
    have hcX : g q ∈ X := by by_contra hcX; exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun e => C.hc547 q (hQP q (hRQ q hq)) (e ▸ hcd)),
      fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hc hc2 hc3 q (hQP q (hRQ q hq)) x (b.xP x hx) hcd hcx) ▸ hx)⟩
    obtain ⟨e, he, hec⟩ := b.op _ hop
    exact List.mem_map.mpr ⟨e, he, hec⟩
  · intro q hq q' hq' hg1 he
    obtain ⟨hc, hc2, hc3, hd, -, -⟩ := hgdvd q (hRQ q hq) hg1
    obtain ⟨-, -, -, hd', -, -⟩ := hgdvd q' (hRQ q' hq') (he ▸ hg1)
    exact C.s3 _ hc hc2 hc3 q (hQP q (hRQ q hq)) q' (hQP q' (hRQ q' hq')) hd (he ▸ hd')
  · intro q hq e he hge
    have hg1 : g q ≠ 1 := by
      have hp := (C.hP _ (b.xP _ (b.oq e he).1)).1
      rw [hge]; exact hp.ne_one
    obtain ⟨hc, hc2, hc3, hcd, -, -⟩ := hgdvd q (hRQ q hq) hg1
    have hSXne : (SX q).Nonempty := by
      by_contra hempty
      have : g q = 1 := by dsimp only [g]; rw [dif_neg (hSQ_empty q hq), dif_neg hempty]
      exact hg1 this
    have hgq_min : g q = (SX q).min' hSXne := by
      dsimp only [g]; rw [dif_neg (hSQ_empty q hq), dif_pos hSXne]
    by_cases hother : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ≠ e.1 ∧ c ∣ q + 1
    · right
      obtain ⟨c, hcp, hc2', hc3', hce, hcd'⟩ := hother
      have hpf : c ∈ (q + 1).primeFactors := Nat.mem_primeFactors.mpr ⟨hcp, hcd', by omega⟩
      have hcX : c ∈ X := by
        by_contra hcX
        exact hSQ_empty q hq ⟨c, Finset.mem_filter.mpr ⟨hpf, hc2', hc3', hcX⟩⟩
      have hcSX : c ∈ SX q := Finset.mem_filter.mpr ⟨hpf, hc2', hc3', hcX⟩
      have he_le_c : e.1 ≤ c := by rw [← hge, hgq_min]; exact Finset.min'_le (SX q) c hcSX
      have he_lt_c : e.1 < c := lt_of_le_of_ne he_le_c (Ne.symm hce)
      have hop : c ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun heq => C.hc547 q (hQP q (hRQ q hq)) (heq ▸ hcd')),
        fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hcp hc2' hc3' q (hQP q (hRQ q hq)) x (b.xP x hx) hcd' hcx) ▸ hx)⟩
      obtain ⟨e', he', he'c⟩ := b.op c hop
      refine ⟨e', he', he'c ▸ he_lt_c, ?_⟩
      have hqodd : q % 2 = 1 := (C.hP q (hQP q (hRQ q hq))).1.eq_two_or_odd.resolve_left (C.hP q (hQP q (hRQ q hq))).2
      have h2dvd : 2 ∣ q + 1 := ⟨(q + 1) / 2, by omega⟩
      have he_dvd : e.1 ∣ q + 1 := hge ▸ hcd
      have hcop1 : Nat.Coprime 2 e.1 := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ((hge ▸ hc).eq_two_or_odd.resolve_left (hge ▸ hc2)))
      have h2e : 2 * e.1 ∣ q + 1 := hcop1.mul_dvd_of_dvd_of_dvd h2dvd he_dvd
      have hcop2 : Nat.Coprime (2 * e.1) c := Nat.Coprime.mul_left
        ((Nat.coprime_primes Nat.prime_two hcp).mpr (Ne.symm hc2'))
        ((Nat.coprime_primes (hge ▸ hc) hcp).mpr (Ne.symm hce))
      have h2ec : 2 * e.1 * c ∣ q + 1 := hcop2.mul_dvd_of_dvd_of_dvd h2e hcd'
      have hle : 2 * e.1 * c ≤ q + 1 := Nat.le_of_dvd (by omega) h2ec
      rw [he'c]; omega
    · left
      have he_dvd : e.1 ∣ q + 1 := hge ▸ hcd
      obtain ⟨u, hu⟩ := he_dvd
      have hpow : ∃ a, u = 2 ^ a := by
        refine two_pow_of_no_odd_prime fun c hcp hc2' hcu => ?_
        have hcd' : c ∣ q + 1 := hu ▸ hcu.mul_left e.1
        by_cases hc3' : c = 3
        · exact hno3 q (hRQ q hq) (hc3' ▸ hcd')
        · have hce : c = e.1 := by
            by_contra hne; exact hother ⟨c, hcp, hc2', hc3', hne, hcd'⟩
          have hsq : e.1 * e.1 ∣ q + 1 := by rw [hu]; exact Nat.mul_dvd_mul_left e.1 (hce ▸ hcu)
          exact C.s6 e.1 (hge ▸ hc) (hge ▸ hc2) (hge ▸ hc3) q (hQP q (hRQ q hq)) hsq
      obtain ⟨a, ha⟩ := hpow
      have ha1 : 1 ≤ a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        rw [ha0, pow_zero] at ha
        have hqodd : q % 2 = 1 := (C.hP q (hQP q (hRQ q hq))).1.eq_two_or_odd.resolve_left (C.hP q (hQP q (hRQ q hq))).2
        have heodd : e.1 % 2 = 1 := (hge ▸ hc).eq_two_or_odd.resolve_left (hge ▸ hc2)
        rw [ha, mul_one] at hu; omega
      exact ⟨a, ha1, by rw [hu, ha, mul_comm]⟩

-- Connect loop Bool check to rational product inequality.

def mod3Step (N PN : ℕ) : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (1, 1)
  | [(q, pq)] => mod3Pair 0 (liftQ N PN q pq)
  | (q, pq) :: (q2, _) :: _ =>
    cond (Nat.ble (2 * (q * q2) - 1) N) (N + 1, N - 1) (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq))

def gcd3Step (N PN : ℕ) (F : List ℕ) : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (1, 1)
  | [(q, pq)] => gcd3Pair F 0 3 (liftQ N PN q pq)
  | (q, pq) :: (q2, _) :: _ =>
    cond (Nat.ble (2 * (q * q2) - 1) N) (N + 1, N - 1) (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq))

def stepProd (step : List (ℕ × ℕ) → ℕ × ℕ) : List (ℕ × ℕ) → ℚ
  | [] => 1
  | e :: rest => (((step (e :: rest)).1 : ℚ) / ((step (e :: rest)).2 : ℚ)) * stepProd step rest

theorem lowMod3Loop_lt (N PN : ℕ) : ∀ (T : List (ℕ × ℕ)) (num den : ℕ), 0 < den →
    (∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest).Sublist T → 0 < (mod3Step N PN (e :: rest)).2) →
    lowMod3Loop N PN T num den = true →
    ((num : ℚ) / (den : ℚ)) * stepProd (mod3Step N PN) T < 1
  | [], num, den, hden, _, h => by
    have h0 : lowMod3Loop N PN [] num den = Nat.blt num den := rfl
    rw [h0] at h; rw [stepProd, mul_one, div_lt_one (by exact_mod_cast hden)]
    exact_mod_cast Nat.blt_eq.mp h
  | [(q, pq)], num, den, hden, hpos, h => by
    have h0 : lowMod3Loop N PN [(q, pq)] num den =
        Nat.blt (num * (mod3Pair 0 (liftQ N PN q pq)).1) (den * (mod3Pair 0 (liftQ N PN q pq)).2) := by
      unfold lowMod3Loop; rcases mod3Pair 0 (liftQ N PN q pq) with ⟨fn, fd⟩; rfl
    rw [h0] at h
    have hfd : 0 < (mod3Pair 0 (liftQ N PN q pq)).2 := hpos (q, pq) [] (List.Sublist.refl _)
    have hlt := Nat.blt_eq.mp h
    have hsp : stepProd (mod3Step N PN) [(q, pq)] =
        ((mod3Pair 0 (liftQ N PN q pq)).1 : ℚ) / ((mod3Pair 0 (liftQ N PN q pq)).2 : ℚ) := by
      simp [stepProd, mod3Step]
    rw [hsp, div_mul_div_comm, div_lt_one (by exact_mod_cast Nat.mul_pos hden hfd)]
    exact_mod_cast hlt
  | (q, pq) :: (q2, pq2) :: rest, num, den, hden, hpos, h => by
    have h0 : lowMod3Loop N PN ((q, pq) :: (q2, pq2) :: rest) num den =
        cond (Nat.ble (2 * (q * q2) - 1) N)
          (lowMod3Loop N PN ((q2, pq2) :: rest) (num * (N + 1)) (den * (N - 1)))
          (lowMod3Loop N PN ((q2, pq2) :: rest) (num * (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).1)
            (den * (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).2)) := by
      conv_lhs => unfold lowMod3Loop
      change cond (Nat.ble (2 * (q * q2) - 1) N) _ _ = _
      cases Nat.ble (2 * (q * q2) - 1) N
      · rw [cond_false, cond_false]; rcases mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq) with ⟨fn, fd⟩; rfl
      · rfl
    rw [h0] at h
    have hstep_pos : 0 < (mod3Step N PN ((q, pq) :: (q2, pq2) :: rest)).2 := hpos _ _ (List.Sublist.refl _)
    have htail_pos : ∀ (e : ℕ × ℕ) (r : List (ℕ × ℕ)), (e :: r).Sublist ((q2, pq2) :: rest) →
        0 < (mod3Step N PN (e :: r)).2 := fun e r hs => hpos e r (List.Sublist.cons _ hs)
    have hstep_def : mod3Step N PN ((q, pq) :: (q2, pq2) :: rest) =
        cond (Nat.ble (2 * (q * q2) - 1) N) (N + 1, N - 1) (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)) := rfl
    rw [stepProd, hstep_def]; rw [hstep_def] at hstep_pos
    cases hb : Nat.ble (2 * (q * q2) - 1) N
    · rw [hb, cond_false] at h hstep_pos; rw [cond_false]
      have ih := lowMod3Loop_lt N PN ((q2, pq2) :: rest) _ _ (Nat.mul_pos hden hstep_pos) htail_pos h
      have e : (num : ℚ) / (den : ℚ) *
          ((((mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).1 : ℚ) /
            ((mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).2 : ℚ)) *
            stepProd (mod3Step N PN) ((q2, pq2) :: rest)) =
          ((num * (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).1 : ℕ) : ℚ) /
            ((den * (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).2 : ℕ) : ℚ) *
            stepProd (mod3Step N PN) ((q2, pq2) :: rest) := by push_cast; ring
      rw [e]; exact ih
    · rw [hb, cond_true] at h hstep_pos; rw [cond_true]
      have ih := lowMod3Loop_lt N PN ((q2, pq2) :: rest) _ _ (Nat.mul_pos hden hstep_pos) htail_pos h
      have e : (num : ℚ) / (den : ℚ) *
          ((((N + 1 : ℕ) : ℚ) / ((N - 1 : ℕ) : ℚ)) * stepProd (mod3Step N PN) ((q2, pq2) :: rest)) =
          ((num * (N + 1) : ℕ) : ℚ) / ((den * (N - 1) : ℕ) : ℚ) *
            stepProd (mod3Step N PN) ((q2, pq2) :: rest) := by push_cast; ring
      rw [e]; exact ih

theorem lowGcd3Loop_lt (N PN : ℕ) (F : List ℕ) : ∀ (T : List (ℕ × ℕ)) (num den : ℕ), 0 < den →
    (∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest).Sublist T → 0 < (gcd3Step N PN F (e :: rest)).2) →
    lowGcd3Loop N PN F T num den = true →
    ((num : ℚ) / (den : ℚ)) * stepProd (gcd3Step N PN F) T < 1
  | [], num, den, hden, _, h => by
    have h0 : lowGcd3Loop N PN F [] num den = Nat.blt num den := rfl
    rw [h0] at h; rw [stepProd, mul_one, div_lt_one (by exact_mod_cast hden)]
    exact_mod_cast Nat.blt_eq.mp h
  | [(q, pq)], num, den, hden, hpos, h => by
    have h0 : lowGcd3Loop N PN F [(q, pq)] num den =
        Nat.blt (num * (gcd3Pair F 0 3 (liftQ N PN q pq)).1) (den * (gcd3Pair F 0 3 (liftQ N PN q pq)).2) := by
      unfold lowGcd3Loop; rcases gcd3Pair F 0 3 (liftQ N PN q pq) with ⟨fn, fd⟩; rfl
    rw [h0] at h
    have hfd : 0 < (gcd3Pair F 0 3 (liftQ N PN q pq)).2 := hpos (q, pq) [] (List.Sublist.refl _)
    have hlt := Nat.blt_eq.mp h
    have hsp : stepProd (gcd3Step N PN F) [(q, pq)] =
        ((gcd3Pair F 0 3 (liftQ N PN q pq)).1 : ℚ) / ((gcd3Pair F 0 3 (liftQ N PN q pq)).2 : ℚ) := by
      simp [stepProd, gcd3Step]
    rw [hsp, div_mul_div_comm, div_lt_one (by exact_mod_cast Nat.mul_pos hden hfd)]
    exact_mod_cast hlt
  | (q, pq) :: (q2, pq2) :: rest, num, den, hden, hpos, h => by
    have h0 : lowGcd3Loop N PN F ((q, pq) :: (q2, pq2) :: rest) num den =
        cond (Nat.ble (2 * (q * q2) - 1) N)
          (lowGcd3Loop N PN F ((q2, pq2) :: rest) (num * (N + 1)) (den * (N - 1)))
          (lowGcd3Loop N PN F ((q2, pq2) :: rest) (num * (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).1)
            (den * (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).2)) := by
      conv_lhs => unfold lowGcd3Loop
      change cond (Nat.ble (2 * (q * q2) - 1) N) _ _ = _
      cases Nat.ble (2 * (q * q2) - 1) N
      · rw [cond_false, cond_false]; rcases gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq) with ⟨fn, fd⟩; rfl
      · rfl
    rw [h0] at h
    have hstep_pos : 0 < (gcd3Step N PN F ((q, pq) :: (q2, pq2) :: rest)).2 := hpos _ _ (List.Sublist.refl _)
    have htail_pos : ∀ (e : ℕ × ℕ) (r : List (ℕ × ℕ)), (e :: r).Sublist ((q2, pq2) :: rest) →
        0 < (gcd3Step N PN F (e :: r)).2 := fun e r hs => hpos e r (List.Sublist.cons _ hs)
    have hstep_def : gcd3Step N PN F ((q, pq) :: (q2, pq2) :: rest) =
        cond (Nat.ble (2 * (q * q2) - 1) N) (N + 1, N - 1) (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)) := rfl
    rw [stepProd, hstep_def]; rw [hstep_def] at hstep_pos
    cases hb : Nat.ble (2 * (q * q2) - 1) N
    · rw [hb, cond_false] at h hstep_pos; rw [cond_false]
      have ih := lowGcd3Loop_lt N PN F ((q2, pq2) :: rest) _ _ (Nat.mul_pos hden hstep_pos) htail_pos h
      have e : (num : ℚ) / (den : ℚ) *
          ((((gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).1 : ℚ) /
            ((gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).2 : ℚ)) *
            stepProd (gcd3Step N PN F) ((q2, pq2) :: rest)) =
          ((num * (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).1 : ℕ) : ℚ) /
            ((den * (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).2 : ℕ) : ℚ) *
            stepProd (gcd3Step N PN F) ((q2, pq2) :: rest) := by push_cast; ring
      rw [e]; exact ih
    · rw [hb, cond_true] at h hstep_pos; rw [cond_true]
      have ih := lowGcd3Loop_lt N PN F ((q2, pq2) :: rest) _ _ (Nat.mul_pos hden hstep_pos) htail_pos h
      have e : (num : ℚ) / (den : ℚ) *
          ((((N + 1 : ℕ) : ℚ) / ((N - 1 : ℕ) : ℚ)) * stepProd (gcd3Step N PN F) ((q2, pq2) :: rest)) =
          ((num * (N + 1) : ℕ) : ℚ) / ((den * (N - 1) : ℕ) : ℚ) *
            stepProd (gcd3Step N PN F) ((q2, pq2) :: rest) := by push_cast; ring
      rw [e]; exact ih

theorem suffix_mem_gt : ∀ {T : List (ℕ × ℕ)}, T.Pairwise (fun a b => a.1 < b.1) →
    ∀ {e : ℕ × ℕ} {rest : List (ℕ × ℕ)}, (e :: rest) <:+ T →
    ∀ e' ∈ T, e.1 < e'.1 → e' ∈ rest := by
  intro T
  induction T with
  | nil => intro _ _ _ hs; exact absurd (List.IsSuffix.length_le hs) (by simp)
  | cons a t ih =>
    intro hsort e rest hs e' he' hlt
    rw [List.pairwise_cons] at hsort
    rcases List.suffix_cons_iff.mp hs with heq | hs'
    · injection heq with h1 h2; subst h1; subst h2
      rcases List.mem_cons.mp he' with rfl | he'
      · omega
      · exact he'
    · rcases List.mem_cons.mp he' with rfl | he'
      · have hem : e ∈ t := hs'.subset List.mem_cons_self
        have := hsort.1 e hem; omega
      · exact ih hsort.2 hs' e' he' hlt

theorem list_prod_bound_suffix {R : Finset ℕ} {g : ℕ → ℕ}
    (hinj : ∀ q ∈ R, ∀ q' ∈ R, g q ≠ 1 → g q = g q' → q = q')
    (hβ0 : ∀ q ∈ R, 0 ≤ β_sharp q)
    (step : List (ℕ × ℕ) → ℕ × ℕ) :
    ∀ (T : List (ℕ × ℕ)), T.Pairwise (fun a b => a.1 < b.1) →
    (∀ e ∈ T, e.1 ≠ 1) →
    (∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest) <:+ T →
      0 < (step (e :: rest)).2 ∧
      (1 : ℚ) ≤ ((step (e :: rest)).1 : ℚ) / ((step (e :: rest)).2 : ℚ) ∧
      (∀ q ∈ R, g q = e.1 → β_sharp q ≤ ((step (e :: rest)).1 : ℚ) / ((step (e :: rest)).2 : ℚ))) →
    ∏ q ∈ R.filter (fun q => g q ∈ T.map Prod.fst), β_sharp q ≤ stepProd step T ∧
    0 ≤ stepProd step T := by
  intro T
  induction T with
  | nil => intro _ _ _; simp [stepProd]
  | cons e rest ih =>
    intro hsort hne1 hstep
    rw [List.pairwise_cons] at hsort
    have hs := hstep e rest (List.suffix_refl _)
    have hnotmem : e.1 ∉ rest.map Prod.fst := by
      intro hm; obtain ⟨b, hb, hbe⟩ := List.mem_map.mp hm
      have := hsort.1 b hb; omega
    have hpart : R.filter (fun q => g q ∈ (e :: rest).map Prod.fst) =
        R.filter (fun q => g q = e.1) ∪ R.filter (fun q => g q ∈ rest.map Prod.fst) := by
      ext q; simp only [List.map_cons, List.mem_cons, Finset.mem_filter, Finset.mem_union]; tauto
    have hdisj : Disjoint (R.filter (fun q => g q = e.1)) (R.filter (fun q => g q ∈ rest.map Prod.fst)) := by
      refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
      exact hnotmem ((Finset.mem_filter.mp h1).2 ▸ (Finset.mem_filter.mp h2).2)
    rw [hpart, Finset.prod_union hdisj, stepProd]
    have hhead : ∏ q ∈ R.filter (fun q => g q = e.1), β_sharp q ≤
        ((step (e :: rest)).1 : ℚ) / ((step (e :: rest)).2 : ℚ) := by
      by_cases hne : (R.filter (fun q => g q = e.1)).Nonempty
      · obtain ⟨q, hq⟩ := hne
        have hsing : R.filter (fun q => g q = e.1) = {q} := by
          ext q'; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · intro ⟨hq'R, hq'g⟩
            have ⟨hqR, hqg⟩ := Finset.mem_filter.mp hq
            exact hinj q' hq'R q hqR (hq'g ▸ hne1 e List.mem_cons_self) (hq'g.trans hqg.symm)
          · rintro rfl; exact Finset.mem_filter.mp hq
        rw [hsing, Finset.prod_singleton]
        exact hs.2.2 q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
        exact hs.2.1
    obtain ⟨htail, htail_nn⟩ := ih hsort.2 (fun x hx => hne1 x (List.mem_cons_of_mem _ hx))
      (fun x r hsuf => hstep x r (hsuf.trans (List.suffix_cons e rest)))
    have htail0 : 0 ≤ ∏ q ∈ R.filter (fun q => g q ∈ rest.map Prod.fst), β_sharp q :=
      Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp hq).1
    have hs0 : (0 : ℚ) ≤ ((step (e :: rest)).1 : ℚ) / ((step (e :: rest)).2 : ℚ) := le_trans zero_le_one hs.2.1
    exact ⟨mul_le_mul hhead htail htail0 hs0, mul_nonneg hs0 htail_nn⟩

theorem lowOkBoundary_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu ng : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (hchk : lowOkBoundary OQ F S Pi N PN ng = true) : False := by
  rw [lowOkBoundary_eq, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true] at hchk
  obtain ⟨hN8, hfast | hrest⟩ := hchk
  · exact lowOkFast_kill C b hcl hN8 (Nat.blt_eq.mp hfast)
  · rw [Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true] at hrest
    obtain ⟨hled0, hmod_or_gcd⟩ := hrest
    obtain ⟨g, R, hpath, hRinfo, hR0pow, hR1oq, hinj, hR1dich⟩ := led0_setup C b hcl hled0
    set SOQ := sortOQ OQ
    have hSOQ_sort : SOQ.Pairwise (fun a b => a.1 < b.1) := pairwise_sortOQ OQ b.oq_nd
    have hSOQ_mem : ∀ e, e ∈ SOQ ↔ e ∈ OQ := mem_sortOQ OQ
    have hβ0 : ∀ q ∈ R, 0 ≤ β_sharp q := fun q hq => β_sharp_nonneg (C.hP q (hRinfo q hq).1).1.pos
    have hsplitR := Finset.prod_filter_mul_prod_filter_not R (fun q => g q = 1) β_sharp
    obtain ⟨hR0m, hmd⟩ := mPair_bound hN8
      (fun q hq => (C.hP q (hRinfo q (Finset.mem_filter.mp hq).1).1).1)
      (fun q hq => (hRinfo q (Finset.mem_filter.mp hq).1).2.2)
      (fun q hq => hR0pow q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
    have hR0le : ∏ q ∈ R.filter (fun q => g q = 1), β_sharp q ≤ (((mPair N).1 : ℚ) / ((mPair N).2 : ℚ)) := by
      have h1 : ∏ q ∈ R.filter (fun q => g q = 1), β_sharp q ≤
          ∏ q ∈ R.filter (fun q => g q = 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
        Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
          (fun q hq => β_sharp_le_B (C.hP q (hRinfo q (Finset.mem_filter.mp hq).1).1).1.two_le)
      exact h1.trans hR0m
    have hR1eq : R.filter (fun q => ¬ g q = 1) = R.filter (fun q => g q ∈ SOQ.map Prod.fst) := by
      ext q; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hqR, hne⟩
        obtain ⟨e, he, heq⟩ := List.mem_map.mp (hR1oq q hqR hne)
        exact ⟨hqR, List.mem_map.mpr ⟨e, (hSOQ_mem e).mpr he, heq⟩⟩
      · rintro ⟨hqR, hm⟩
        refine ⟨hqR, fun h1 => ?_⟩
        obtain ⟨e, he, he1⟩ := List.mem_map.mp hm
        have hp := (C.hP _ (b.xP _ (b.oq e ((hSOQ_mem e).mp he)).1)).1
        rw [he1, h1] at hp; exact Nat.not_prime_one hp
    have hne1 : ∀ e ∈ SOQ, e.1 ≠ 1 := fun e he => (C.hP _ (b.xP _ (b.oq e ((hSOQ_mem e).mp he)).1)).1.ne_one
    have hge2 : ∀ e ∈ SOQ, 2 ≤ e.1 := fun e he => (C.hP _ (b.xP _ (b.oq e ((hSOQ_mem e).mp he)).1)).1.two_le
    have hPipos : 0 < Pi := b.hPi ▸ List.prod_pos (fun x hx => (C.hP x (b.xP x hx)).1.pos)
    have hden_pos : 0 < 2 * 2 ^ 256 * 2187 * Pi * (mPair N).2 := by positivity
    have hlq_ok : ∀ e ∈ SOQ, 4 ≤ liftQ N PN e.1 e.2 ∧
        ∀ q ∈ R, g q = e.1 → (∃ a, 1 ≤ a ∧ q + 1 = 2 ^ a * e.1) →
          ∃ a', q + 1 = 2 ^ a' * liftQ N PN e.1 e.2 := by
      intro e he
      have heO := (hSOQ_mem e).mp he
      have hep := (C.hP _ (b.xP _ (b.oq e heO).1)).1
      obtain ⟨k, hk, hk1, hk2⟩ := (b.oq e heO).2
      have hlift4 : 4 ≤ liftQ N PN e.1 e.2 := by
        have := liftQ_spec b.pn b.pn1 b.pn2 ⟨k, hk⟩ hk1 hk2 (a := N + 1) (by omega)
          (by have h1 : N < 2 ^ (N + 1) := lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by norm_num) (by omega))
              have h2 : 2 ^ (N + 1) ≤ 2 ^ (N + 1) * e.1 := Nat.le_mul_of_pos_right _ hep.pos
              omega)
        omega
      refine ⟨hlift4, fun q hq hge ⟨a, ha1, haeq⟩ => ?_⟩
      have hqN := (hRinfo q hq).2.2
      obtain ⟨⟨b0, hb1, hbeq⟩, -, hble⟩ := liftQ_spec b.pn b.pn1 b.pn2 ⟨k, hk⟩ hk1 hk2 ha1 (by omega)
      have hb_le_a : b0 ≤ a := by
        by_contra hgt
        have : 2 ^ a < 2 ^ b0 := Nat.pow_lt_pow_right (by norm_num) (by omega)
        have : 2 ^ a * e.1 < 2 ^ b0 * e.1 := Nat.mul_lt_mul_of_pos_right this hep.pos
        omega
      refine ⟨a - b0, ?_⟩
      rw [hbeq, haeq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hb_le_a]
    have hjoint_ok : ∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest) <:+ SOQ →
        ∀ q ∈ R, g q = e.1 →
          (∃ a', q + 1 = 2 ^ a' * liftQ N PN e.1 e.2) ∨
          match rest with
          | [] => False
          | e2 :: _ => 2 * (e.1 * e2.1) - 1 ≤ q := by
      intro e rest hsuf q hq hge
      have he : e ∈ SOQ := hsuf.subset List.mem_cons_self
      rcases hR1dich q hq e ((hSOQ_mem e).mp he) hge with hsolo | ⟨e', he', hlt, hle⟩
      · exact Or.inl ((hlq_ok e he).2 q hq hge hsolo)
      · right
        have he'r := suffix_mem_gt hSOQ_sort hsuf e' ((hSOQ_mem e').mpr he') hlt
        cases rest with
        | nil => exact absurd he'r List.not_mem_nil
        | cons e2 t =>
          have hsort_suf : (e :: e2 :: t).Pairwise (fun a b => a.1 < b.1) := hSOQ_sort.sublist hsuf.sublist
          have hsort_r := (List.pairwise_cons.mp hsort_suf).2
          have he2le : e2.1 ≤ e'.1 := by
            rcases List.mem_cons.mp he'r with rfl | hm
            · exact le_refl _
            · exact le_of_lt ((List.pairwise_cons.mp hsort_r).1 e' hm)
          have hmul : 2 * (e.1 * e2.1) ≤ 2 * e.1 * e'.1 := by
            rw [← mul_assoc]; exact Nat.mul_le_mul_left _ he2le
          omega
    rcases hmod_or_gcd with hmod | hgcd
    · have hstep_ok : ∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest) <:+ SOQ →
          0 < (mod3Step N PN (e :: rest)).2 ∧
          (1 : ℚ) ≤ ((mod3Step N PN (e :: rest)).1 : ℚ) / ((mod3Step N PN (e :: rest)).2 : ℚ) ∧
          (∀ q ∈ R, g q = e.1 → β_sharp q ≤ ((mod3Step N PN (e :: rest)).1 : ℚ) / ((mod3Step N PN (e :: rest)).2 : ℚ)) := by
        intro e rest hsuf
        have he : e ∈ SOQ := hsuf.subset List.mem_cons_self
        have hlv4 := (hlq_ok e he).1
        cases rest with
        | nil =>
          unfold mod3Step
          have hm := mod3Pair_spec (Ljoint := 0) (v := liftQ N PN e.1 e.2) hlv4 (Or.inl rfl)
          refine ⟨hm.1, hm.2.1, fun q hq hge => ?_⟩
          have hqP := (hRinfo q hq).1
          rcases hjoint_ok e [] hsuf q hq hge with hs | hf
          · exact hm.2.2 q (C.hP q hqP).1 (fun h3 => C.hz (h3 ▸ hqP)) (Or.inl hs)
          · exact False.elim hf
        | cons e2 t =>
          have he2 : e2 ∈ SOQ := hsuf.subset (List.mem_cons_of_mem _ List.mem_cons_self)
          have he_ge := hge2 e he; have he2_ge := hge2 e2 he2
          have h4 : 4 ≤ e.1 * e2.1 := by nlinarith
          have hLj4 : 4 ≤ 2 * (e.1 * e2.1) - 1 := by omega
          rcases e with ⟨q, pq⟩; rcases e2 with ⟨q2, pq2⟩
          unfold mod3Step
          dsimp only at he he2 he_ge he2_ge h4 hLj4 hlv4 ⊢
          cases hb : Nat.ble (2 * (q * q2) - 1) N
          · rw [cond_false]
            have hm := mod3Pair_spec (Ljoint := 2 * (q * q2) - 1) (v := liftQ N PN q pq) hlv4 (Or.inr hLj4)
            refine ⟨hm.1, hm.2.1, fun q' hq' hge => ?_⟩
            have hqP := (hRinfo q' hq').1
            rcases hjoint_ok (q, pq) ((q2, pq2) :: t) hsuf q' hq' hge with hs | hj
            · exact hm.2.2 q' (C.hP q' hqP).1 (fun h3 => C.hz (h3 ▸ hqP)) (Or.inl hs)
            · exact hm.2.2 q' (C.hP q' hqP).1 (fun h3 => C.hz (h3 ▸ hqP)) (Or.inr ⟨by omega, hj⟩)
          · rw [cond_true]
            have hsub : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
            have hNq : (8 : ℚ) ≤ N := by exact_mod_cast hN8
            refine ⟨by omega, ?_, fun q' hq' _ => ?_⟩
            · rw [Nat.cast_succ, hsub, le_div_iff₀ (by linarith)]; linarith
            · rw [Nat.cast_succ, hsub]
              exact (β_sharp_le_B (C.hP q' (hRinfo q' hq').1).1.two_le).trans (B_anti (by omega) (hRinfo q' hq').2.2)
      obtain ⟨hR1le, hsp0⟩ := list_prod_bound_suffix hinj hβ0 (mod3Step N PN) SOQ hSOQ_sort hne1 hstep_ok
      have hstep_pos_sub : ∀ (e : ℕ × ℕ) (r : List (ℕ × ℕ)), (e :: r).Sublist SOQ → 0 < (mod3Step N PN (e :: r)).2 := by
        intro e r hs
        have he : e ∈ SOQ := hs.subset List.mem_cons_self
        have hlv4 := (hlq_ok e he).1
        cases r with
        | nil => exact (mod3Pair_spec (Ljoint := 0) hlv4 (Or.inl rfl)).1
        | cons e2 t =>
          have he2 : e2 ∈ SOQ := hs.subset (List.mem_cons_of_mem _ List.mem_cons_self)
          have he_ge := hge2 e he; have he2_ge := hge2 e2 he2
          have h4 : 4 ≤ e.1 * e2.1 := by nlinarith
          rcases e with ⟨q, pq⟩; rcases e2 with ⟨q2, pq2⟩
          unfold mod3Step
          dsimp only at h4 hlv4 ⊢
          cases Nat.ble (2 * (q * q2) - 1) N
          · rw [cond_false]; exact (mod3Pair_spec (Ljoint := 2 * (q * q2) - 1) hlv4 (Or.inr (by omega))).1
          · rw [cond_true]; omega
      have hlt := lowMod3Loop_lt N PN SOQ _ _ hden_pos hstep_pos_sub hmod
      have hRle : ∏ q ∈ R, β_sharp q ≤ (((mPair N).1 : ℚ) / ((mPair N).2 : ℚ)) * stepProd (mod3Step N PN) SOQ := by
        rw [← hsplitR, hR1eq]
        exact mul_le_mul hR0le hR1le (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      exact contra_from_bound C b hmd (hpath.trans hRle) hsp0 hlt
    · rw [Bool.and_eq_true] at hgcd
      have hstep_ok : ∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest) <:+ SOQ →
          0 < (gcd3Step N PN F (e :: rest)).2 ∧
          (1 : ℚ) ≤ ((gcd3Step N PN F (e :: rest)).1 : ℚ) / ((gcd3Step N PN F (e :: rest)).2 : ℚ) ∧
          (∀ q ∈ R, g q = e.1 → β_sharp q ≤ ((gcd3Step N PN F (e :: rest)).1 : ℚ) / ((gcd3Step N PN F (e :: rest)).2 : ℚ)) := by
        intro e rest hsuf
        have he : e ∈ SOQ := hsuf.subset List.mem_cons_self
        have hlv4 := (hlq_ok e he).1
        cases rest with
        | nil =>
          unfold gcd3Step
          have hg3 := gcd3Pair_spec C b.fX 0 (Or.inl rfl) 3 (liftQ N PN e.1 e.2) hlv4
          refine ⟨hg3.1, hg3.2.1, fun q hq hge => ?_⟩
          rcases hjoint_ok e [] hsuf q hq hge with hs | hf
          · exact hg3.2.2 q (hRinfo q hq).1 (hRinfo q hq).2.1 (Or.inl hs)
          · exact False.elim hf
        | cons e2 t =>
          have he2 : e2 ∈ SOQ := hsuf.subset (List.mem_cons_of_mem _ List.mem_cons_self)
          have he_ge := hge2 e he; have he2_ge := hge2 e2 he2
          have h4 : 4 ≤ e.1 * e2.1 := by nlinarith
          have hLj4 : 4 ≤ 2 * (e.1 * e2.1) - 1 := by omega
          rcases e with ⟨q, pq⟩; rcases e2 with ⟨q2, pq2⟩
          unfold gcd3Step
          dsimp only at he he2 he_ge he2_ge h4 hLj4 hlv4 ⊢
          cases hb : Nat.ble (2 * (q * q2) - 1) N
          · rw [cond_false]
            have hg3 := gcd3Pair_spec C b.fX (2 * (q * q2) - 1) (Or.inr hLj4) 3 (liftQ N PN q pq) hlv4
            refine ⟨hg3.1, hg3.2.1, fun q' hq' hge => ?_⟩
            rcases hjoint_ok (q, pq) ((q2, pq2) :: t) hsuf q' hq' hge with hs | hj
            · exact hg3.2.2 q' (hRinfo q' hq').1 (hRinfo q' hq').2.1 (Or.inl hs)
            · exact hg3.2.2 q' (hRinfo q' hq').1 (hRinfo q' hq').2.1 (Or.inr ⟨by omega, hj⟩)
          · rw [cond_true]
            have hsub : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
            have hNq : (8 : ℚ) ≤ N := by exact_mod_cast hN8
            refine ⟨by omega, ?_, fun q' hq' _ => ?_⟩
            · rw [Nat.cast_succ, hsub, le_div_iff₀ (by linarith)]; linarith
            · rw [Nat.cast_succ, hsub]
              exact (β_sharp_le_B (C.hP q' (hRinfo q' hq').1).1.two_le).trans (B_anti (by omega) (hRinfo q' hq').2.2)
      obtain ⟨hR1le, hsp0⟩ := list_prod_bound_suffix hinj hβ0 (gcd3Step N PN F) SOQ hSOQ_sort hne1 hstep_ok
      have hstep_pos_sub : ∀ (e : ℕ × ℕ) (r : List (ℕ × ℕ)), (e :: r).Sublist SOQ → 0 < (gcd3Step N PN F (e :: r)).2 := by
        intro e r hs
        have he : e ∈ SOQ := hs.subset List.mem_cons_self
        have hlv4 := (hlq_ok e he).1
        cases r with
        | nil => exact (gcd3Pair_spec C b.fX 0 (Or.inl rfl) 3 _ hlv4).1
        | cons e2 t =>
          have he2 : e2 ∈ SOQ := hs.subset (List.mem_cons_of_mem _ List.mem_cons_self)
          have he_ge := hge2 e he; have he2_ge := hge2 e2 he2
          have h4 : 4 ≤ e.1 * e2.1 := by nlinarith
          rcases e with ⟨q, pq⟩; rcases e2 with ⟨q2, pq2⟩
          unfold gcd3Step
          dsimp only at h4 hlv4 ⊢
          cases Nat.ble (2 * (q * q2) - 1) N
          · rw [cond_false]; exact (gcd3Pair_spec C b.fX (2 * (q * q2) - 1) (Or.inr (by omega)) 3 _ hlv4).1
          · rw [cond_true]; omega
      have hlt := lowGcd3Loop_lt N PN F SOQ _ _ hden_pos hstep_pos_sub hgcd.2
      have hRle : ∏ q ∈ R, β_sharp q ≤ (((mPair N).1 : ℚ) / ((mPair N).2 : ℚ)) * stepProd (gcd3Step N PN F) SOQ := by
        rw [← hsplitR, hR1eq]
        exact mul_le_mul hR0le hR1le (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      exact contra_from_bound C b hmd (hpath.trans hRle) hsp0 hlt

-- Section 8. Search soundness.

theorem win_cl {P : Finset ℕ} {X : List ℕ} {N PN fu : ℕ} {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ}
    {l : List ℕ} (hN : 1 ≤ N) (w : Win P X N PN fu F OQ S Pi l) : ∀ p ∈ P, p < N → p ∈ X := fun p hp hpN => by
  rcases w.cov p hp (by omega) with h | h
  · exact h
  · have := (w.lb p h).1; omega

theorem win_of_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (hN : 1 ≤ N) (i : Inv P X N PN fu F OQ S Pi) :
    Win P X N PN fu F OQ S Pi (genZ N OQ S 7 1 (2 * PN) []) := by
  have hbnd : ∀ v ∈ genZ N OQ S 7 1 (2 * PN) [], N ≤ v ∧ v + 1 < 2 * N := fun v hv => by
    rcases genZ_bounds N OQ S _ _ _ _ v hv with h | h
    · exact absurd h List.not_mem_nil
    · exact h
  refine ⟨i.base, fun p hp hp2 => ?_, fun x hx => ?_, fun v hv hvX => i.fge v hvX (hbnd v hv).1, hbnd⟩
  · by_cases hpN : p < N
    · exact Or.inl (i.cl p hp hpN)
    · by_cases hpX : p ∈ X
      · exact Or.inl hpX
      · exact Or.inr (cand_mem C i.base i.cl hp hpN hp2 hpX)
  · by_cases hxN : N ≤ x
    · exact Or.inl (i.fge x hx hxN)
    · right; omega

theorem tele_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {l : List ℕ} (w : Win P X N PN fu F OQ S Pi l)
    (hup : upOkA Pi S = false) (hle : advN N ≤ ngap Pi S) :
    Inv P X (ngap Pi S) (pow2Of (ngap Pi S)) (fuOf (ngap Pi S)) (keepGe (ngap Pi S) F) OQ S Pi := by
  have b := w.base
  obtain ⟨hng_ge1, hng_le_cap⟩ := ngap_bounds Pi S
  have hng_lt : ngap Pi S < 2 ^ 128 := by unfold NGAP_CAP at hng_le_cap; omega
  obtain ⟨hpn, hpn1, hpn2⟩ := pow2Of_spec hng_ge1 hng_lt
  have hfu := fuOf_spec hng_le_cap
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.oq_nd, b.op,
    fun x hx => b.fX x ((mem_keepGe _ F x).mp hx).1, hpn, hpn1, hpn2, hfu⟩,
    fun p hp hplt => ?_, fun x hx hxng => ?_⟩
  · by_contra hpX
    have := ngap_le C b hup hp hpX; omega
  · rcases w.xb x hx with h | h
    · exact (mem_keepGe _ F x).mpr ⟨h, hxng⟩
    · rw [advN_eq] at hle; omega

theorem adv_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu ng : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {l : List ℕ} (hN : 1 ≤ N) (w : Win P X N PN fu F OQ S Pi l)
    (hng : ∀ q ∈ P, q ∉ X → ng ≤ q) (hall : ∀ v ∈ l, dead fu ng F v = true) :
    Inv P X (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi := by
  have b := w.base
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1; have hp2 := b.pn2; have hf := b.hfu
  rw [advN_eq]
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.oq_nd, b.op,
    fun x hx => b.fX x ((mem_keepGe _ F x).mp hx).1, ?_, ?_, ?_, ?_⟩,
    fun p hp hpN => ?_, fun x hx hxN => ?_⟩
  · rw [advP_eq]; cases Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]; exact ⟨kp, hkp⟩
    · rw [cond_true]; exact ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩
  · rw [advP_eq]; cases hb : Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]; omega
    · rw [cond_true]; exact Nat.le_of_ble_eq_true hb
  · rw [advP_eq]; cases hb : Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]; exact ble_false.mp hb
    · rw [cond_true]; omega
  · rw [advFu_eq]; cases hb : Nat.ble (2 * (2 * N - 1)) (256 ^ fu)
    · rw [cond_false, pow_succ]; omega
    · rw [cond_true]; exact Nat.le_of_ble_eq_true hb
  · rcases w.cov p hp (by omega) with h | h
    · exact h
    · exact live_of_mem C hf hng b.fX hp (by omega) (hall p h)
  · rcases w.xb x hx with h | h
    · exact (mem_keepGe _ F x).mpr ⟨h, hxN⟩
    · omega

theorem incl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu ng : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ}
    (w : Win P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hng : ∀ q ∈ P, q ∉ X → ng ≤ q) (hpre : ∀ v ∈ pre, dead fu ng F v = true)
    (hy : dead fu ng F y = false) (hyP : y ∈ P) :
    Win P (y :: X) N PN fu F (consO y PN (keepO (y + 1) OQ)) ((y + 1) * S) (y * Pi)
      (keepR y (Nat.gcd (y + 1) Pi) ((y + 1) * S) r) := by
  have b := w.base
  have hyl : y ∈ pre ++ y :: r := List.mem_append.mpr (Or.inr List.mem_cons_self)
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  obtain ⟨hyN, hy2⟩ := w.lb y hyl
  have hyX : y ∉ X := fun hm => by
    have hF := w.lX y hyl hm
    rw [dead_eq, (memB_iff y F).mpr hF, Bool.or_true, Bool.or_true, Bool.or_true] at hy
    exact absurd hy (by simp)
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1; have hp2 := b.pn2
  have hXP' : ∀ x ∈ y :: X, x ∈ P := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hyP
    · exact b.xP x hx
  have hnd' : (y :: X).Nodup := List.nodup_cons.mpr ⟨hyX, b.nd⟩
  have hS' : (y + 1) * S = succProd (y :: X) := by rw [succProd_cons, b.hS]
  refine ⟨⟨hXP', hnd', hS', by rw [List.prod_cons, b.hPi], fun e he => ?_, ?_, fun c hc => ?_,
    fun x hx => List.mem_cons_of_mem _ (b.fX x hx), b.pn, b.pn1, b.pn2, b.hfu⟩, fun p hp hpb => ?_,
    fun x hx => ?_, fun v hv hvX => ?_, fun v hv => w.lb v (hrl v ((mem_keepR _ _ _ r v).mp hv).1)⟩
  · rw [consO_eq] at he
    cases hcl : isClosed y
    · rw [hcl, cond_false] at he
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨List.mem_cons_self, ?_⟩
        cases hb : Nat.ble (2 * PN) y
        · rw [cond_false]; exact ⟨kp, hkp, by omega, by have := ble_false.mp hb; omega⟩
        · rw [cond_true]; have := Nat.le_of_ble_eq_true hb
          exact ⟨kp + 1, by rw [hkp, pow_succ]; ring, this, by omega⟩
      · have h1 := ((mem_keepO _ OQ e).mp he).1
        exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
    · rw [hcl, cond_true] at he
      have h1 := ((mem_keepO _ OQ e).mp he).1
      exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
  · rw [consO_eq]
    cases isClosed y
    · rw [cond_false, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, nodup_keepO (y + 1) b.oq_nd⟩
      obtain ⟨e, he, hey⟩ := List.mem_map.mp hm
      dsimp only at hey
      exact hyX (hey ▸ (b.oq e ((mem_keepO _ OQ e).mp he).1).1)
    · rw [cond_true]; exact nodup_keepO (y + 1) b.oq_nd
  · obtain ⟨hcm, hcc, hcd⟩ := mem_opens_iff.mp hc
    rw [consO_eq]
    rcases List.mem_cons.mp hcm with rfl | hcX
    · rw [hcc, cond_false]; exact ⟨_, List.mem_cons_self, rfl⟩
    · have hop : c ∈ opens X :=
        mem_opens_iff.mpr ⟨hcX, hcc, fun x hx => hcd x (List.mem_cons_of_mem _ hx)⟩
      obtain ⟨e, he, hec⟩ := b.op c hop
      have hk : e ∈ keepO (y + 1) OQ :=
        (mem_keepO _ OQ e).mpr ⟨he, by rw [hec]; exact hcd y List.mem_cons_self⟩
      cases isClosed y
      · rw [cond_false]; exact ⟨e, List.mem_cons_of_mem _ hk, hec⟩
      · rw [cond_true]; exact ⟨e, hk, hec⟩
  · rcases w.cov p hp hpb with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ (live_of_mem C b.hfu hng b.fX hp hpb (hpre p h)))
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl List.mem_cons_self
        · by_cases hpy : p = y
          · exact Or.inl (hpy ▸ List.mem_cons_self)
          · by_cases hpX : p ∈ X
            · exact Or.inl (List.mem_cons_of_mem _ hpX)
            · right
              refine (mem_keepR _ _ _ r p).mpr ⟨h, hpy, ?_, fun hd => ?_⟩
              · by_contra hg
                obtain ⟨c, hc, hcg⟩ := Nat.exists_prime_and_dvd hg
                have hcp : c ∣ p + 1 := hcg.trans (Nat.gcd_dvd_left _ _)
                have hcy : c ∣ y + 1 := (hcg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_left _ _)
                have hcPi : c ∣ X.prod := by
                  rw [← b.hPi]; exact (hcg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_right _ _)
                obtain ⟨x, hx, hcx⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hc)).mp hcPi
                have hxP := b.xP x hx
                have hcx' : c = x := (Nat.prime_dvd_prime_iff_eq hc (C.hP x hxP).1).mp hcx
                have hcP : c ∈ P := hcx' ▸ hxP
                exact hpy (C.s3 c hc (C.hP c hcP).2 (fun hz => C.hz (hz ▸ hcP)) p hp y hyP hcp hcy)
              · have h4 := prod_mul_dvd hXP' hnd' (T := {p}) (Finset.singleton_subset_iff.mpr hp)
                  (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact fun hm => (List.mem_cons.mp hm).elim hpy hpX)
                rw [Finset.prod_singleton, ← hS'] at h4
                exact C.led (hd.trans h4)
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr hy2
    · exact w.xb x hx
  · obtain ⟨hvr, hvy, -, -⟩ := (mem_keepR _ _ _ r v).mp hv
    rcases List.mem_cons.mp hvX with h | h
    · exact absurd h hvy
    · exact w.lX v (hrl v hvr) h

theorem excl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu ng : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ}
    (w : Win P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hng : ∀ q ∈ P, q ∉ X → ng ≤ q) (hpre : ∀ v ∈ pre, dead fu ng F v = true) (hyP : y ∉ P) :
    Win P X N PN fu F OQ S Pi r := by
  have b := w.base
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  refine ⟨b, fun p hp hpb => ?_, w.xb, fun v hv hvX => w.lX v (hrl v hv) hvX, fun v hv => w.lb v (hrl v hv)⟩
  rcases w.cov p hp hpb with h | h
  · exact Or.inl h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl (live_of_mem C b.hfu hng b.fX hp hpb (hpre p h))
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd hp hyP
      · exact Or.inr h

theorem boundary_step_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List Hole)
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False)
    {X : List ℕ} {N PN fu ng : ℕ} {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ}
    (hi : Inv P X N PN fu F OQ S Pi)
    (hrec_contra : search holes f N PN fu F OQ S Pi (genZ N OQ S 7 1 (Nat.mul 2 PN) []) = true → False)
    (h : (mustKill N Pi || (lowOkBoundary OQ F S Pi N PN ng ||
      (isHole holes Pi N S PN fu F OQ || search holes f N PN fu F OQ S Pi (genZ N OQ S 7 1 (Nat.mul 2 PN) [])))) = true) :
    False := by
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with hm | hlb | hh' | hrec
  · exact C.hmust_kill N Pi X hi.base.hPi hi.cl hm
  · exact lowOkBoundary_sound C hi.base hi.cl hlb
  · exact hh _ _ _ _ _ _ _ (isHole_mem _ _ _ _ _ _ _ _ hh') X hi
  · exact hrec_contra hrec

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List Hole)
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False) :
    ∀ (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (l X : List ℕ), 8 ≤ N →
      Win P X N PN fu F OQ S Pi l → search holes f N PN fu F OQ S Pi l = true → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by simp [search] at h
  | f + 1, N, PN, fu, F, OQ, S, Pi, l, X, hN, w, h => by
    unfold search at h
    cases hup : upOkA Pi S
    · rw [hup, Bool.false_or] at h
      have hng_le : ∀ q ∈ P, q ∉ X → ngap Pi S ≤ q := fun q hqP hqX => ngap_le C w.base hup hqP hqX
      cases hng : ngap Pi S with
      | zero => rw [hng] at h; simp at h
      | succ ng0 =>
        rw [hng] at h
        dsimp only at h
        cases htele : Nat.ble (advN N) (ng0 + 1)
        · rw [htele, cond_false, Bool.or_eq_true] at h
          rcases h with hlow | hfl
          · have hcl_max : ∀ p ∈ P, p < maxNat N (ng0 + 1) → p ∈ X := fun p hp hlt => by
              rw [maxNat_eq] at hlt
              rcases lt_max_iff.mp hlt with h1 | h2
              · exact win_cl (by omega) w p hp h1
              · by_contra hpX; have := hng_le p hp hpX; omega
            exact lowOkFast_sound C w.base hcl_max hlow
          · cases hfl_eq : firstLive fu (ng0 + 1) F l with
            | none =>
              rw [hfl_eq] at hfl; dsimp only at hfl
              have hi := adv_inv C (by omega) w (hng ▸ hng_le) (firstLive_none fu (ng0 + 1) F l hfl_eq)
              have hN' : 8 ≤ advN N := by rw [advN_eq]; omega
              cases hn2 : advN N with
              | zero => rw [hn2] at hfl; simp at hfl
              | succ n20 =>
                rw [hn2] at hfl hi hN'; dsimp only at hfl
                cases hpn2 : advP PN (n20 + 1) with
                | zero => rw [hpn2] at hfl; simp at hfl
                | succ pn0 =>
                  cases hfu2 : advFu fu (n20 + 1) with
                  | zero => rw [hpn2, hfu2] at hfl; simp at hfl
                  | succ fu0 =>
                    rw [hpn2, hfu2] at hfl hi; dsimp only at hfl
                    exact boundary_step_sound C holes hh hi
                      (fun hr => sound C holes hh f _ _ _ _ _ _ _ _ X hN' (win_of_inv C (by omega) hi) hr) hfl
            | some yr =>
              rcases yr with ⟨y, r⟩
              rw [hfl_eq] at hfl; dsimp only at hfl
              obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu (ng0 + 1) F l y r hfl_eq
              subst hl
              rw [Bool.and_eq_true, Bool.or_eq_true] at hfl
              by_cases hyP : y ∈ P
              · exact sound C holes hh f _ _ _ _ _ _ _ _ (y :: X) hN
                  (incl_win C w (hng ▸ hng_le) hpre hy hyP) hfl.1
              · rcases hfl.2 with hmust | hexcl
                · exact absurd (C.hmust y hmust) hyP
                · exact sound C holes hh f _ _ _ _ _ _ _ _ X hN
                    (excl_win C w (hng ▸ hng_le) hpre hyP) hexcl
        · rw [htele, cond_true] at h
          have hle_tele : advN N ≤ ngap Pi S := hng.symm ▸ Nat.le_of_ble_eq_true htele
          have hi := tele_inv C w hup hle_tele
          have hN' : 8 ≤ ng0 + 1 := by rw [advN_eq] at hle_tele; omega
          rw [hng] at hi
          cases hpn2 : pow2Of (ng0 + 1) with
          | zero => rw [hpn2] at h; simp at h
          | succ pn0 =>
            cases hfu2 : fuOf (ng0 + 1) with
            | zero => rw [hpn2, hfu2] at h; simp at h
            | succ fu0 =>
              rw [hpn2, hfu2] at h hi; dsimp only at h
              exact boundary_step_sound C holes hh hi
                (fun hr => sound C holes hh f _ _ _ _ _ _ _ _ X hN' (win_of_inv C (by omega) hi) hr) h
    · exact up_kill C w.base hup

theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List Hole)
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False)
    (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (hN : 8 ≤ N)
    (h : search holes f N PN fu F OQ S Pi (genZ N OQ S 7 1 (2 * PN) []) = true) :
    ∀ X, Inv P X N PN fu F OQ S Pi → False :=
  fun X i => sound C holes hh f N PN fu F OQ S Pi _ X hN (win_of_inv C (by omega) i) h

def mkOQ (X : List ℕ) : List (ℕ × ℕ) := (opens X).map (fun c => (c, 2 ^ Nat.log2 c))

theorem inv_root {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N fu : ℕ} (hXP : ∀ x ∈ X, x ∈ P)
    (hn : X.Nodup) (hoq_nd : ((mkOQ X).map Prod.fst).Nodup)
    (hcl : ∀ p ∈ P, p < N → p ∈ X) (hN : 1 ≤ N) (hfu : 2 * N ≤ 256 ^ fu) :
    Inv P X N (2 ^ Nat.log2 N) fu (keepGe N X) (mkOQ X) (succProd X) X.prod := by
  have hN0 : N ≠ 0 := by omega
  refine ⟨⟨hXP, hn, rfl, rfl, fun e he => ?_, hoq_nd, fun c hc => ⟨(c, 2 ^ Nat.log2 c), ?_, rfl⟩,
    fun x hx => ((mem_keepGe N X x).mp hx).1, ⟨_, rfl⟩, Nat.log2_self_le hN0, ?_, hfu⟩, hcl,
    fun x hx hxN => (mem_keepGe N X x).mpr ⟨hx, hxN⟩⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    have hcX := (mem_opens_iff.mp hc).1
    have hc0 : c ≠ 0 := (C.hP c (hXP c hcX)).1.ne_zero
    refine ⟨hcX, Nat.log2 c, rfl, Nat.log2_self_le hc0, ?_⟩
    have h1 : c < 2 ^ (Nat.log2 c + 1) := Nat.lt_log2_self
    rw [pow_succ] at h1; omega
  · exact List.mem_map.mpr ⟨c, hc, rfl⟩
  · have h1 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    rw [pow_succ] at h1; omega

def x0 : List ℕ := [5, 7, 11, 23, 137, 547]

set_option maxHeartbeats 0 in
private theorem d0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 801610 524288 3 [] [(524287, 262144), (131071, 65536), (9343, 8192), (8191, 4096), (283, 256), (31, 16), (43, 32), (13, 8)] 124658766807168555880386657414839764254720 62357961141080334608991721589231176260335 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 185455 131072 3 [] [(9343, 8192), (8191, 4096), (283, 256), (31, 16), (43, 32), (13, 8)] 1814023807050668341695369707520 907436418313649544492997679855 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 14195005 8388608 4 [] [(524287, 262144), (210943, 131072), (131071, 65536), (9343, 8192), (7873, 4096), (43, 32)] 16454623234494960060768680058950563739719434240 8231074113710520390406399116217199036443349155 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 595377 524288 3 [] [(524287, 262144), (131071, 65536), (9343, 8192), (7873, 4096), (103, 64), (43, 32)] 78004699040953807933710748155674319912960 39020370970880855920350042979464590133085 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 148845 131072 3 [] [(131071, 65536), (9343, 8192), (7873, 4096), (103, 64), (43, 32)] 148782156068713775508328911124561920 74425593178699559440440146292897955 → False := by
  refine chunk_sound C [(8231074113710520390406399116217199036443349155, 14195005, 16454623234494960060768680058950563739719434240, 8388608, 4, [], [(524287, 262144), (210943, 131072), (131071, 65536), (9343, 8192), (7873, 4096), (43, 32)]), (39020370970880855920350042979464590133085, 595377, 78004699040953807933710748155674319912960, 524288, 3, [], [(524287, 262144), (131071, 65536), (9343, 8192), (7873, 4096), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d2 C
  · exact d3 C

set_option maxHeartbeats 0 in
private theorem d5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 21018 16384 2 [] [(10663, 8192), (9343, 8192), (127, 64), (103, 64)] 1537324850957601315201440808960 769050483600826054224501659755 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 370513 262144 3 [] [(253951, 131072), (79103, 65536), (8191, 4096), (9343, 8192), (127, 64), (43, 32)] 23723870082337329381413997224511185879040 11867390909318401601152790804057769088355 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 301353 262144 3 [] [(79103, 65536), (8191, 4096), (9343, 8192), (127, 64), (31, 16), (43, 32)] 93418717247107049290472204292587520 46731026494553680045177183015848605 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 870904 524288 3 [] [(131071, 65536), (95231, 65536), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (43, 32)] 14741045488054262916606755556977824235520 7373901363118257699719205218738847144035 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 455701 262144 3 [] [(262111, 131072), (95231, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)] 29478492088049918835431136417774745681920 14746058702445923537098981461107781002435 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 113926 65536 3 [] [(95231, 65536), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (43, 32)] 112465251831468680699209255653212160 56258831954576204497708915158493085 → False := by
  refine chunk_sound C [(7373901363118257699719205218738847144035, 870904, 14741045488054262916606755556977824235520, 524288, 3, [], [(131071, 65536), (95231, 65536), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (14746058702445923537098981461107781002435, 455701, 29478492088049918835431136417774745681920, 262144, 3, [], [(262111, 131072), (95231, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d8 C
  · exact d9 C

set_option maxHeartbeats 0 in
private theorem d11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 193396280 134217728 4 [] [(1048573, 524288), (786431, 524288), (66047, 65536), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (31, 16)] 33722930333977536367483793780386849459667166465884160 16869175114830629696600605125837678677206115881896745 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 483351 262144 3 [] [(66047, 65536), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (31, 16)] 78000094012147633388161257953034240 39018041122154493583603876043231645 → False := by
  refine chunk_sound C [(16869175114830629696600605125837678677206115881896745, 193396280, 33722930333977536367483793780386849459667166465884160, 134217728, 4, [], [(1048573, 524288), (786431, 524288), (66047, 65536), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (31, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d11 C

set_option maxHeartbeats 0 in
private theorem d13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2870810 2097152 3 [] [(786431, 524288), (524287, 262144), (63487, 32768), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (43, 32)] 30914213027363973584087690629827158051169239040 15464179621689968821858919335520457046632510365 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 10570091 8388608 4 [] [(2096893, 1048576), (524287, 262144), (63487, 32768), (9343, 8192), (127, 64), (103, 64), (43, 32)] 86421219662510558989869872830376725372478274813296640 43230375948746161909312765307475301521419767704247465 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1501256 1048576 3 [] [(1048447, 524288), (524287, 262144), (63487, 32768), (9343, 8192), (127, 64), (103, 64), (43, 32)] 41213919092958708923708052400539428970886594560 20616395757316258821653162706669010541510591005 → False := by
  refine chunk_sound C [(43230375948746161909312765307475301521419767704247465, 10570091, 86421219662510558989869872830376725372478274813296640, 8388608, 4, [], [(2096893, 1048576), (524287, 262144), (63487, 32768), (9343, 8192), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d14 C

set_option maxHeartbeats 0 in
private theorem d16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 617322 524288 3 [] [(524287, 262144), (63487, 32768), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (43, 32)] 39309454634811367777618014818607531294720 19663746243077865473078908811479274146915 → False := by
  refine chunk_sound C [(15464179621689968821858919335520457046632510365, 2870810, 30914213027363973584087690629827158051169239040, 2097152, 3, [], [(786431, 524288), (524287, 262144), (63487, 32768), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (20616395757316258821653162706669010541510591005, 1501256, 41213919092958708923708052400539428970886594560, 1048576, 3, [], [(1048447, 524288), (524287, 262144), (63487, 32768), (9343, 8192), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d13 C
  · exact d15 C

set_option maxHeartbeats 0 in
private theorem d17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 567013 524288 3 [] [(63487, 32768), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (43, 32)] 74976834554312453799472837102141440 37505691049135045257805188401542045 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1659873 1048576 3 [] [(1048573, 524288), (338581, 262144), (131071, 65536), (196583, 131072), (9343, 8192), (103, 64)] 5664041377882325893332902369087085253173513620704890716160 2833317740963218585272119718475172422950477867389191616405 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 549011 524288 3 [] [(210943, 131072), (131071, 65536), (196583, 131072), (9343, 8192), (127, 64), (31, 16), (43, 32)] 6418901713570686016847675499882400983872962560 3210924218304490939989710569962765380826810965 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3051493 2097152 3 [] [(507901, 262144), (131071, 65536), (196583, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)] 3924868487840983908706718855688520697469608090664960 1963332848619878061116902096850911007495361888565505 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 128506037 67108864 4 [] [(33554167, 16777216), (8126431, 4194304), (3145721, 2097152), (196583, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)] 14576001858129279923215820638787037681089078954583252711079314128812780982108160 7291333405067272435381310196578007272464825779722510512210019848961088094729045 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1587098292 1073741824 4 [] [(306151423, 268435456), (260045791, 134217728), (33554167, 16777216), (3145327, 2097152), (524287, 262144), (127, 64), (103, 64), (43, 32)] 1160299568557553738997846082521972568746218779982582023248018935679341369777665605739809047838720 580415056608032873941383033938263275801445479451312366057399543537377549942104267791516968496595 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1033336089 536870912 4 [] [(647937361, 536870912), (260045791, 134217728), (33554167, 16777216), (524287, 262144), (9343, 8192), (127, 64), (43, 32)] 2455652277419815348693269231343902595173911860611736374258850616713512738817792267074948940431360 1228387561874159349384521370328994825041214144351904784221425731417269991164250580862636731087165 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 516668045 268435456 4 [] [(260045791, 134217728), (33554167, 16777216), (3145327, 2097152), (524287, 262144), (9343, 8192), (127, 64), (103, 64), (43, 32)] 3789953198315202803034638449115861596470048690619783049736913638132682243469380713185280 1895843079612381465041836614093618881534466947263911185731772814713905641203256036446765 → False := by
  refine chunk_sound C [(1228387561874159349384521370328994825041214144351904784221425731417269991164250580862636731087165, 1033336089, 2455652277419815348693269231343902595173911860611736374258850616713512738817792267074948940431360, 536870912, 4, [], [(647937361, 536870912), (260045791, 134217728), (33554167, 16777216), (524287, 262144), (9343, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d23 C

set_option maxHeartbeats 0 in
private theorem d25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 516668045 268435456 4 [] [(306151423, 268435456), (33554167, 16777216), (8126431, 4194304), (3145327, 2097152), (524287, 262144), (127, 64), (103, 64), (43, 32)] 4461904803895283716022776798180116557110905989905739460102545845769122731190611251036160 2231972509057194753601618700832051828139165995773845714954869404278793152787865225596045 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 258334023 134217728 4 [] [(33554167, 16777216), (8126431, 4194304), (3145327, 2097152), (524287, 262144), (9343, 8192), (127, 64), (103, 64), (43, 32)] 14574176221683305696539163568222098346702140408485375720815023371470984016035840 7290420169163135830342420785782373541798517120640153663289911947522756256428915 → False := by
  refine chunk_sound C [(580415056608032873941383033938263275801445479451312366057399543537377549942104267791516968496595, 1587098292, 1160299568557553738997846082521972568746218779982582023248018935679341369777665605739809047838720, 1073741824, 4, [], [(306151423, 268435456), (260045791, 134217728), (33554167, 16777216), (3145327, 2097152), (524287, 262144), (127, 64), (103, 64), (43, 32)]), (1895843079612381465041836614093618881534466947263911185731772814713905641203256036446765, 516668045, 3789953198315202803034638449115861596470048690619783049736913638132682243469380713185280, 268435456, 4, [], [(260045791, 134217728), (33554167, 16777216), (3145327, 2097152), (524287, 262144), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (2231972509057194753601618700832051828139165995773845714954869404278793152787865225596045, 516668045, 4461904803895283716022776798180116557110905989905739460102545845769122731190611251036160, 268435456, 4, [], [(306151423, 268435456), (33554167, 16777216), (8126431, 4194304), (3145327, 2097152), (524287, 262144), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d22 C
  · exact d24 C
  · exact d25 C

set_option maxHeartbeats 0 in
private theorem d27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 129167012 67108864 4 [] [(33554167, 16777216), (8126431, 4194304), (3145327, 2097152), (524287, 262144), (9343, 8192), (127, 64), (103, 64), (43, 32)] 14574176221683305696539163568222098346702140408485375720815023371470984016035840 7290420169163135830342420785782373541798517120640153663289911947522756256428915 → False := by
  refine chunk_sound C [(7290420169163135830342420785782373541798517120640153663289911947522756256428915, 258334023, 14574176221683305696539163568222098346702140408485375720815023371470984016035840, 134217728, 4, [], [(33554167, 16777216), (8126431, 4194304), (3145327, 2097152), (524287, 262144), (9343, 8192), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d26 C

set_option maxHeartbeats 0 in
private theorem d28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 274377205 268435456 4 [] [(54001663, 33554432), (65011447, 33554432), (3145327, 2097152), (4194271, 2097152), (524287, 262144), (9343, 8192), (127, 64), (43, 32)] 1524875979573856129150145563813680725171602790557118537440625101205450049682350129807360 762786615333242777208443159498005953008879828083831566793163400190726571908821655522445 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 26635080 16777216 4 [] [(8126431, 4194304), (3145327, 2097152), (4194271, 2097152), (524287, 262144), (9343, 8192), (127, 64), (103, 64), (43, 32)] 434347715660340786770190921384851454123438268786321142601867624060026880 217273168163081975193793986475133581525016464293098191449363411331974245 → False := by
  refine chunk_sound C [(7290420169163135830342420785782373541798517120640153663289911947522756256428915, 129167012, 14574176221683305696539163568222098346702140408485375720815023371470984016035840, 67108864, 4, [], [(33554167, 16777216), (8126431, 4194304), (3145327, 2097152), (524287, 262144), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (762786615333242777208443159498005953008879828083831566793163400190726571908821655522445, 274377205, 1524875979573856129150145563813680725171602790557118537440625101205450049682350129807360, 268435456, 4, [], [(54001663, 33554432), (65011447, 33554432), (3145327, 2097152), (4194271, 2097152), (524287, 262144), (9343, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d27 C
  · exact d28 C

set_option maxHeartbeats 0 in
private theorem d30 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1106265692 1073741824 4 [] [(33554167, 16777216), (7698631, 4194304), (3145327, 2097152), (524287, 262144), (253951, 131072), (127, 64), (43, 32)] 13806947432020620009022249112470125811557666712434015944056334318475119784099840 6906630317459726362124394002295539112123127564731802538773451482756583366201915 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 12453321 8388608 4 [] [(3145327, 2097152), (4194271, 2097152), (524287, 262144), (253951, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)] 53448760250543016513297708192826993952996624937773569335455907840 26736604071711428447961225103016758713021308406248473831792014395 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d32 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 6226661 4194304 3 [] [(3145327, 2097152), (4194271, 2097152), (524287, 262144), (253951, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)] 53448760250543016513297708192826993952996624937773569335455907840 26736604071711428447961225103016758713021308406248473831792014395 → False := by
  refine chunk_sound C [(217273168163081975193793986475133581525016464293098191449363411331974245, 26635080, 434347715660340786770190921384851454123438268786321142601867624060026880, 16777216, 4, [], [(8126431, 4194304), (3145327, 2097152), (4194271, 2097152), (524287, 262144), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (6906630317459726362124394002295539112123127564731802538773451482756583366201915, 1106265692, 13806947432020620009022249112470125811557666712434015944056334318475119784099840, 1073741824, 4, [], [(33554167, 16777216), (7698631, 4194304), (3145327, 2097152), (524287, 262144), (253951, 131072), (127, 64), (43, 32)]), (26736604071711428447961225103016758713021308406248473831792014395, 12453321, 53448760250543016513297708192826993952996624937773569335455907840, 8388608, 4, [], [(3145327, 2097152), (4194271, 2097152), (524287, 262144), (253951, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d29 C
  · exact d30 C
  · exact d31 C

set_option maxHeartbeats 0 in
private theorem d33 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 5579169 4194304 3 [] [(4194271, 2097152), (524287, 262144), (253951, 131072), (196583, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)] 16993064078068492860934601476484167613996576807815772897280 8500421123689660390783287430215287222289227290596009200885 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d34 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 11158337 8388608 4 [] [(8126431, 4194304), (3145327, 2097152), (524287, 262144), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)] 103557355283668008839243358891567226475402231611664942712792023040 51802367601683814706725909335647024602133830716493567404052673595 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d35 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 5579169 4194304 3 [] [(3145327, 2097152), (524287, 262144), (253951, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)] 12743274697144824301642265497523049042359824288404178206720 6374553306572567306204397642168748445920949887655917758245 → False := by
  refine chunk_sound C [(51802367601683814706725909335647024602133830716493567404052673595, 11158337, 103557355283668008839243358891567226475402231611664942712792023040, 8388608, 4, [], [(8126431, 4194304), (3145327, 2097152), (524287, 262144), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d34 C

set_option maxHeartbeats 0 in
private theorem d36 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2789585 2097152 3 [] [(524287, 262144), (253951, 131072), (131071, 65536), (196583, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)] 4051493102514212922036196383182628025554035791626240 2026674271569400353668918253068360919523136986283435 → False := by
  refine chunk_sound C [(7291333405067272435381310196578007272464825779722510512210019848961088094729045, 128506037, 14576001858129279923215820638787037681089078954583252711079314128812780982108160, 67108864, 4, [], [(33554167, 16777216), (8126431, 4194304), (3145721, 2097152), (196583, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (26736604071711428447961225103016758713021308406248473831792014395, 6226661, 53448760250543016513297708192826993952996624937773569335455907840, 4194304, 3, [], [(3145327, 2097152), (4194271, 2097152), (524287, 262144), (253951, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (8500421123689660390783287430215287222289227290596009200885, 5579169, 16993064078068492860934601476484167613996576807815772897280, 4194304, 3, [], [(4194271, 2097152), (524287, 262144), (253951, 131072), (196583, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (6374553306572567306204397642168748445920949887655917758245, 5579169, 12743274697144824301642265497523049042359824288404178206720, 4194304, 3, [], [(3145327, 2097152), (524287, 262144), (253951, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d21 C
  · exact d32 C
  · exact d33 C
  · exact d35 C

set_option maxHeartbeats 0 in
private theorem d37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 414969 262144 3 [] [(253951, 131072), (131071, 65536), (196583, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)] 7727609829929757923195259825101142932041236480 3865581774046276855365321385173313317940626005 → False := by
  refine chunk_sound C [(1963332848619878061116902096850911007495361888565505, 3051493, 3924868487840983908706718855688520697469608090664960, 2097152, 3, [], [(507901, 262144), (131071, 65536), (196583, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (2026674271569400353668918253068360919523136986283435, 2789585, 4051493102514212922036196383182628025554035791626240, 2097152, 3, [], [(524287, 262144), (253951, 131072), (131071, 65536), (196583, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d20 C
  · exact d36 C

set_option maxHeartbeats 0 in
private theorem d38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 207485 131072 3 [] [(131071, 65536), (196583, 131072), (9343, 8192), (127, 64), (103, 64), (31, 16), (43, 32)] 30429411187664432346251495657057801994240 15221762363787804951999879445929779043755 → False := by
  refine chunk_sound C [(2833317740963218585272119718475172422950477867389191616405, 1659873, 5664041377882325893332902369087085253173513620704890716160, 1048576, 3, [], [(1048573, 524288), (338581, 262144), (131071, 65536), (196583, 131072), (9343, 8192), (103, 64)]), (3210924218304490939989710569962765380826810965, 549011, 6418901713570686016847675499882400983872962560, 524288, 3, [], [(210943, 131072), (131071, 65536), (196583, 131072), (9343, 8192), (127, 64), (31, 16), (43, 32)]), (3865581774046276855365321385173313317940626005, 414969, 7727609829929757923195259825101142932041236480, 262144, 3, [], [(253951, 131072), (131071, 65536), (196583, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d18 C
  · exact d19 C
  · exact d37 C

set_option maxHeartbeats 0 in
private theorem d39 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 207485 131072 3 [] [(196583, 131072), (9343, 8192), (127, 64), (103, 64), (31, 16), (43, 32)] 232157983304324587602626767403089920 116133716564211800871282583072760405 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d40 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 745926 524288 3 [] [(253951, 131072), (131071, 65536), (156971, 131072), (8191, 4096), (9343, 8192), (43, 32)] 6170483712935610022788255022106461402394787840 3086656713214357926491862791553899191844961185 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d41 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 414969 262144 3 [] [(131071, 65536), (156971, 131072), (8191, 4096), (9343, 8192), (31, 16), (43, 32)] 24297834681103555092254658447684843601920 12154536557108882920295107290595032867935 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d42 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 207485 131072 3 [] [(156971, 131072), (8191, 4096), (9343, 8192), (31, 16), (43, 32)] 185377767037228050935780780393103360 92732462231224930917556952267053985 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d43 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 4895922 4194304 3 [] [(1048447, 524288), (1048573, 524288), (131071, 65536), (131063, 65536), (9343, 8192), (103, 64), (31, 16)] 11693504780144156683009862955534627619454995862100419543040 5849426996985160298252352205381519137892878643935514968335 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d44 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 497627 262144 3 [] [(131071, 65536), (131063, 65536), (8191, 4096), (9343, 8192), (103, 64), (31, 16)] 20287512452183550853727190548552393687040 10148435219144692473021371124776275826555 → False := by
  refine chunk_sound C [(5849426996985160298252352205381519137892878643935514968335, 4895922, 11693504780144156683009862955534627619454995862100419543040, 4194304, 3, [], [(1048447, 524288), (1048573, 524288), (131071, 65536), (131063, 65536), (9343, 8192), (103, 64), (31, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d43 C

set_option maxHeartbeats 0 in
private theorem d45 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 248814 131072 3 [] [(131071, 65536), (131063, 65536), (8191, 4096), (9343, 8192), (103, 64), (31, 16)] 20287512452183550853727190548552393687040 10148435219144692473021371124776275826555 → False := by
  refine chunk_sound C [(10148435219144692473021371124776275826555, 497627, 20287512452183550853727190548552393687040, 262144, 3, [], [(131071, 65536), (131063, 65536), (8191, 4096), (9343, 8192), (103, 64), (31, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d44 C

set_option maxHeartbeats 0 in
private theorem d46 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 207485 131072 3 [] [(131063, 65536), (8191, 4096), (9343, 8192), (103, 64), (31, 16)] 154781436555355460004632496250552320 77427006882870295282872421243267205 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d47 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2499645 2097152 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (195071, 131072), (9343, 8192), (103, 64), (31, 16), (43, 32)] 4149513096929879363698362424711239993914214076907520 2075706886241245300705582744176296837997290402009795 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d48 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 414969 262144 3 [] [(262111, 131072), (131071, 65536), (195071, 131072), (9343, 8192), (103, 64), (31, 16), (43, 32)] 7914568132266768195530629014418106067493847040 3959104242983795708658774190808272640743124285 → False := by
  refine chunk_sound C [(2075706886241245300705582744176296837997290402009795, 2499645, 4149513096929879363698362424711239993914214076907520, 2097152, 3, [], [(524287, 262144), (262111, 131072), (131071, 65536), (195071, 131072), (9343, 8192), (103, 64), (31, 16), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d47 C

set_option maxHeartbeats 0 in
private theorem d49 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 414969 262144 3 [] [(408703, 262144), (131071, 65536), (195071, 131072), (8191, 4096), (9343, 8192), (43, 32)] 12340967425871220045576510044212922804789575680 6173330312044157847308838576427213863934123805 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d50 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1207384 1048576 3 [] [(1048447, 524288), (210943, 131072), (131071, 65536), (195071, 131072), (9343, 8192), (31, 16), (43, 32)] 6678122640371524600952052027269651865205688280023040 3340590863993996410374107486593223656292397157617635 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d51 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 11807705 8388608 4 [] [(6749383, 4194304), (8126431, 4194304), (4194271, 2097152), (524287, 262144), (195071, 131072), (9343, 8192), (43, 32)] 924873864951157376862229990204278802767473646285811793105207329680261120 462648458219388373598876068536477743623435912378670573829012203242232885 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d52 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 11807705 8388608 4 [] [(7698631, 4194304), (8126431, 4194304), (4194271, 2097152), (524287, 262144), (195071, 131072), (8191, 4096), (43, 32)] 1054950130660317833234503088570208381669699215876979560857276532926709760 527716350153782669323683196877855677751497587490844276946177457592635445 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d53 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 11807705 8388608 4 [] [(8126431, 4194304), (4194271, 2097152), (524287, 262144), (195071, 131072), (8191, 4096), (9343, 8192), (103, 64), (43, 32)] 137030855697521044418606200240537329446283341751752721893613895680 68546778012062491282369969008497183168214918664220207066188450595 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d54 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 5903853 4194304 3 [] [(4194271, 2097152), (524287, 262144), (253951, 131072), (195071, 131072), (8191, 4096), (9343, 8192), (103, 64), (43, 32)] 16862364159020963249136423000959994428832154351596459786240 8435040919200875671296534605227951011731339214498985725245 → False := by
  refine chunk_sound C [(462648458219388373598876068536477743623435912378670573829012203242232885, 11807705, 924873864951157376862229990204278802767473646285811793105207329680261120, 8388608, 4, [], [(6749383, 4194304), (8126431, 4194304), (4194271, 2097152), (524287, 262144), (195071, 131072), (9343, 8192), (43, 32)]), (527716350153782669323683196877855677751497587490844276946177457592635445, 11807705, 1054950130660317833234503088570208381669699215876979560857276532926709760, 8388608, 4, [], [(7698631, 4194304), (8126431, 4194304), (4194271, 2097152), (524287, 262144), (195071, 131072), (8191, 4096), (43, 32)]), (68546778012062491282369969008497183168214918664220207066188450595, 11807705, 137030855697521044418606200240537329446283341751752721893613895680, 8388608, 4, [], [(8126431, 4194304), (4194271, 2097152), (524287, 262144), (195071, 131072), (8191, 4096), (9343, 8192), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d51 C
  · exact d52 C
  · exact d53 C

set_option maxHeartbeats 0 in
private theorem d55 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2951927 2097152 3 [] [(524287, 262144), (253951, 131072), (131071, 65536), (195071, 131072), (8191, 4096), (9343, 8192), (103, 64), (43, 32)] 4020331575782630036663435991027762250238457198673920 2011086293470516252120221751343189558264437184554595 → False := by
  refine chunk_sound C [(8435040919200875671296534605227951011731339214498985725245, 5903853, 16862364159020963249136423000959994428832154351596459786240, 4194304, 3, [], [(4194271, 2097152), (524287, 262144), (253951, 131072), (195071, 131072), (8191, 4096), (9343, 8192), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d54 C

set_option maxHeartbeats 0 in
private theorem d56 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 414969 262144 3 [] [(253951, 131072), (131071, 65536), (195071, 131072), (8191, 4096), (9343, 8192), (103, 64), (43, 32)] 7668173934521923135115501386695408344723619840 3835850008622216938661881281327192088044214685 → False := by
  refine chunk_sound C [(2011086293470516252120221751343189558264437184554595, 2951927, 4020331575782630036663435991027762250238457198673920, 2097152, 3, [], [(524287, 262144), (253951, 131072), (131071, 65536), (195071, 131072), (8191, 4096), (9343, 8192), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d55 C

set_option maxHeartbeats 0 in
private theorem d57 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 414969 262144 3 [] [(131071, 65536), (195071, 131072), (8191, 4096), (9343, 8192), (103, 64), (31, 16), (43, 32)] 30195367370691796619500934769938446417920 15104685583526810048638836946210852046435 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d58 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 414969 262144 3 [] [(253951, 131072), (262111, 131072), (195071, 131072), (9343, 8192), (103, 64), (43, 32)] 15334475756266863378840593715435080505769328640 7670792788717396708727364287523187016116129085 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d59 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 414969 262144 3 [] [(253951, 131072), (210943, 131072), (195071, 131072), (8191, 4096), (9343, 8192), (43, 32)] 12340967425871220045576510044212922804789575680 6173338941251659846130366161294274710869000605 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d60 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 207485 131072 3 [] [(195071, 131072), (8191, 4096), (9343, 8192), (103, 64), (31, 16), (43, 32)] 230372370687040684658057668838031360 115240484802334689203857733184387485 → False := by
  refine chunk_sound C [(7670792788717396708727364287523187016116129085, 414969, 15334475756266863378840593715435080505769328640, 262144, 3, [], [(253951, 131072), (262111, 131072), (195071, 131072), (9343, 8192), (103, 64), (43, 32)]), (6173338941251659846130366161294274710869000605, 414969, 12340967425871220045576510044212922804789575680, 262144, 3, [], [(253951, 131072), (210943, 131072), (195071, 131072), (8191, 4096), (9343, 8192), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d58 C
  · exact d59 C

set_option maxHeartbeats 0 in
private theorem d61 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1978109 1048576 3 [] [(1048447, 524288), (1048573, 524288), (253951, 131072), (294911, 262144), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)] 6681982919207663646295220687417126681471558656199795118062960640 3342520808920243913038151736208247577045763557720401704980664745 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d62 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 414969 262144 3 [] [(253951, 131072), (294911, 262144), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (43, 32)] 11592829885261490094032883986185184269188464640 5799090392179189216222370678150435205013597085 → False := by
  refine chunk_sound C [(3342520808920243913038151736208247577045763557720401704980664745, 1978109, 6681982919207663646295220687417126681471558656199795118062960640, 1048576, 3, [], [(1048447, 524288), (1048573, 524288), (253951, 131072), (294911, 262144), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d61 C

set_option maxHeartbeats 0 in
private theorem d63 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 829937 524288 3 [] [(524287, 262144), (262111, 131072), (262127, 131072), (131071, 65536), (9343, 8192), (103, 64), (31, 16)] 5575908223999525394969674508205728741822225165844480 2789234786153548743473157404138493990668606513564915 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d64 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 414969 262144 3 [] [(262111, 131072), (262127, 131072), (131071, 65536), (9343, 8192), (103, 64), (31, 16)] 10635200927733469762744282738124330028194856960 5320053303159431272324428040631360286767756045 → False := by
  refine chunk_sound C [(2789234786153548743473157404138493990668606513564915, 829937, 5575908223999525394969674508205728741822225165844480, 524288, 3, [], [(524287, 262144), (262111, 131072), (262127, 131072), (131071, 65536), (9343, 8192), (103, 64), (31, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d63 C

set_option maxHeartbeats 0 in
private theorem d65 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 6639489 4194304 3 [] [(4194271, 2097152), (2097013, 1048576), (524287, 262144), (253951, 131072), (8191, 4096), (9343, 8192), (103, 64)] 49820722302473328564314675779897806302042500930835753437941910858629120 24921759320497270404475746278842035881317756590597384567735073124219915 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d66 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3319745 2097152 3 [] [(2096893, 1048576), (524287, 262144), (253951, 131072), (262127, 131072), (131071, 65536), (9343, 8192), (103, 64)] 11876917034454649566342209876934519825858290107159581373193256960 5941177178280500945527033297084249678587537831206586478939275065 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d67 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 829937 524288 3 [] [(524287, 262144), (253951, 131072), (262127, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (103, 64)] 5402320554957909111766492112943555523757926860718080 2702400750744836565248126923091265484562964899322515 → False := by
  refine chunk_sound C [(24921759320497270404475746278842035881317756590597384567735073124219915, 6639489, 49820722302473328564314675779897806302042500930835753437941910858629120, 4194304, 3, [], [(4194271, 2097152), (2097013, 1048576), (524287, 262144), (253951, 131072), (8191, 4096), (9343, 8192), (103, 64)]), (5941177178280500945527033297084249678587537831206586478939275065, 3319745, 11876917034454649566342209876934519825858290107159581373193256960, 2097152, 3, [], [(2096893, 1048576), (524287, 262144), (253951, 131072), (262127, 131072), (131071, 65536), (9343, 8192), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d65 C
  · exact d66 C

set_option maxHeartbeats 0 in
private theorem d68 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 414969 262144 3 [] [(253951, 131072), (262127, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (103, 64)] 10304108724513834212811454988371954963222364160 5154430208540048800081113823328187585354900845 → False := by
  refine chunk_sound C [(2702400750744836565248126923091265484562964899322515, 829937, 5402320554957909111766492112943555523757926860718080, 524288, 3, [], [(524287, 262144), (253951, 131072), (262127, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d67 C

set_option maxHeartbeats 0 in
private theorem d69 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 51611068 33554432 4 [] [(10834591, 8388608), (1048573, 524288), (524221, 262144), (131071, 65536), (9343, 8192), (103, 64)] 42893645546707553735173860183431952215994528177715350280862407191429120 21456629692416476895344147574747790987713817015686446012509511873755735 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d70 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 414969 262144 3 [] [(338581, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (103, 64)] 13737134531655731776878031870077259619751690240 6871741436162712729382616710316017034697355135 → False := by
  refine chunk_sound C [(21456629692416476895344147574747790987713817015686446012509511873755735, 51611068, 42893645546707553735173860183431952215994528177715350280862407191429120, 33554432, 4, [], [(10834591, 8388608), (1048573, 524288), (524221, 262144), (131071, 65536), (9343, 8192), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d69 C

set_option maxHeartbeats 0 in
private theorem d71 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 16103222 8388608 4 [] [(4194271, 2097152), (524287, 262144), (524221, 262144), (786431, 524288), (408703, 262144), (9343, 8192), (127, 64), (43, 32)] 15032946160840242148935605313309323779101243624599067201946670931640320 7519910434955763402855154345919310274065267424668576098169739992194135 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d72 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 829937 524288 3 [] [(524287, 262144), (524221, 262144), (408703, 262144), (131071, 65536), (9343, 8192), (127, 64), (43, 32)] 4557496399378733121266934809575638620159057048501307310080 2279793735342282261572592222708169518807088849395575926135 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d73 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 414969 262144 3 [] [(408703, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)] 16582162760057605543523161708029535875005153280 8294917140016743942031193709500199686727587005 → False := by
  refine chunk_sound C [(7519910434955763402855154345919310274065267424668576098169739992194135, 16103222, 15032946160840242148935605313309323779101243624599067201946670931640320, 8388608, 4, [], [(4194271, 2097152), (524287, 262144), (524221, 262144), (786431, 524288), (408703, 262144), (9343, 8192), (127, 64), (43, 32)]), (2279793735342282261572592222708169518807088849395575926135, 829937, 4557496399378733121266934809575638620159057048501307310080, 524288, 3, [], [(524287, 262144), (524221, 262144), (408703, 262144), (131071, 65536), (9343, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d71 C
  · exact d72 C

set_option maxHeartbeats 0 in
private theorem d74 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 843460 524288 3 [] [(524221, 262144), (210943, 131072), (131071, 65536), (9343, 8192), (127, 64), (31, 16), (43, 32)] 4486572658788602886831896194532469344757136238837760 2244314727011443921611815260544662680324543960906505 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d75 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 6356916 4194304 3 [] [(4194271, 2097152), (1265657, 1048576), (524287, 262144), (262111, 131072), (9343, 8192), (127, 64), (31, 16), (43, 32)] 23820031956739368724200332054397546852059730958827193933800407040 11915463676271727182840522619014420106726680092757464142287661045 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d76 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2526979 2097152 3 [] [(1265657, 1048576), (524287, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (31, 16), (43, 32)] 5679181501995905063906282676564025140014698846147124920320 2840890270626701799392676967943754732759681025083373044395 → False := by
  refine chunk_sound C [(11915463676271727182840522619014420106726680092757464142287661045, 6356916, 23820031956739368724200332054397546852059730958827193933800407040, 4194304, 3, [], [(4194271, 2097152), (1265657, 1048576), (524287, 262144), (262111, 131072), (9343, 8192), (127, 64), (31, 16), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d75 C

set_option maxHeartbeats 0 in
private theorem d77 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 14101335 8388608 4 [] [(896927, 524288), (524287, 262144), (210943, 131072), (262111, 131072), (131071, 65536), (127, 64), (31, 16), (43, 32)] 4024639283457445168567918275336005414403499054781819781120 2013239912363614916856522402852343171325202975833859042845 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d78 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 27318743 16777216 4 [] [(6291437, 4194304), (210943, 131072), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (31, 16), (43, 32)] 29601818133153639013492707263261733266538381986932280342851092480 14807677827400583102248731505371861164834848781994892669903504235 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d79 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 4307449 4194304 3 [] [(1048573, 524288), (210943, 131072), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (31, 16), (43, 32)] 4705095740139796182286578563320775515317544571993283624960 2353624112806117760099756463487095422688782989004720649655 → False := by
  refine chunk_sound C [(14807677827400583102248731505371861164834848781994892669903504235, 27318743, 29601818133153639013492707263261733266538381986932280342851092480, 16777216, 4, [], [(6291437, 4194304), (210943, 131072), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (31, 16), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d78 C

set_option maxHeartbeats 0 in
private theorem d80 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1686577 1048576 3 [] [(524287, 262144), (210943, 131072), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (31, 16), (43, 32)] 4487137522139397107201378789976458996043717059543040 2244597288701995721899912036154941451562059092695235 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d81 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 414969 262144 3 [] [(210943, 131072), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (31, 16), (43, 32)] 8558535618094248022463567333176534645163950080 4281237735633337698435994095132897538108057405 → False := by
  refine chunk_sound C [(2244314727011443921611815260544662680324543960906505, 843460, 4486572658788602886831896194532469344757136238837760, 524288, 3, [], [(524221, 262144), (210943, 131072), (131071, 65536), (9343, 8192), (127, 64), (31, 16), (43, 32)]), (2840890270626701799392676967943754732759681025083373044395, 2526979, 5679181501995905063906282676564025140014698846147124920320, 2097152, 3, [], [(1265657, 1048576), (524287, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (31, 16), (43, 32)]), (2013239912363614916856522402852343171325202975833859042845, 14101335, 4024639283457445168567918275336005414403499054781819781120, 8388608, 4, [], [(896927, 524288), (524287, 262144), (210943, 131072), (262111, 131072), (131071, 65536), (127, 64), (31, 16), (43, 32)]), (2353624112806117760099756463487095422688782989004720649655, 4307449, 4705095740139796182286578563320775515317544571993283624960, 4194304, 3, [], [(1048573, 524288), (210943, 131072), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (31, 16), (43, 32)]), (2244597288701995721899912036154941451562059092695235, 1686577, 4487137522139397107201378789976458996043717059543040, 1048576, 3, [], [(524287, 262144), (210943, 131072), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (31, 16), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d74 C
  · exact d76 C
  · exact d77 C
  · exact d79 C
  · exact d80 C

set_option maxHeartbeats 0 in
private theorem d82 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2828455 2097152 3 [] [(524287, 262144), (780287, 524288), (253951, 131072), (262111, 131072), (131071, 65536), (9343, 8192), (103, 64), (43, 32)] 4215108599966146896679706137921075275738009973035274076160 2108519464578797728364007246858837776063632276078179522365 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d83 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 574389344 536870912 4 [] [(306151423, 268435456), (33816511, 33554432), (507901, 262144), (262111, 131072), (131071, 65536), (127, 64), (103, 64)] 28627181944831214319495610135692583394243576934211061169589408052816117760 14320135849185907212341106708085197734429453587066144768317618877018135415 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d84 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 27390374 16777216 4 [] [(16777183, 8388608), (528383, 524288), (253951, 131072), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64)] 47887544254321589465115748259822741217212837036098531679451217920 23954721228580779900416248143774349979631874863060174095895333155 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d85 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 41617269 33554432 4 [] [(32505727, 16777216), (33816511, 33554432), (524287, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64)] 3137561202130703570926201945729338049417255997070761707980258358780231680 1569497978025308502978420333331136000377036977148845449895805797726395645 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d86 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2789897 2097152 3 [] [(524221, 262144), (786431, 524288), (253951, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)] 4247763634372411452831317880769527257623975501515781570560 2124854479811222570041492914043795707711457305512106585335 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d87 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 125915611 67108864 4 [] [(33554167, 16777216), (8126431, 4194304), (3145721, 2097152), (786431, 524288), (262111, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)] 15284045724389767824765952342136756823485662053881088794772702891933990631095045980160 7645517217775802001064028723635268231135892542621801773242179015626688120299837515715 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d88 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 5577925 4194304 3 [] [(4194271, 2097152), (524287, 262144), (786431, 524288), (253951, 131072), (262111, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)] 17818519158724747970147360677805862540014074522832231881538273280 8913337581620958241419293690810903337535454978275050223722543395 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d89 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2788963 2097152 3 [] [(524287, 262144), (786431, 524288), (253951, 131072), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)] 4248298431461943328937026658692107364523348634240276234240 2125122001325369352962479937708103109583394820762666557245 → False := by
  refine chunk_sound C [(7645517217775802001064028723635268231135892542621801773242179015626688120299837515715, 125915611, 15284045724389767824765952342136756823485662053881088794772702891933990631095045980160, 67108864, 4, [], [(33554167, 16777216), (8126431, 4194304), (3145721, 2097152), (786431, 524288), (262111, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (8913337581620958241419293690810903337535454978275050223722543395, 5577925, 17818519158724747970147360677805862540014074522832231881538273280, 4194304, 3, [], [(4194271, 2097152), (524287, 262144), (786431, 524288), (253951, 131072), (262111, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d87 C
  · exact d88 C

set_option maxHeartbeats 0 in
private theorem d90 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1443789257 1073741824 4 [] [(306151423, 268435456), (67108351, 33554432), (524221, 262144), (507901, 262144), (127, 64), (103, 64), (43, 32)] 56362720392019463839105613795872488849674103821955496452865161709674823680 28194246087921605678156731552095112696650412187223333351913373556844056805 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d91 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 859918937 536870912 4 [] [(536866807, 268435456), (524221, 262144), (507901, 262144), (9343, 8192), (127, 64), (103, 64), (43, 32)] 98837605887013604827041589894649082748477197869097116133959389395088834560 49441399699111356757420899245434692340972285424224460235608116713085151245 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d92 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 429959469 268435456 4 [] [(67108351, 33554432), (524221, 262144), (507901, 262144), (9343, 8192), (127, 64), (103, 64), (43, 32)] 184100794487957252941294873075202449000119966196712828135874232320 92092487474479599848721694663150766072547087874301121089067659035 → False := by
  refine chunk_sound C [(49441399699111356757420899245434692340972285424224460235608116713085151245, 859918937, 98837605887013604827041589894649082748477197869097116133959389395088834560, 536870912, 4, [], [(536866807, 268435456), (524221, 262144), (507901, 262144), (9343, 8192), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d91 C

set_option maxHeartbeats 0 in
private theorem d93 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 214979735 134217728 4 [] [(67108351, 33554432), (524221, 262144), (507901, 262144), (9343, 8192), (127, 64), (103, 64), (43, 32)] 184100794487957252941294873075202449000119966196712828135874232320 92092487474479599848721694663150766072547087874301121089067659035 → False := by
  refine chunk_sound C [(28194246087921605678156731552095112696650412187223333351913373556844056805, 1443789257, 56362720392019463839105613795872488849674103821955496452865161709674823680, 1073741824, 4, [], [(306151423, 268435456), (67108351, 33554432), (524221, 262144), (507901, 262144), (127, 64), (103, 64), (43, 32)]), (92092487474479599848721694663150766072547087874301121089067659035, 429959469, 184100794487957252941294873075202449000119966196712828135874232320, 268435456, 4, [], [(67108351, 33554432), (524221, 262144), (507901, 262144), (9343, 8192), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d90 C
  · exact d92 C

set_option maxHeartbeats 0 in
private theorem d94 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3865002597 2147483648 5 [] [(2147483647, 1073741824), (54001663, 33554432), (524221, 262144), (507901, 262144), (131071, 65536), (9343, 8192), (127, 64), (43, 32)] 318138403077687649348682995253019713510523965609162350189772683729195499520 159141935603621340241447271265352700593222752342921442063977712984341382885 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d95 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1932501299 1073741824 4 [] [(54001663, 33554432), (524221, 262144), (507901, 262144), (131071, 65536), (9343, 8192), (127, 64), (43, 32)] 148144738319184467824493998313797504413185625155066303065872138240 74106238632336062786068457202716338353203186158148864387593500955 → False := by
  refine chunk_sound C [(159141935603621340241447271265352700593222752342921442063977712984341382885, 3865002597, 318138403077687649348682995253019713510523965609162350189772683729195499520, 2147483648, 5, [], [(2147483647, 1073741824), (54001663, 33554432), (524221, 262144), (507901, 262144), (131071, 65536), (9343, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d94 C

set_option maxHeartbeats 0 in
private theorem d96 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 966250650 536870912 4 [] [(54001663, 33554432), (524221, 262144), (507901, 262144), (131071, 65536), (9343, 8192), (127, 64), (43, 32)] 148144738319184467824493998313797504413185625155066303065872138240 74106238632336062786068457202716338353203186158148864387593500955 → False := by
  refine chunk_sound C [(74106238632336062786068457202716338353203186158148864387593500955, 1932501299, 148144738319184467824493998313797504413185625155066303065872138240, 1073741824, 4, [], [(54001663, 33554432), (524221, 262144), (507901, 262144), (131071, 65536), (9343, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d95 C

set_option maxHeartbeats 0 in
private theorem d97 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1670387089 1073741824 4 [] [(108003121, 67108864), (100650623, 67108864), (507901, 262144), (131071, 65536), (9343, 8192), (127, 64), (43, 32)] 29825418400953702559603386199275245643369927112578910784830811804710993920 14919528006482464954606133520231688205266597352136142843622637400153713785 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d98 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 101444002 67108864 4 [] [(100650623, 67108864), (524287, 262144), (507901, 262144), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)] 276153298614402114779639297827661367449821747861871166880072335360 138139785853803844748209947749858897181930486547107678894044528585 → False := by
  refine chunk_sound C [(14919528006482464954606133520231688205266597352136142843622637400153713785, 1670387089, 29825418400953702559603386199275245643369927112578910784830811804710993920, 1073741824, 4, [], [(108003121, 67108864), (100650623, 67108864), (507901, 262144), (131071, 65536), (9343, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d97 C

set_option maxHeartbeats 0 in
private theorem d99 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 229822157 134217728 4 [] [(90166183, 67108864), (524287, 262144), (507901, 262144), (131071, 65536), (9343, 8192), (127, 64), (103, 64)] 247387330008735227823426870970613308340465315792926253663398133760 123750224684400500051258371954977522071414585712852955672869074785 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d100 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 114911079 67108864 4 [] [(90166183, 67108864), (524287, 262144), (507901, 262144), (131071, 65536), (9343, 8192), (127, 64), (103, 64)] 247387330008735227823426870970613308340465315792926253663398133760 123750224684400500051258371954977522071414585712852955672869074785 → False := by
  refine chunk_sound C [(123750224684400500051258371954977522071414585712852955672869074785, 229822157, 247387330008735227823426870970613308340465315792926253663398133760, 134217728, 4, [], [(90166183, 67108864), (524287, 262144), (507901, 262144), (131071, 65536), (9343, 8192), (127, 64), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d99 C

set_option maxHeartbeats 0 in
private theorem d101 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 33131067275 17179869184 5 [] [(205695487, 134217728), (67108351, 33554432), (524287, 262144), (507901, 262144), (262111, 131072), (127, 64), (103, 64)] 37873470465587495858830776070593869452695234301320347788723995565243760640 18945394005762833270841383043609878733744648327288588507243967316652082615 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d102 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1230480725 1073741824 4 [] [(306151423, 268435456), (67108351, 33554432), (524287, 262144), (507901, 262144), (262111, 131072), (127, 64), (103, 64), (43, 32)] 56369816506920924068957434151581573138895232448476796708798505027339550720 28197795774488536087229924621969151083967934619946091005653353990010129335 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d103 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 615240363 536870912 4 [] [(306151423, 268435456), (67108351, 33554432), (524287, 262144), (507901, 262144), (262111, 131072), (127, 64), (103, 64), (43, 32)] 56369816506920924068957434151581573138895232448476796708798505027339550720 28197795774488536087229924621969151083967934619946091005653353990010129335 → False := by
  refine chunk_sound C [(28197795774488536087229924621969151083967934619946091005653353990010129335, 1230480725, 56369816506920924068957434151581573138895232448476796708798505027339550720, 1073741824, 4, [], [(306151423, 268435456), (67108351, 33554432), (524287, 262144), (507901, 262144), (262111, 131072), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d102 C

set_option maxHeartbeats 0 in
private theorem d104 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 817705193 536870912 4 [] [(536866807, 268435456), (524287, 262144), (507901, 262144), (262111, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)] 98850049626476166295119207287534247505891803694604936121798208291854090240 49447624425667792591822782762787485704257053052453773472535958473913244015 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d105 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 408852597 268435456 4 [] [(67108351, 33554432), (524287, 262144), (507901, 262144), (262111, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)] 184123972936088398102493993794330916255660572881989262636251873280 92104082019858963997792440840522080748152964227594300633557251145 → False := by
  refine chunk_sound C [(49447624425667792591822782762787485704257053052453773472535958473913244015, 817705193, 98850049626476166295119207287534247505891803694604936121798208291854090240, 536870912, 4, [], [(536866807, 268435456), (524287, 262144), (507901, 262144), (262111, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d104 C

set_option maxHeartbeats 0 in
private theorem d106 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 204426299 134217728 4 [] [(67108351, 33554432), (524287, 262144), (507901, 262144), (262111, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)] 184123972936088398102493993794330916255660572881989262636251873280 92104082019858963997792440840522080748152964227594300633557251145 → False := by
  refine chunk_sound C [(18945394005762833270841383043609878733744648327288588507243967316652082615, 33131067275, 37873470465587495858830776070593869452695234301320347788723995565243760640, 17179869184, 5, [], [(205695487, 134217728), (67108351, 33554432), (524287, 262144), (507901, 262144), (262111, 131072), (127, 64), (103, 64)]), (28197795774488536087229924621969151083967934619946091005653353990010129335, 615240363, 56369816506920924068957434151581573138895232448476796708798505027339550720, 536870912, 4, [], [(306151423, 268435456), (67108351, 33554432), (524287, 262144), (507901, 262144), (262111, 131072), (127, 64), (103, 64), (43, 32)]), (92104082019858963997792440840522080748152964227594300633557251145, 408852597, 184123972936088398102493993794330916255660572881989262636251873280, 268435456, 4, [], [(67108351, 33554432), (524287, 262144), (507901, 262144), (262111, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d101 C
  · exact d103 C
  · exact d105 C

set_option maxHeartbeats 0 in
private theorem d107 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 52877910057 34359738368 5 [] [(2147483647, 1073741824), (1296039911, 1073741824), (524287, 262144), (507901, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)] 412371979379278060755157891846897322689478813169275054458752914134684970773339176960 206280267699128242037861165068789568501233224648696093460998897056473536206871648545 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d108 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1986159389 1073741824 4 [] [(1296039911, 1073741824), (524287, 262144), (507901, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)] 192025666767395129778961600664489587158653332464990697083414026598765035520 96056735047691025345377712703387849593824275882225655644770969031958144735 → False := by
  refine chunk_sound C [(206280267699128242037861165068789568501233224648696093460998897056473536206871648545, 52877910057, 412371979379278060755157891846897322689478813169275054458752914134684970773339176960, 34359738368, 5, [], [(2147483647, 1073741824), (1296039911, 1073741824), (524287, 262144), (507901, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d107 C

set_option maxHeartbeats 0 in
private theorem d109 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 143915447137 137438953472 5 [] [(51539509183, 34359738368), (54001663, 33554432), (507901, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)] 6149523835238436724028436800059847244917292247598419856467101771597640652154187284480 3076167844464720288607674223908485607323844189034339203940085135201092672789887380105 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d110 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 60060710219 34359738368 5 [] [(805304831, 536870912), (54001663, 33554432), (507901, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)] 119316693786977385974410384483258008918901780894352178867406378667574558720 59685625517741172483056438498650760566437584909399528146843065275007018935 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d111 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 30030355110 17179869184 5 [] [(805304831, 536870912), (54001663, 33554432), (507901, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)] 119316693786977385974410384483258008918901780894352178867406378667574558720 59685625517741172483056438498650760566437584909399528146843065275007018935 → False := by
  refine chunk_sound C [(3076167844464720288607674223908485607323844189034339203940085135201092672789887380105, 143915447137, 6149523835238436724028436800059847244917292247598419856467101771597640652154187284480, 137438953472, 5, [], [(51539509183, 34359738368), (54001663, 33554432), (507901, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)]), (59685625517741172483056438498650760566437584909399528146843065275007018935, 60060710219, 119316693786977385974410384483258008918901780894352178867406378667574558720, 34359738368, 5, [], [(805304831, 536870912), (54001663, 33554432), (507901, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d109 C
  · exact d110 C

set_option maxHeartbeats 0 in
private theorem d112 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 121040123695 68719476736 5 [] [(6241087483, 4294967296), (2147483647, 1073741824), (54001663, 33554432), (524287, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)] 3098356031263723696444848031266359267736083157737251553164531899221919726214965134739992739840 1549886373219258195382493220774825891174786405842758795235953592326107427024998258072366706835 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d113 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1576910257 1073741824 4 [] [(1560271871, 1073741824), (54001663, 33554432), (524287, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)] 231175169672715902983629228607351416258343744620875077958959757276605317120 115640437028958246599506845743591786753566104474679560525562018142183889335 → False := by
  refine chunk_sound C [(1549886373219258195382493220774825891174786405842758795235953592326107427024998258072366706835, 121040123695, 3098356031263723696444848031266359267736083157737251553164531899221919726214965134739992739840, 68719476736, 5, [], [(6241087483, 4294967296), (2147483647, 1073741824), (54001663, 33554432), (524287, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d112 C

set_option maxHeartbeats 0 in
private theorem d114 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 85018314249 68719476736 5 [] [(799014911, 536870912), (54001663, 33554432), (524287, 262144), (507901, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (43, 32)] 118384757917772785449191924890594178714218272066625433454184175712621035520 59219444519931474063869100538124564006340148844132299816902261612878519735 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d115 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 42509157125 34359738368 5 [] [(799014911, 536870912), (54001663, 33554432), (524287, 262144), (507901, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (43, 32)] 118384757917772785449191924890594178714218272066625433454184175712621035520 59219444519931474063869100538124564006340148844132299816902261612878519735 → False := by
  refine chunk_sound C [(59219444519931474063869100538124564006340148844132299816902261612878519735, 85018314249, 118384757917772785449191924890594178714218272066625433454184175712621035520, 68719476736, 5, [], [(799014911, 536870912), (54001663, 33554432), (524287, 262144), (507901, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d114 C

set_option maxHeartbeats 0 in
private theorem d116 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3137093881 2147483648 5 [] [(2147483647, 1073741824), (54001663, 33554432), (524287, 262144), (507901, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)] 318178456975851265879192994981544459326402914950720325084211537873291182080 159161971748205092148478724640748789796515166614105986016196762829839687095 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d117 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 784273471 536870912 4 [] [(54001663, 33554432), (524287, 262144), (507901, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)] 148163389868965030591559128361541991739721463504582794888043560960 74115568689219961332948266516298547532788344727314231332163789385 → False := by
  refine chunk_sound C [(96056735047691025345377712703387849593824275882225655644770969031958144735, 1986159389, 192025666767395129778961600664489587158653332464990697083414026598765035520, 1073741824, 4, [], [(1296039911, 1073741824), (524287, 262144), (507901, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)]), (59685625517741172483056438498650760566437584909399528146843065275007018935, 30030355110, 119316693786977385974410384483258008918901780894352178867406378667574558720, 17179869184, 5, [], [(805304831, 536870912), (54001663, 33554432), (507901, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)]), (115640437028958246599506845743591786753566104474679560525562018142183889335, 1576910257, 231175169672715902983629228607351416258343744620875077958959757276605317120, 1073741824, 4, [], [(1560271871, 1073741824), (54001663, 33554432), (524287, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)]), (59219444519931474063869100538124564006340148844132299816902261612878519735, 42509157125, 118384757917772785449191924890594178714218272066625433454184175712621035520, 34359738368, 5, [], [(799014911, 536870912), (54001663, 33554432), (524287, 262144), (507901, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (43, 32)]), (159161971748205092148478724640748789796515166614105986016196762829839687095, 3137093881, 318178456975851265879192994981544459326402914950720325084211537873291182080, 2147483648, 5, [], [(2147483647, 1073741824), (54001663, 33554432), (524287, 262144), (507901, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d108 C
  · exact d111 C
  · exact d113 C
  · exact d115 C
  · exact d116 C

set_option maxHeartbeats 0 in
private theorem d118 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 101045755 67108864 4 [] [(524287, 262144), (507901, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)] 2743681933004231695370704287214964185913261182184734064640 1372468264342525179881002303879022161461737664029239827895 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d119 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 7170529 4194304 3 [] [(4194271, 2097152), (699007, 524288), (524221, 262144), (253951, 131072), (9343, 8192), (103, 64)] 15835723248953295057903474321639695437145829477344034942961582080 7921484576154020327051428236230734441258976349764010223436703145 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d120 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 9858085 8388608 4 [] [(8126431, 4194304), (566911, 524288), (524221, 262144), (131071, 65536), (9343, 8192), (127, 64)] 24883686514550516079895476279270674569402272975265043093095710720 12447533520065379649450058138989517839859109429101499186869750185 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d121 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1376394685 1073741824 4 [] [(306151423, 268435456), (536866807, 268435456), (16777183, 8388608), (524221, 262144), (253951, 131072), (127, 64), (103, 64), (43, 32)] 524043770942165151127346627543054191095544762142034425970470887781570557107248604370698240 262141694670224169239221687734895555411696950203707125412750551685482912093848468911880335 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d122 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 303854925 268435456 4 [] [(67108351, 33554432), (16777183, 8388608), (524221, 262144), (253951, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)] 3188340713522834965832929491463998962853419788110910657810280850621726720 1594899297463466215846422395272123251163573901624825052151758641692555735 → False := by
  refine chunk_sound C [(262141694670224169239221687734895555411696950203707125412750551685482912093848468911880335, 1376394685, 524043770942165151127346627543054191095544762142034425970470887781570557107248604370698240, 1073741824, 4, [], [(306151423, 268435456), (536866807, 268435456), (16777183, 8388608), (524221, 262144), (253951, 131072), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d121 C

set_option maxHeartbeats 0 in
private theorem d123 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 151927463 134217728 4 [] [(67108351, 33554432), (16777183, 8388608), (524221, 262144), (253951, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)] 3188340713522834965832929491463998962853419788110910657810280850621726720 1594899297463466215846422395272123251163573901624825052151758641692555735 → False := by
  refine chunk_sound C [(1594899297463466215846422395272123251163573901624825052151758641692555735, 303854925, 3188340713522834965832929491463998962853419788110910657810280850621726720, 268435456, 4, [], [(67108351, 33554432), (16777183, 8388608), (524221, 262144), (253951, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d122 C

set_option maxHeartbeats 0 in
private theorem d124 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 123393568269 68719476736 5 [] [(2147483647, 1073741824), (402650111, 268435456), (54001663, 33554432), (16777183, 8388608), (524221, 262144), (253951, 131072), (9343, 8192), (127, 64), (43, 32)] 2218467052624825427366737218531461479746244318851992789653419719043355328695421568590807040 1109740720443939922306013738954097532000528120690055932198277935261745077395338749054590935 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d125 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2075250287 1073741824 4 [] [(402650111, 268435456), (54001663, 33554432), (16777183, 8388608), (524221, 262144), (253951, 131072), (9343, 8192), (127, 64), (43, 32)] 1033054223575082340914168031202378440530153139891099552462538573445452064599572480 516763292700379721357670361321311394368223620140123903908953927071159241938264105 → False := by
  refine chunk_sound C [(1109740720443939922306013738954097532000528120690055932198277935261745077395338749054590935, 123393568269, 2218467052624825427366737218531461479746244318851992789653419719043355328695421568590807040, 68719476736, 5, [], [(2147483647, 1073741824), (402650111, 268435456), (54001663, 33554432), (16777183, 8388608), (524221, 262144), (253951, 131072), (9343, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d124 C

set_option maxHeartbeats 0 in
private theorem d126 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 337220883 268435456 4 [] [(54001663, 33554432), (16777183, 8388608), (524221, 262144), (253951, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)] 2565637492173558220478448621920111226816579501885496936016097701831639040 1283405315391505557930096687149085113174658034901482751383008875095428055 → False := by
  refine chunk_sound C [(516763292700379721357670361321311394368223620140123903908953927071159241938264105, 2075250287, 1033054223575082340914168031202378440530153139891099552462538573445452064599572480, 1073741824, 4, [], [(402650111, 268435456), (54001663, 33554432), (16777183, 8388608), (524221, 262144), (253951, 131072), (9343, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d125 C

set_option maxHeartbeats 0 in
private theorem d127 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 93095291 67108864 4 [] [(16777183, 8388608), (524221, 262144), (253951, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)] 47510341388249780978572227365440280262781893200281697542062735360 23766033194042664166288669427626425378319516473066445220085330985 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d128 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 302733524 268435456 4 [] [(12855967, 8388608), (524287, 262144), (524221, 262144), (253951, 131072), (131071, 65536), (127, 64), (103, 64)] 36406075570036947813621954715333905199427723386847226244072734720 18211361136343156483057355137359723202139371027525813395295548265 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d129 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 49329045 33554432 4 [] [(32505727, 16777216), (524287, 262144), (524221, 262144), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)] 92051099538134038259879765942553789149940582620623722293357445120 46046597147953197371815166563282455781374377405640787323148867465 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d130 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 24664523 16777216 4 [] [(524287, 262144), (524221, 262144), (253951, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)] 2831842422914940968554211920513018171749317001010521047040 1416568752575606057720695388947383203623606923347408514295 → False := by
  refine chunk_sound C [(46046597147953197371815166563282455781374377405640787323148867465, 49329045, 92051099538134038259879765942553789149940582620623722293357445120, 33554432, 4, [], [(32505727, 16777216), (524287, 262144), (524221, 262144), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d129 C

set_option maxHeartbeats 0 in
private theorem d131 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 12332262 8388608 4 [] [(524287, 262144), (524221, 262144), (253951, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)] 2831842422914940968554211920513018171749317001010521047040 1416568752575606057720695388947383203623606923347408514295 → False := by
  refine chunk_sound C [(1594899297463466215846422395272123251163573901624825052151758641692555735, 151927463, 3188340713522834965832929491463998962853419788110910657810280850621726720, 134217728, 4, [], [(67108351, 33554432), (16777183, 8388608), (524221, 262144), (253951, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (1283405315391505557930096687149085113174658034901482751383008875095428055, 337220883, 2565637492173558220478448621920111226816579501885496936016097701831639040, 268435456, 4, [], [(54001663, 33554432), (16777183, 8388608), (524221, 262144), (253951, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)]), (23766033194042664166288669427626425378319516473066445220085330985, 93095291, 47510341388249780978572227365440280262781893200281697542062735360, 67108864, 4, [], [(16777183, 8388608), (524221, 262144), (253951, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (18211361136343156483057355137359723202139371027525813395295548265, 302733524, 36406075570036947813621954715333905199427723386847226244072734720, 268435456, 4, [], [(12855967, 8388608), (524287, 262144), (524221, 262144), (253951, 131072), (131071, 65536), (127, 64), (103, 64)]), (1416568752575606057720695388947383203623606923347408514295, 24664523, 2831842422914940968554211920513018171749317001010521047040, 16777216, 4, [], [(524287, 262144), (524221, 262144), (253951, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d123 C
  · exact d126 C
  · exact d127 C
  · exact d128 C
  · exact d130 C

set_option maxHeartbeats 0 in
private theorem d132 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3319745 2097152 3 [] [(896927, 524288), (524221, 262144), (253951, 131072), (131071, 65536), (127, 64), (103, 64), (43, 32)] 4844586869621757837378296259769249654294531629719475978240 2423403139008559461770461890381431495872510451217026316695 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d133 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 61774145 33554432 4 [] [(54001663, 33554432), (33554167, 16777216), (8126431, 4194304), (3145721, 2097152), (803497, 524288), (262111, 131072), (127, 64)] 843274745106626770512913798016817721945452997575895166463663036340738195481781031507706511360 421830172064657933036461248998122016229038385859649140086611302937429931450141290809416041915 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d134 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2687739 2097152 3 [] [(524287, 262144), (803497, 524288), (253951, 131072), (262111, 131072), (131071, 65536), (127, 64), (103, 64)] 4340488806511953405906986295325967004368822200666800783360 2171238357464202579752443307179711537618594623429570160315 → False := by
  refine chunk_sound C [(421830172064657933036461248998122016229038385859649140086611302937429931450141290809416041915, 61774145, 843274745106626770512913798016817721945452997575895166463663036340738195481781031507706511360, 33554432, 4, [], [(54001663, 33554432), (33554167, 16777216), (8126431, 4194304), (3145721, 2097152), (803497, 524288), (262111, 131072), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d133 C

set_option maxHeartbeats 0 in
private theorem d135 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 8537409 8388608 4 [] [(8126431, 4194304), (3145721, 2097152), (699007, 524288), (262111, 131072), (131071, 65536), (9343, 8192), (103, 64)] 96528649898000699357153899503996319329141061351599424609568510170890240 48286399340548988814594083585612633940471399707265815329322215443045515 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d136 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 7167441 4194304 3 [] [(3587711, 2097152), (524287, 262144), (699007, 524288), (253951, 131072), (262111, 131072), (131071, 65536), (103, 64)] 13547325319422396396753402089629232567619758149255586598585630720 6776761792239237748472810373191668826876619647364600763786814915 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d137 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 14990253 8388608 4 [] [(7698631, 4194304), (8126431, 4194304), (4194271, 2097152), (524287, 262144), (699007, 524288), (262111, 131072)] 990845734320700066658730763558876812621412719791142938848597171977907265863680 495649431028586096575275270362402443303421236286804035437163631026622791500715 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d138 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 32504930 16777216 4 [] [(22368223, 16777216), (16777183, 8388608), (16252861, 8388608), (4194271, 2097152), (262111, 131072), (9343, 8192), (103, 64)] 785005866175217844665466008654502120850669143986652707326258748279770540455638747853178798080 392682416102508682255716946317362811937473923856432506485236808594154624012217552515010846985 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d139 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 14334881 8388608 4 [] [(8126431, 4194304), (4194271, 2097152), (524287, 262144), (699007, 524288), (262111, 131072), (9343, 8192), (103, 64)] 128704130074109278980828121614187665110036785729093550496841149437706240 64381502507210190561838237260936709825866603593132861600609722823008765 → False := by
  refine chunk_sound C [(392682416102508682255716946317362811937473923856432506485236808594154624012217552515010846985, 32504930, 785005866175217844665466008654502120850669143986652707326258748279770540455638747853178798080, 16777216, 4, [], [(22368223, 16777216), (16777183, 8388608), (16252861, 8388608), (4194271, 2097152), (262111, 131072), (9343, 8192), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d138 C

set_option maxHeartbeats 0 in
private theorem d140 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 7167441 4194304 3 [] [(4194271, 2097152), (524287, 262144), (699007, 524288), (253951, 131072), (262111, 131072), (9343, 8192), (103, 64)] 15837716980110001410314898545165660047366025548370250375175864320 7922481899767584387517501503542786473652037849473263429002193315 → False := by
  refine chunk_sound C [(495649431028586096575275270362402443303421236286804035437163631026622791500715, 14990253, 990845734320700066658730763558876812621412719791142938848597171977907265863680, 8388608, 4, [], [(7698631, 4194304), (8126431, 4194304), (4194271, 2097152), (524287, 262144), (699007, 524288), (262111, 131072)]), (64381502507210190561838237260936709825866603593132861600609722823008765, 14334881, 128704130074109278980828121614187665110036785729093550496841149437706240, 8388608, 4, [], [(8126431, 4194304), (4194271, 2097152), (524287, 262144), (699007, 524288), (262111, 131072), (9343, 8192), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d137 C
  · exact d139 C

set_option maxHeartbeats 0 in
private theorem d141 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3583721 2097152 3 [] [(524287, 262144), (699007, 524288), (253951, 131072), (262111, 131072), (131071, 65536), (9343, 8192), (103, 64)] 3776034787469673261608903415220963267848633934177433026560 1888881738868943944613378940832098468041773612022986456765 → False := by
  refine chunk_sound C [(6776761792239237748472810373191668826876619647364600763786814915, 7167441, 13547325319422396396753402089629232567619758149255586598585630720, 4194304, 3, [], [(3587711, 2097152), (524287, 262144), (699007, 524288), (253951, 131072), (262111, 131072), (131071, 65536), (103, 64)]), (7922481899767584387517501503542786473652037849473263429002193315, 7167441, 15837716980110001410314898545165660047366025548370250375175864320, 4194304, 3, [], [(4194271, 2097152), (524287, 262144), (699007, 524288), (253951, 131072), (262111, 131072), (9343, 8192), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d136 C
  · exact d140 C

set_option maxHeartbeats 0 in
private theorem d142 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 95068429 67108864 4 [] [(67108351, 33554432), (65011447, 33554432), (16777183, 8388608), (566911, 524288), (262111, 131072), (9343, 8192), (127, 64)] 1821607797672296141054336346387026447554165883858602361210167351636839198673177222840320 911220372269134751989164806114195528561603845294909695651907963282199640362865281289445 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d143 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 47534215 33554432 4 [] [(16777183, 8388608), (8126431, 4194304), (566911, 524288), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64)] 417530748115236620841442588930671743449932989783296198836138857642065920 208860840263836278161671225919396906398187596735785980321152291433010685 → False := by
  refine chunk_sound C [(911220372269134751989164806114195528561603845294909695651907963282199640362865281289445, 95068429, 1821607797672296141054336346387026447554165883858602361210167351636839198673177222840320, 67108864, 4, [], [(67108351, 33554432), (65011447, 33554432), (16777183, 8388608), (566911, 524288), (262111, 131072), (9343, 8192), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d142 C

set_option maxHeartbeats 0 in
private theorem d144 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 9834803 8388608 4 [] [(8126431, 4194304), (524287, 262144), (566911, 524288), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64)] 24886819392052719982175947341977756425031339573035391328851066880 12449100678214946940834538546751078914629923076823205678876620195 → False := by
  refine chunk_sound C [(208860840263836278161671225919396906398187596735785980321152291433010685, 47534215, 417530748115236620841442588930671743449932989783296198836138857642065920, 33554432, 4, [], [(16777183, 8388608), (8126431, 4194304), (566911, 524288), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d143 C

set_option maxHeartbeats 0 in
private theorem d145 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 6639489 4194304 3 [] [(4194271, 2097152), (3587707, 2097152), (524287, 262144), (253951, 131072), (262111, 131072), (127, 64), (103, 64), (43, 32)] 72909664966543161536788105480126272356641291643537815245255366106152960 36471514365735760927835790002591668791447458229244410674213109126163505 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d146 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3319745 2097152 3 [] [(896927, 524288), (524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (127, 64), (103, 64), (43, 32)] 4845196807269157290314775399433637586272173619348986920960 2423708248126993414100637237200359342102874335322738075165 → False := by
  refine chunk_sound C [(36471514365735760927835790002591668791447458229244410674213109126163505, 6639489, 72909664966543161536788105480126272356641291643537815245255366106152960, 4194304, 3, [], [(4194271, 2097152), (3587707, 2097152), (524287, 262144), (253951, 131072), (262111, 131072), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d145 C

set_option maxHeartbeats 0 in
private theorem d147 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1659873 1048576 3 [] [(896927, 524288), (524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (127, 64), (103, 64), (43, 32)] 4845196807269157290314775399433637586272173619348986920960 2423708248126993414100637237200359342102874335322738075165 → False := by
  refine chunk_sound C [(2423708248126993414100637237200359342102874335322738075165, 3319745, 4845196807269157290314775399433637586272173619348986920960, 2097152, 3, [], [(896927, 524288), (524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d146 C

set_option maxHeartbeats 0 in
private theorem d148 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 6639489 4194304 3 [] [(4194271, 2097152), (2097023, 1048576), (1048573, 524288), (253951, 131072), (262111, 131072), (9343, 8192), (103, 64)] 49821054734105593856458603281295610455520348620070360750698970260439040 24921925608117423750321772623440606611907440163537350369054043001004055 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d149 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3319745 2097152 3 [] [(2097023, 1048576), (1048573, 524288), (253951, 131072), (262111, 131072), (131071, 65536), (9343, 8192), (103, 64)] 11878355703708675511854882869135719012863340436688502975176376320 5941896841696071558161542881573605189532922446722529461986133705 → False := by
  refine chunk_sound C [(24921925608117423750321772623440606611907440163537350369054043001004055, 6639489, 49821054734105593856458603281295610455520348620070360750698970260439040, 4194304, 3, [], [(4194271, 2097152), (2097023, 1048576), (1048573, 524288), (253951, 131072), (262111, 131072), (9343, 8192), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d148 C

set_option maxHeartbeats 0 in
private theorem d150 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3319745 2097152 3 [] [(1048573, 524288), (253951, 131072), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)] 5664387104634317734014910115065787999023063368224923975680 2833491498040828144546599098614371511200841596264098897335 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d151 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 414969 262144 3 [] [(253951, 131072), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)] 10303479773239677230927013100134857242721648640 5154115586683709541703299642335106937419489085 → False := by
  refine chunk_sound C [(2108519464578797728364007246858837776063632276078179522365, 2828455, 4215108599966146896679706137921075275738009973035274076160, 2097152, 3, [], [(524287, 262144), (780287, 524288), (253951, 131072), (262111, 131072), (131071, 65536), (9343, 8192), (103, 64), (43, 32)]), (14320135849185907212341106708085197734429453587066144768317618877018135415, 574389344, 28627181944831214319495610135692583394243576934211061169589408052816117760, 536870912, 4, [], [(306151423, 268435456), (33816511, 33554432), (507901, 262144), (262111, 131072), (131071, 65536), (127, 64), (103, 64)]), (23954721228580779900416248143774349979631874863060174095895333155, 27390374, 47887544254321589465115748259822741217212837036098531679451217920, 16777216, 4, [], [(16777183, 8388608), (528383, 524288), (253951, 131072), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64)]), (1569497978025308502978420333331136000377036977148845449895805797726395645, 41617269, 3137561202130703570926201945729338049417255997070761707980258358780231680, 33554432, 4, [], [(32505727, 16777216), (33816511, 33554432), (524287, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64)]), (2124854479811222570041492914043795707711457305512106585335, 2789897, 4247763634372411452831317880769527257623975501515781570560, 2097152, 3, [], [(524221, 262144), (786431, 524288), (253951, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (2125122001325369352962479937708103109583394820762666557245, 2788963, 4248298431461943328937026658692107364523348634240276234240, 2097152, 3, [], [(524287, 262144), (786431, 524288), (253951, 131072), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (92092487474479599848721694663150766072547087874301121089067659035, 214979735, 184100794487957252941294873075202449000119966196712828135874232320, 134217728, 4, [], [(67108351, 33554432), (524221, 262144), (507901, 262144), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (74106238632336062786068457202716338353203186158148864387593500955, 966250650, 148144738319184467824493998313797504413185625155066303065872138240, 536870912, 4, [], [(54001663, 33554432), (524221, 262144), (507901, 262144), (131071, 65536), (9343, 8192), (127, 64), (43, 32)]), (138139785853803844748209947749858897181930486547107678894044528585, 101444002, 276153298614402114779639297827661367449821747861871166880072335360, 67108864, 4, [], [(100650623, 67108864), (524287, 262144), (507901, 262144), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (123750224684400500051258371954977522071414585712852955672869074785, 114911079, 247387330008735227823426870970613308340465315792926253663398133760, 67108864, 4, [], [(90166183, 67108864), (524287, 262144), (507901, 262144), (131071, 65536), (9343, 8192), (127, 64), (103, 64)]), (92104082019858963997792440840522080748152964227594300633557251145, 204426299, 184123972936088398102493993794330916255660572881989262636251873280, 134217728, 4, [], [(67108351, 33554432), (524287, 262144), (507901, 262144), (262111, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (74115568689219961332948266516298547532788344727314231332163789385, 784273471, 148163389868965030591559128361541991739721463504582794888043560960, 536870912, 4, [], [(54001663, 33554432), (524287, 262144), (507901, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)]), (1372468264342525179881002303879022161461737664029239827895, 101045755, 2743681933004231695370704287214964185913261182184734064640, 67108864, 4, [], [(524287, 262144), (507901, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (7921484576154020327051428236230734441258976349764010223436703145, 7170529, 15835723248953295057903474321639695437145829477344034942961582080, 4194304, 3, [], [(4194271, 2097152), (699007, 524288), (524221, 262144), (253951, 131072), (9343, 8192), (103, 64)]), (12447533520065379649450058138989517839859109429101499186869750185, 9858085, 24883686514550516079895476279270674569402272975265043093095710720, 8388608, 4, [], [(8126431, 4194304), (566911, 524288), (524221, 262144), (131071, 65536), (9343, 8192), (127, 64)]), (1416568752575606057720695388947383203623606923347408514295, 12332262, 2831842422914940968554211920513018171749317001010521047040, 8388608, 4, [], [(524287, 262144), (524221, 262144), (253951, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (2423403139008559461770461890381431495872510451217026316695, 3319745, 4844586869621757837378296259769249654294531629719475978240, 2097152, 3, [], [(896927, 524288), (524221, 262144), (253951, 131072), (131071, 65536), (127, 64), (103, 64), (43, 32)]), (2171238357464202579752443307179711537618594623429570160315, 2687739, 4340488806511953405906986295325967004368822200666800783360, 2097152, 3, [], [(524287, 262144), (803497, 524288), (253951, 131072), (262111, 131072), (131071, 65536), (127, 64), (103, 64)]), (48286399340548988814594083585612633940471399707265815329322215443045515, 8537409, 96528649898000699357153899503996319329141061351599424609568510170890240, 8388608, 4, [], [(8126431, 4194304), (3145721, 2097152), (699007, 524288), (262111, 131072), (131071, 65536), (9343, 8192), (103, 64)]), (1888881738868943944613378940832098468041773612022986456765, 3583721, 3776034787469673261608903415220963267848633934177433026560, 2097152, 3, [], [(524287, 262144), (699007, 524288), (253951, 131072), (262111, 131072), (131071, 65536), (9343, 8192), (103, 64)]), (12449100678214946940834538546751078914629923076823205678876620195, 9834803, 24886819392052719982175947341977756425031339573035391328851066880, 8388608, 4, [], [(8126431, 4194304), (524287, 262144), (566911, 524288), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64)]), (2423708248126993414100637237200359342102874335322738075165, 1659873, 4845196807269157290314775399433637586272173619348986920960, 1048576, 3, [], [(896927, 524288), (524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (127, 64), (103, 64), (43, 32)]), (5941896841696071558161542881573605189532922446722529461986133705, 3319745, 11878355703708675511854882869135719012863340436688502975176376320, 2097152, 3, [], [(2097023, 1048576), (1048573, 524288), (253951, 131072), (262111, 131072), (131071, 65536), (9343, 8192), (103, 64)]), (2833491498040828144546599098614371511200841596264098897335, 3319745, 5664387104634317734014910115065787999023063368224923975680, 2097152, 3, [], [(1048573, 524288), (253951, 131072), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d82 C
  · exact d83 C
  · exact d84 C
  · exact d85 C
  · exact d86 C
  · exact d89 C
  · exact d93 C
  · exact d96 C
  · exact d98 C
  · exact d100 C
  · exact d106 C
  · exact d117 C
  · exact d118 C
  · exact d119 C
  · exact d120 C
  · exact d131 C
  · exact d132 C
  · exact d134 C
  · exact d135 C
  · exact d141 C
  · exact d144 C
  · exact d147 C
  · exact d149 C
  · exact d150 C

set_option maxHeartbeats 0 in
private theorem d152 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1027406 524288 3 [] [(524287, 262144), (566911, 524288), (524221, 262144), (780287, 524288), (131071, 65536), (9343, 8192), (31, 16)] 4932737718405568229621508491414474323509897521587822173219717120 2467499001557016768094983168887677808439085268025106693064061065 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d153 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 829937 524288 3 [] [(524287, 262144), (699007, 524288), (524221, 262144), (786431, 524288), (131071, 65536), (9343, 8192), (103, 64), (31, 16)] 6130004154911774110597602785447113722420066822944089690991493120 3066407579076901939205179928457215610817340026366887301366576265 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d154 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 135504025 134217728 4 [] [(67108351, 33554432), (1048573, 524288), (566911, 524288), (524221, 262144), (786431, 524288), (9343, 8192), (127, 64), (31, 16)] 349840376242191757964569882038355854199191855274361145065911342758902775152640 175000172500170545548878400945119324066755742273862650045690974765962494017435 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d155 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1924357 1048576 3 [] [(1048573, 524288), (896927, 524288), (699007, 524288), (524221, 262144), (131071, 65536), (103, 64), (31, 16)] 7330882506300214959108183111966108655409667571686400423306217411051520 3667119172159318910347368138224290151481067186327280527889756678199365 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d156 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 414969 262144 3 [] [(262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (31, 16), (43, 32)] 40572548250219243128335327542743735992320 20295708962294732218826858891420419440835 → False := by
  refine chunk_sound C [(2467499001557016768094983168887677808439085268025106693064061065, 1027406, 4932737718405568229621508491414474323509897521587822173219717120, 524288, 3, [], [(524287, 262144), (566911, 524288), (524221, 262144), (780287, 524288), (131071, 65536), (9343, 8192), (31, 16)]), (3066407579076901939205179928457215610817340026366887301366576265, 829937, 6130004154911774110597602785447113722420066822944089690991493120, 524288, 3, [], [(524287, 262144), (699007, 524288), (524221, 262144), (786431, 524288), (131071, 65536), (9343, 8192), (103, 64), (31, 16)]), (175000172500170545548878400945119324066755742273862650045690974765962494017435, 135504025, 349840376242191757964569882038355854199191855274361145065911342758902775152640, 134217728, 4, [], [(67108351, 33554432), (1048573, 524288), (566911, 524288), (524221, 262144), (786431, 524288), (9343, 8192), (127, 64), (31, 16)]), (3667119172159318910347368138224290151481067186327280527889756678199365, 1924357, 7330882506300214959108183111966108655409667571686400423306217411051520, 1048576, 3, [], [(1048573, 524288), (896927, 524288), (699007, 524288), (524221, 262144), (131071, 65536), (103, 64), (31, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d152 C
  · exact d153 C
  · exact d154 C
  · exact d155 C

set_option maxHeartbeats 0 in
private theorem d157 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1659873 1048576 3 [] [(1048447, 524288), (524287, 262144), (210943, 131072), (338581, 262144), (131071, 65536), (9343, 8192)] 6077055986084005405401828933871237759193895237816806277120 3039920676776967773272516423595987844478895602151262929695 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d158 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 829937 524288 3 [] [(524287, 262144), (210943, 131072), (338581, 262144), (131071, 65536), (8191, 4096), (9343, 8192)] 5796239762090256651166132162845689780698609027645440 2899450975373068713318380827639344520494498627161185 → False := by
  refine chunk_sound C [(3039920676776967773272516423595987844478895602151262929695, 1659873, 6077055986084005405401828933871237759193895237816806277120, 1048576, 3, [], [(1048447, 524288), (524287, 262144), (210943, 131072), (338581, 262144), (131071, 65536), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d157 C

set_option maxHeartbeats 0 in
private theorem d159 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 829937 524288 3 [] [(780287, 524288), (253951, 131072), (210943, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (43, 32)] 6470221129775170215255217298060304871477517054115840 3236595277339855563052361253154486912097763031233635 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d160 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 7453235 4194304 3 [] [(2096893, 1048576), (786431, 524288), (253951, 131072), (210943, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)] 14336685056056592188487062352820427520977448889653169824590725120 7171622158233993188731428828142981422017494907227343911466024105 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d161 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1659873 1048576 3 [] [(1048447, 524288), (786431, 524288), (253951, 131072), (210943, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)] 6837105288134065045008027278832610289779764208230444564480 3420118317069108051164951587011345558413087795718400467485 → False := by
  refine chunk_sound C [(7171622158233993188731428828142981422017494907227343911466024105, 7453235, 14336685056056592188487062352820427520977448889653169824590725120, 4194304, 3, [], [(2096893, 1048576), (786431, 524288), (253951, 131072), (210943, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d160 C

set_option maxHeartbeats 0 in
private theorem d162 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 41739163 33554432 4 [] [(1048447, 524288), (507901, 262144), (210943, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)] 4415613110928685384737227212236582986704154715078556385280 2208816175046147784477888175815360051248699128764216206935 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d163 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 20869582 16777216 4 [] [(1048447, 524288), (507901, 262144), (210943, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)] 4415613110928685384737227212236582986704154715078556385280 2208816175046147784477888175815360051248699128764216206935 → False := by
  refine chunk_sound C [(2208816175046147784477888175815360051248699128764216206935, 41739163, 4415613110928685384737227212236582986704154715078556385280, 33554432, 4, [], [(1048447, 524288), (507901, 262144), (210943, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d162 C

set_option maxHeartbeats 0 in
private theorem d164 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1659873 1048576 3 [] [(1048447, 524288), (803497, 524288), (253951, 131072), (210943, 131072), (131071, 65536), (127, 64)] 6985474172980175012631556069040228147656073229198132510720 3494336829817335674441731194864972416077495425023107711195 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d165 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1705895 1048576 3 [] [(1048447, 524288), (699007, 524288), (253951, 131072), (210943, 131072), (131071, 65536), (9343, 8192)] 6077055986084005405401828933871237759193895237816806277120 3039919133985722856195469550389086423029683800386469958045 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d166 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 605851899 536870912 4 [] [(306151423, 268435456), (33554167, 16777216), (1265657, 1048576), (524287, 262144), (253951, 131072), (8191, 4096), (127, 64), (43, 32)] 237077222976008948774521010078153524049686300989009359974142188073608100582522880 118592813152194470518931978949981555907119859746555944486668220328828323928251645 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d167 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 252801420 134217728 4 [] [(32505727, 16777216), (4194271, 2097152), (1265657, 1048576), (524287, 262144), (8191, 4096), (9343, 8192), (127, 64), (43, 32)] 750182571016170006248261269373476683135722012419884690313996444127723520 375262796496621202545979679930980420049707105526721018768134419041974315 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d168 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 28802272 16777216 4 [] [(4194271, 2097152), (1265657, 1048576), (524287, 262144), (253951, 131072), (8191, 4096), (9343, 8192), (127, 64), (43, 32)] 23078473154521258722409209520656688050048348783940008675209379840 11544513263666467221175507932217003485253755608257000951498005845 → False := by
  refine chunk_sound C [(118592813152194470518931978949981555907119859746555944486668220328828323928251645, 605851899, 237077222976008948774521010078153524049686300989009359974142188073608100582522880, 536870912, 4, [], [(306151423, 268435456), (33554167, 16777216), (1265657, 1048576), (524287, 262144), (253951, 131072), (8191, 4096), (127, 64), (43, 32)]), (375262796496621202545979679930980420049707105526721018768134419041974315, 252801420, 750182571016170006248261269373476683135722012419884690313996444127723520, 134217728, 4, [], [(32505727, 16777216), (4194271, 2097152), (1265657, 1048576), (524287, 262144), (8191, 4096), (9343, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d166 C
  · exact d167 C

set_option maxHeartbeats 0 in
private theorem d169 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 14644505 8388608 4 [] [(8126431, 4194304), (1265657, 1048576), (524287, 262144), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (43, 32)] 44714706808247653362029290743034588787739684766503262682653655040 22367579602217012893693446155747722512368457460513054234998857045 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d170 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 7322253 4194304 3 [] [(1265657, 1048576), (524287, 262144), (253951, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (43, 32)] 5502378757152912048243225408523025700299920649862481182720 2752448104489783140187057043337686927061640892602552613195 → False := by
  refine chunk_sound C [(22367579602217012893693446155747722512368457460513054234998857045, 14644505, 44714706808247653362029290743034588787739684766503262682653655040, 8388608, 4, [], [(8126431, 4194304), (1265657, 1048576), (524287, 262144), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d169 C

set_option maxHeartbeats 0 in
private theorem d171 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 316746741 268435456 4 [] [(290257567, 268435456), (195034351, 134217728), (67108351, 33554432), (1048573, 524288), (8191, 4096), (9343, 8192), (127, 64)] 211103581054414766222599018246722975405331830617840846848030137817360129341636735884328960 105600054234211948835618822220706938190069023018141447782371092988582572987637503587107895 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d172 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 158373371 134217728 4 [] [(67108351, 33554432), (12189647, 8388608), (1048573, 524288), (210943, 131072), (8191, 4096), (9343, 8192), (127, 64), (43, 32)] 3729073442686931768922241137520675915021387642401824991876044748604047360 1865389299413966917930831071303423300457708406979816308020397699327856935 → False := by
  refine chunk_sound C [(105600054234211948835618822220706938190069023018141447782371092988582572987637503587107895, 316746741, 211103581054414766222599018246722975405331830617840846848030137817360129341636735884328960, 268435456, 4, [], [(290257567, 268435456), (195034351, 134217728), (67108351, 33554432), (1048573, 524288), (8191, 4096), (9343, 8192), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d171 C

set_option maxHeartbeats 0 in
private theorem d173 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 36324458 33554432 4 [] [(12189647, 8388608), (1048573, 524288), (210943, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (43, 32)] 55567948422976200770393544122804206472264251734297170520236359680 27796679125880576590696306504438222605972070554673833484902612185 → False := by
  refine chunk_sound C [(1865389299413966917930831071303423300457708406979816308020397699327856935, 158373371, 3729073442686931768922241137520675915021387642401824991876044748604047360, 134217728, 4, [], [(67108351, 33554432), (12189647, 8388608), (1048573, 524288), (210943, 131072), (8191, 4096), (9343, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d172 C

set_option maxHeartbeats 0 in
private theorem d174 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1965042937 1073741824 4 [] [(32505727, 16777216), (12855967, 8388608), (1048573, 524288), (210943, 131072), (131071, 65536), (8191, 4096), (127, 64)] 1905012711337153338308679335064957196460858954240183804529871979953520640 952941887665296935188840801870908148087925289248558884559957305404680695 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d175 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 49617797 33554432 4 [] [(11184127, 8388608), (1048573, 524288), (253951, 131072), (210943, 131072), (131071, 65536), (8191, 4096), (9343, 8192)] 50984166881600188157178944612928114423339528854369014194351636480 25503740142934192878889315693601557557775265808471122853024652585 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d176 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 18253755 16777216 4 [] [(1048573, 524288), (253951, 131072), (210943, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (43, 32)] 4558617970180615615019690816568633193695523589712940892160 2280351442981127885876950046579545954527811228222920112855 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d177 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 9126878 8388608 4 [] [(1048573, 524288), (253951, 131072), (210943, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (43, 32)] 4558617970180615615019690816568633193695523589712940892160 2280351442981127885876950046579545954527811228222920112855 → False := by
  refine chunk_sound C [(27796679125880576590696306504438222605972070554673833484902612185, 36324458, 55567948422976200770393544122804206472264251734297170520236359680, 33554432, 4, [], [(12189647, 8388608), (1048573, 524288), (210943, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (43, 32)]), (952941887665296935188840801870908148087925289248558884559957305404680695, 1965042937, 1905012711337153338308679335064957196460858954240183804529871979953520640, 1073741824, 4, [], [(32505727, 16777216), (12855967, 8388608), (1048573, 524288), (210943, 131072), (131071, 65536), (8191, 4096), (127, 64)]), (25503740142934192878889315693601557557775265808471122853024652585, 49617797, 50984166881600188157178944612928114423339528854369014194351636480, 33554432, 4, [], [(11184127, 8388608), (1048573, 524288), (253951, 131072), (210943, 131072), (131071, 65536), (8191, 4096), (9343, 8192)]), (2280351442981127885876950046579545954527811228222920112855, 18253755, 4558617970180615615019690816568633193695523589712940892160, 16777216, 4, [], [(1048573, 524288), (253951, 131072), (210943, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d173 C
  · exact d174 C
  · exact d175 C
  · exact d176 C

set_option maxHeartbeats 0 in
private theorem d178 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 159823873 134217728 4 [] [(67108351, 33554432), (12189647, 8388608), (1048447, 524288), (524287, 262144), (210943, 131072), (9343, 8192), (127, 64), (43, 32)] 3728625345314902180735919330587328716668870133057760929683985455088926720 1865165148065681047675103253864881366480905960932398095979070514563309965 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d179 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1092090904 1073741824 4 [] [(306151423, 268435456), (67108351, 33554432), (32505727, 16777216), (16777183, 8388608), (1048447, 524288), (210943, 131072), (127, 64), (43, 32)] 51070820002841761155728035689625654754936040071164943938749996513448883288485430789406720 25547086023899855601108079720388204902129794409355072491107752388519478084674094157889085 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d180 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 239118197 134217728 4 [] [(67108351, 33554432), (32505727, 16777216), (16777183, 8388608), (1048447, 524288), (210943, 131072), (9343, 8192), (127, 64), (43, 32)] 166815555961097738208554064049121178528100003451772100654184762222268426517217280 83445916316710556661721215388204172750586216969355953282986218190857398316499395 → False := by
  refine chunk_sound C [(25547086023899855601108079720388204902129794409355072491107752388519478084674094157889085, 1092090904, 51070820002841761155728035689625654754936040071164943938749996513448883288485430789406720, 1073741824, 4, [], [(306151423, 268435456), (67108351, 33554432), (32505727, 16777216), (16777183, 8388608), (1048447, 524288), (210943, 131072), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d179 C

set_option maxHeartbeats 0 in
private theorem d181 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 52401819 33554432 4 [] [(32505727, 16777216), (16777183, 8388608), (1048447, 524288), (210943, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)] 2485764453895362207800216343401208519143787101965670393070966222241136640 1243450555307349999729857993205706585616836524106455145693957197530563645 → False := by
  refine chunk_sound C [(83445916316710556661721215388204172750586216969355953282986218190857398316499395, 239118197, 166815555961097738208554064049121178528100003451772100654184762222268426517217280, 134217728, 4, [], [(67108351, 33554432), (32505727, 16777216), (16777183, 8388608), (1048447, 524288), (210943, 131072), (9343, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d180 C

set_option maxHeartbeats 0 in
private theorem d182 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 40122681 33554432 4 [] [(16777183, 8388608), (1048447, 524288), (253951, 131072), (210943, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)] 76471582297598817285378636755996005354618949065397655240053882880 38253276270589179553801642190796304467112411425422207775693101635 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d183 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2285622721 2147483648 5 [] [(2147483647, 1073741824), (32505727, 16777216), (12855967, 8388608), (1048447, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (127, 64)] 4090492061170920646902397009306896159677537429713182076232220836129819491502653440 2046181214850881290972705101736942714328681639265245655799495862733810015571522435 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d184 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 9136435 8388608 4 [] [(1048447, 524288), (524287, 262144), (253951, 131072), (210943, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)] 4558070192089376696672018185888406859853176138820296376320 2280077428409118476790867822732594885989645068866579554845 → False := by
  refine chunk_sound C [(1865165148065681047675103253864881366480905960932398095979070514563309965, 159823873, 3728625345314902180735919330587328716668870133057760929683985455088926720, 134217728, 4, [], [(67108351, 33554432), (12189647, 8388608), (1048447, 524288), (524287, 262144), (210943, 131072), (9343, 8192), (127, 64), (43, 32)]), (1243450555307349999729857993205706585616836524106455145693957197530563645, 52401819, 2485764453895362207800216343401208519143787101965670393070966222241136640, 33554432, 4, [], [(32505727, 16777216), (16777183, 8388608), (1048447, 524288), (210943, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)]), (38253276270589179553801642190796304467112411425422207775693101635, 40122681, 76471582297598817285378636755996005354618949065397655240053882880, 33554432, 4, [], [(16777183, 8388608), (1048447, 524288), (253951, 131072), (210943, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)]), (2046181214850881290972705101736942714328681639265245655799495862733810015571522435, 2285622721, 4090492061170920646902397009306896159677537429713182076232220836129819491502653440, 2147483648, 5, [], [(2147483647, 1073741824), (32505727, 16777216), (12855967, 8388608), (1048447, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d178 C
  · exact d181 C
  · exact d182 C
  · exact d183 C

set_option maxHeartbeats 0 in
private theorem d185 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 7524145 4194304 3 [] [(4194271, 2097152), (2097023, 1048576), (524287, 262144), (253951, 131072), (210943, 131072), (8191, 4096), (9343, 8192)] 38237906360475569269977711345280929446552377151089008841347563520 19127701926915148489323037102897149306373912005301531857614821955 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d186 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1881037 1048576 3 [] [(524287, 262144), (253951, 131072), (210943, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (43, 32)] 4347445168562844029147862541478840018630562640035840 2174718825471500683192252753579909033064756796353635 → False := by
  refine chunk_sound C [(19127701926915148489323037102897149306373912005301531857614821955, 7524145, 38237906360475569269977711345280929446552377151089008841347563520, 4194304, 3, [], [(4194271, 2097152), (2097023, 1048576), (524287, 262144), (253951, 131072), (210943, 131072), (8191, 4096), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d185 C

set_option maxHeartbeats 0 in
private theorem d187 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 43095449 33554432 4 [] [(8126431, 4194304), (3587707, 2097152), (2096893, 1048576), (210943, 131072), (131071, 65536), (127, 64), (43, 32)] 476718652420898148595242123233495206250235271680408158045857380359079859322880 238468320919162962001208321143719024605132127135478037808084508172201014656845 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d188 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3319745 2097152 3 [] [(2096893, 1048576), (896927, 524288), (253951, 131072), (210943, 131072), (131071, 65536), (127, 64), (43, 32)] 16351031308439543556766921821582184366271033322269234090716692480 8179257363352081503385947736724264300244885634791481887768267785 → False := by
  refine chunk_sound C [(238468320919162962001208321143719024605132127135478037808084508172201014656845, 43095449, 476718652420898148595242123233495206250235271680408158045857380359079859322880, 33554432, 4, [], [(8126431, 4194304), (3587707, 2097152), (2096893, 1048576), (210943, 131072), (131071, 65536), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d187 C

set_option maxHeartbeats 0 in
private theorem d189 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 829937 524288 3 [] [(253951, 131072), (210943, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (43, 32)] 8292093598485649164481854517896347081433415680 4147954890110761249453548826463194839972680605 → False := by
  refine chunk_sound C [(8179257363352081503385947736724264300244885634791481887768267785, 3319745, 16351031308439543556766921821582184366271033322269234090716692480, 2097152, 3, [], [(2096893, 1048576), (896927, 524288), (253951, 131072), (210943, 131072), (131071, 65536), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d188 C

set_option maxHeartbeats 0 in
private theorem d190 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 414969 262144 3 [] [(253951, 131072), (210943, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (43, 32)] 8292093598485649164481854517896347081433415680 4147954890110761249453548826463194839972680605 → False := by
  refine chunk_sound C [(3236595277339855563052361253154486912097763031233635, 829937, 6470221129775170215255217298060304871477517054115840, 524288, 3, [], [(780287, 524288), (253951, 131072), (210943, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (43, 32)]), (3420118317069108051164951587011345558413087795718400467485, 1659873, 6837105288134065045008027278832610289779764208230444564480, 1048576, 3, [], [(1048447, 524288), (786431, 524288), (253951, 131072), (210943, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)]), (2208816175046147784477888175815360051248699128764216206935, 20869582, 4415613110928685384737227212236582986704154715078556385280, 16777216, 4, [], [(1048447, 524288), (507901, 262144), (210943, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)]), (3494336829817335674441731194864972416077495425023107711195, 1659873, 6985474172980175012631556069040228147656073229198132510720, 1048576, 3, [], [(1048447, 524288), (803497, 524288), (253951, 131072), (210943, 131072), (131071, 65536), (127, 64)]), (3039919133985722856195469550389086423029683800386469958045, 1705895, 6077055986084005405401828933871237759193895237816806277120, 1048576, 3, [], [(1048447, 524288), (699007, 524288), (253951, 131072), (210943, 131072), (131071, 65536), (9343, 8192)]), (11544513263666467221175507932217003485253755608257000951498005845, 28802272, 23078473154521258722409209520656688050048348783940008675209379840, 16777216, 4, [], [(4194271, 2097152), (1265657, 1048576), (524287, 262144), (253951, 131072), (8191, 4096), (9343, 8192), (127, 64), (43, 32)]), (2752448104489783140187057043337686927061640892602552613195, 7322253, 5502378757152912048243225408523025700299920649862481182720, 4194304, 3, [], [(1265657, 1048576), (524287, 262144), (253951, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (43, 32)]), (2280351442981127885876950046579545954527811228222920112855, 9126878, 4558617970180615615019690816568633193695523589712940892160, 8388608, 4, [], [(1048573, 524288), (253951, 131072), (210943, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (43, 32)]), (2280077428409118476790867822732594885989645068866579554845, 9136435, 4558070192089376696672018185888406859853176138820296376320, 8388608, 4, [], [(1048447, 524288), (524287, 262144), (253951, 131072), (210943, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)]), (2174718825471500683192252753579909033064756796353635, 1881037, 4347445168562844029147862541478840018630562640035840, 1048576, 3, [], [(524287, 262144), (253951, 131072), (210943, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (43, 32)]), (4147954890110761249453548826463194839972680605, 829937, 8292093598485649164481854517896347081433415680, 524288, 3, [], [(253951, 131072), (210943, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d159 C
  · exact d161 C
  · exact d163 C
  · exact d164 C
  · exact d165 C
  · exact d168 C
  · exact d170 C
  · exact d177 C
  · exact d184 C
  · exact d186 C
  · exact d189 C

set_option maxHeartbeats 0 in
private theorem d191 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 829937 524288 3 [] [(524287, 262144), (699007, 524288), (210943, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (31, 16)] 11966430476573433086278466400713682127893902508687360 5985972420019441853177057859672265411341150276820195 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d192 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 829937 524288 3 [] [(524287, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (31, 16), (43, 32)] 17119160977518759565381893198237619781023825920 8563537160599882194566088550861815992316457885 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d193 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 414969 262144 3 [] [(210943, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (31, 16), (43, 32)] 32652208285367507105602060696101417123840 16333682049335349140005547631091016928355 → False := by
  refine chunk_sound C [(5985972420019441853177057859672265411341150276820195, 829937, 11966430476573433086278466400713682127893902508687360, 524288, 3, [], [(524287, 262144), (699007, 524288), (210943, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (31, 16)]), (8563537160599882194566088550861815992316457885, 829937, 17119160977518759565381893198237619781023825920, 524288, 3, [], [(524287, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (31, 16), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d191 C
  · exact d192 C

set_option maxHeartbeats 0 in
private theorem d194 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 829937 524288 3 [] [(524287, 262144), (507901, 262144), (780287, 524288), (131071, 65536), (8191, 4096), (9343, 8192), (103, 64), (43, 32)] 8167737792012597443525729866859930009682451552483525263360 4085746666790161210455904730006945779843253036508896832215 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d195 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 7377779 4194304 3 [] [(4194271, 2097152), (2096893, 1048576), (1048573, 524288), (566911, 524288), (780287, 524288), (253951, 131072), (9343, 8192)] 88148832147854248818906115000727101541772019692596292490899825902921197282928885760 44094574961471007697542950179463993450069276697664282354384920193172750433656785445 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d196 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 8418591511 4294967296 5 [] [(2147483647, 1073741824), (2147477503, 1073741824), (1082128351, 1073741824), (306151423, 268435456), (1048447, 524288), (507901, 262144), (131071, 65536), (127, 64), (103, 64)] 314155636812849651706533808597218110730760180187102796395432502289204540755394645464516110157684570208784948920320 157149641863240452668732695286149735267484216327111822796802318232983373280919150432494142802920303382121378192155 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d197 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1911134045 1073741824 4 [] [(1082128351, 1073741824), (306151423, 268435456), (1048447, 524288), (1048573, 524288), (507901, 262144), (131071, 65536), (127, 64), (103, 64)] 68121839684358420856159028895564201624922413689110183496247624433785515069973247739774852136960 34076494148056804100189617462896939574124368115757781032730476689281169201550089958249453916955 → False := by
  refine chunk_sound C [(157149641863240452668732695286149735267484216327111822796802318232983373280919150432494142802920303382121378192155, 8418591511, 314155636812849651706533808597218110730760180187102796395432502289204540755394645464516110157684570208784948920320, 4294967296, 5, [], [(2147483647, 1073741824), (2147477503, 1073741824), (1082128351, 1073741824), (306151423, 268435456), (1048447, 524288), (507901, 262144), (131071, 65536), (127, 64), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d196 C

set_option maxHeartbeats 0 in
private theorem d198 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 955567023 536870912 4 [] [(306151423, 268435456), (33816511, 33554432), (1048447, 524288), (1048573, 524288), (507901, 262144), (131071, 65536), (127, 64), (103, 64)] 62951718766498431838665131745447698633925464036922473588648405021907710879359020564480 31490251703105784445148149956286414285179714430897283674190028396438500853537003355205 → False := by
  refine chunk_sound C [(34076494148056804100189617462896939574124368115757781032730476689281169201550089958249453916955, 1911134045, 68121839684358420856159028895564201624922413689110183496247624433785515069973247739774852136960, 1073741824, 4, [], [(1082128351, 1073741824), (306151423, 268435456), (1048447, 524288), (1048573, 524288), (507901, 262144), (131071, 65536), (127, 64), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d197 C

set_option maxHeartbeats 0 in
private theorem d199 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 186589595 134217728 4 [] [(33816511, 33554432), (1048447, 524288), (1048573, 524288), (507901, 262144), (131071, 65536), (9343, 8192), (127, 64), (103, 64)] 205622818747687522886273204940074682239353111867029805448980714268726415851520 102858420171725886262328919360555819742767337817983239209670530900777491579835 → False := by
  refine chunk_sound C [(31490251703105784445148149956286414285179714430897283674190028396438500853537003355205, 955567023, 62951718766498431838665131745447698633925464036922473588648405021907710879359020564480, 536870912, 4, [], [(306151423, 268435456), (33816511, 33554432), (1048447, 524288), (1048573, 524288), (507901, 262144), (131071, 65536), (127, 64), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d198 C

set_option maxHeartbeats 0 in
private theorem d200 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 28628105 16777216 4 [] [(1048447, 524288), (1048573, 524288), (507901, 262144), (528383, 524288), (131071, 65536), (9343, 8192), (127, 64), (103, 64)] 6080544875464610983127804693165122477426208589077129109264158121000960 3041662700558490089717680199490592620355403838615498778382859512052485 → False := by
  refine chunk_sound C [(102858420171725886262328919360555819742767337817983239209670530900777491579835, 186589595, 205622818747687522886273204940074682239353111867029805448980714268726415851520, 134217728, 4, [], [(33816511, 33554432), (1048447, 524288), (1048573, 524288), (507901, 262144), (131071, 65536), (9343, 8192), (127, 64), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d199 C

set_option maxHeartbeats 0 in
private theorem d201 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 829937 524288 3 [] [(524287, 262144), (507901, 262144), (528383, 524288), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (103, 64)] 5530909056008530552308761957086251817580242783571521044480 2766724398892440539012340727136630537213765664671691870935 → False := by
  refine chunk_sound C [(3041662700558490089717680199490592620355403838615498778382859512052485, 28628105, 6080544875464610983127804693165122477426208589077129109264158121000960, 16777216, 4, [], [(1048447, 524288), (1048573, 524288), (507901, 262144), (528383, 524288), (131071, 65536), (9343, 8192), (127, 64), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d200 C

set_option maxHeartbeats 0 in
private theorem d202 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 829937 524288 3 [] [(524287, 262144), (803497, 524288), (507901, 262144), (786431, 524288), (131071, 65536), (8191, 4096), (127, 64), (103, 64)] 6614436263716825721628257659527276893651482665844316303177809920 3308734712335382329589465871763812612937618314705278801769221615 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d203 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 5582840 4194304 3 [] [(1048573, 524288), (699007, 524288), (507901, 262144), (786431, 524288), (131071, 65536), (8191, 4096), (9343, 8192), (103, 64)] 6033777163688970586114369008185339457516813992433024710059709096263680 3018268586849759455885627793998642524839646119382473234130863097738245 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d204 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 882771 524288 3 [] [(524287, 262144), (699007, 524288), (507901, 262144), (786431, 524288), (131071, 65536), (8191, 4096), (9343, 8192), (103, 64)] 5754269287326379050133198999961223010981403308143273350340280320 2878453466615828803417242093777583940116373508933067353566097065 → False := by
  refine chunk_sound C [(3018268586849759455885627793998642524839646119382473234130863097738245, 5582840, 6033777163688970586114369008185339457516813992433024710059709096263680, 4194304, 3, [], [(1048573, 524288), (699007, 524288), (507901, 262144), (786431, 524288), (131071, 65536), (8191, 4096), (9343, 8192), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d203 C

set_option maxHeartbeats 0 in
private theorem d205 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 192844798 134217728 4 [] [(67108351, 33554432), (6291437, 4194304), (2096893, 1048576), (507901, 262144), (786431, 524288), (9343, 8192), (127, 64), (103, 64), (43, 32)] 8012296059799492536796658613009010823413790747398553693335148348513100759900437083607531520 4007979851337012189979213991308311848375328515086510575614884844462610571826174934468244195 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d206 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 11171125 8388608 4 [] [(2096893, 1048576), (1048573, 524288), (507901, 262144), (786431, 524288), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)] 18977128284416729276807136586820147099058831230785931261680160117548929515520 9492904462758130670213752544851819680186607228356439229639292496235508799985 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d207 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1659873 1048576 3 [] [(1048447, 524288), (1048573, 524288), (507901, 262144), (786431, 524288), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)] 9050113303017095416748360473548089268727380225603168906811770226606080 4527128691238957195342705872379668242579190844910274024301331778128645 → False := by
  refine chunk_sound C [(4007979851337012189979213991308311848375328515086510575614884844462610571826174934468244195, 192844798, 8012296059799492536796658613009010823413790747398553693335148348513100759900437083607531520, 134217728, 4, [], [(67108351, 33554432), (6291437, 4194304), (2096893, 1048576), (507901, 262144), (786431, 524288), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (9492904462758130670213752544851819680186607228356439229639292496235508799985, 11171125, 18977128284416729276807136586820147099058831230785931261680160117548929515520, 8388608, 4, [], [(2096893, 1048576), (1048573, 524288), (507901, 262144), (786431, 524288), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d205 C
  · exact d206 C

set_option maxHeartbeats 0 in
private theorem d208 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 829937 524288 3 [] [(524287, 262144), (507901, 262144), (786431, 524288), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (43, 32)] 8232050688012696635994436401244653868026407863920403415040 4117917941616934885369162388613538834541533216309804270295 → False := by
  refine chunk_sound C [(4527128691238957195342705872379668242579190844910274024301331778128645, 1659873, 9050113303017095416748360473548089268727380225603168906811770226606080, 1048576, 3, [], [(1048447, 524288), (1048573, 524288), (507901, 262144), (786431, 524288), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d207 C

set_option maxHeartbeats 0 in
private theorem d209 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 829937 524288 3 [] [(524287, 262144), (699007, 524288), (786431, 524288), (253951, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (103, 64)] 11329487356471089009559322467643803353759983831808642908160 5667351445686913007490125228691386589347871945385158433565 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d210 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 281003553 268435456 4 [] [(65011447, 33554432), (4194271, 2097152), (2096893, 1048576), (1048573, 524288), (566911, 524288), (786431, 524288), (9343, 8192), (127, 64)] 46936700452359189435187096273562141930098423196071528115496132509407374884813946218625392223191040 23479081234726961917674088863328720255555002590417999523084983381763422913510154058837294996427245 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d211 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 829937 524288 3 [] [(524287, 262144), (566911, 524288), (786431, 524288), (253951, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64)] 9188481871783639117989056804467021617616364839970789130240 4596354364728555708296532629176335376832837771911076073245 → False := by
  refine chunk_sound C [(23479081234726961917674088863328720255555002590417999523084983381763422913510154058837294996427245, 281003553, 46936700452359189435187096273562141930098423196071528115496132509407374884813946218625392223191040, 268435456, 4, [], [(65011447, 33554432), (4194271, 2097152), (2096893, 1048576), (1048573, 524288), (566911, 524288), (786431, 524288), (9343, 8192), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d210 C

set_option maxHeartbeats 0 in
private theorem d212 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 4853412 4194304 3 [] [(2096893, 1048576), (1048573, 524288), (803497, 524288), (507901, 262144), (131071, 65536), (127, 64), (103, 64)] 19388942238200217107716853629095477490488144907981916042197526669985872609280 9698905888899051180745341331319343410382981276377347601630000092630812638695 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d213 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 392275867 268435456 4 [] [(67108351, 33554432), (2096893, 1048576), (1048573, 524288), (699007, 524288), (507901, 262144), (9343, 8192), (103, 64)] 1131952066787001129743629996488149684649805126059593500928221161401331966585612533760 566234827333642719318930840470924977419111587000615095976084357481848575166539761295 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d214 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 50000681 33554432 4 [] [(2096893, 1048576), (1048573, 524288), (699007, 524288), (507901, 262144), (131071, 65536), (9343, 8192), (103, 64)] 16867528899934856539818322412211071501946659725150060322271379297189893242880 8437620935338475524736568783681258647215330726880997209662987509287012210545 → False := by
  refine chunk_sound C [(566234827333642719318930840470924977419111587000615095976084357481848575166539761295, 392275867, 1131952066787001129743629996488149684649805126059593500928221161401331966585612533760, 268435456, 4, [], [(67108351, 33554432), (2096893, 1048576), (1048573, 524288), (699007, 524288), (507901, 262144), (9343, 8192), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d213 C

set_option maxHeartbeats 0 in
private theorem d215 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 8049977 4194304 3 [] [(7698631, 4194304), (4194271, 2097152), (1048447, 524288), (1048573, 524288), (699007, 524288), (507901, 262144)] 259743768754898437924152987916996423729421305310569478990057232752390533348935598080 129931284661952162562249013872318728072337064560876504507823654293227333963161557565 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d216 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 4024989 2097152 3 [] [(1048447, 524288), (1048573, 524288), (699007, 524288), (507901, 262144), (131071, 65536), (9343, 8192), (103, 64)] 8044054158166724946429491625333026610761755112633285384130709180907520 4023868139832826722554068702447506213819842370059415148823992215762565 → False := by
  refine chunk_sound C [(129931284661952162562249013872318728072337064560876504507823654293227333963161557565, 8049977, 259743768754898437924152987916996423729421305310569478990057232752390533348935598080, 4194304, 3, [], [(7698631, 4194304), (4194271, 2097152), (1048447, 524288), (1048573, 524288), (699007, 524288), (507901, 262144)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d215 C

set_option maxHeartbeats 0 in
private theorem d217 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 829937 524288 3 [] [(524287, 262144), (699007, 524288), (507901, 262144), (131071, 65536), (8191, 4096), (9343, 8192), (103, 64)] 7316931772011285209825133005728687300340529515766491381760 3660147510227634469415933621357225160397254824559392182615 → False := by
  refine chunk_sound C [(8437620935338475524736568783681258647215330726880997209662987509287012210545, 50000681, 16867528899934856539818322412211071501946659725150060322271379297189893242880, 33554432, 4, [], [(2096893, 1048576), (1048573, 524288), (699007, 524288), (507901, 262144), (131071, 65536), (9343, 8192), (103, 64)]), (4023868139832826722554068702447506213819842370059415148823992215762565, 4024989, 8044054158166724946429491625333026610761755112633285384130709180907520, 2097152, 3, [], [(1048447, 524288), (1048573, 524288), (699007, 524288), (507901, 262144), (131071, 65536), (9343, 8192), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d214 C
  · exact d216 C

set_option maxHeartbeats 0 in
private theorem d218 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 218034002 134217728 4 [] [(6290681, 4194304), (1048573, 524288), (566911, 524288), (507901, 262144), (131071, 65536), (9343, 8192), (127, 64)] 41039893150235202132313871065930874756704865000561957791983119707336039464960 20529329360895146309188690609501567808749928740000908049401457504071819306845 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d219 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 861818808 536870912 4 [] [(290258431, 268435456), (6291437, 4194304), (1048447, 524288), (507901, 262144), (131071, 65536), (9343, 8192), (127, 64)] 11913606613611628091907809782271321580812381316959955426774579025542370426205220372480 5959527046371446264322245685292284076781451978762484194588322997741027171101149890015 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d220 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 829937 524288 3 [] [(524287, 262144), (566911, 524288), (507901, 262144), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64)] 5934204508009152571747942516457124345945468819873611120640 2968465101452000458780893961315474484384230958839882263895 → False := by
  refine chunk_sound C [(20529329360895146309188690609501567808749928740000908049401457504071819306845, 218034002, 41039893150235202132313871065930874756704865000561957791983119707336039464960, 134217728, 4, [], [(6290681, 4194304), (1048573, 524288), (566911, 524288), (507901, 262144), (131071, 65536), (9343, 8192), (127, 64)]), (5959527046371446264322245685292284076781451978762484194588322997741027171101149890015, 861818808, 11913606613611628091907809782271321580812381316959955426774579025542370426205220372480, 536870912, 4, [], [(290258431, 268435456), (6291437, 4194304), (1048447, 524288), (507901, 262144), (131071, 65536), (9343, 8192), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d218 C
  · exact d219 C

set_option maxHeartbeats 0 in
private theorem d221 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3319745 2097152 3 [] [(2096893, 1048576), (1048573, 524288), (896927, 524288), (507901, 262144), (131071, 65536), (127, 64), (103, 64), (43, 32)] 21643470405432800492335092423176346966126301292630976047104215817658648494080 10826687047011450295884585461148286461610405822644397243906562305874293105745 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d222 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 829937 524288 3 [] [(524287, 262144), (507901, 262144), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (43, 32)] 10467593750016144607536870830846982152336639231262720 5236210095503527817913030372166838329798206347803945 → False := by
  refine chunk_sound C [(10826687047011450295884585461148286461610405822644397243906562305874293105745, 3319745, 21643470405432800492335092423176346966126301292630976047104215817658648494080, 2097152, 3, [], [(2096893, 1048576), (1048573, 524288), (896927, 524288), (507901, 262144), (131071, 65536), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d221 C

set_option maxHeartbeats 0 in
private theorem d223 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 829937 524288 3 [] [(524287, 262144), (699007, 524288), (253951, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (103, 64)] 14406188146554424298043978967849481396687804961914880 7206419184501771938657206072359032883174584859174115 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d224 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 829937 524288 3 [] [(524287, 262144), (566911, 524288), (253951, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64)] 11683758890512643328334880580224382550069637095096320 5844574240751643447799657731163109512255795831943395 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d225 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 414969 262144 3 [] [(253951, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (43, 32)] 39309454634811367777618014818607531294720 19663866021203648613386312067540495963235 → False := by
  refine chunk_sound C [(4085746666790161210455904730006945779843253036508896832215, 829937, 8167737792012597443525729866859930009682451552483525263360, 524288, 3, [], [(524287, 262144), (507901, 262144), (780287, 524288), (131071, 65536), (8191, 4096), (9343, 8192), (103, 64), (43, 32)]), (44094574961471007697542950179463993450069276697664282354384920193172750433656785445, 7377779, 88148832147854248818906115000727101541772019692596292490899825902921197282928885760, 4194304, 3, [], [(4194271, 2097152), (2096893, 1048576), (1048573, 524288), (566911, 524288), (780287, 524288), (253951, 131072), (9343, 8192)]), (2766724398892440539012340727136630537213765664671691870935, 829937, 5530909056008530552308761957086251817580242783571521044480, 524288, 3, [], [(524287, 262144), (507901, 262144), (528383, 524288), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (103, 64)]), (3308734712335382329589465871763812612937618314705278801769221615, 829937, 6614436263716825721628257659527276893651482665844316303177809920, 524288, 3, [], [(524287, 262144), (803497, 524288), (507901, 262144), (786431, 524288), (131071, 65536), (8191, 4096), (127, 64), (103, 64)]), (2878453466615828803417242093777583940116373508933067353566097065, 882771, 5754269287326379050133198999961223010981403308143273350340280320, 524288, 3, [], [(524287, 262144), (699007, 524288), (507901, 262144), (786431, 524288), (131071, 65536), (8191, 4096), (9343, 8192), (103, 64)]), (4117917941616934885369162388613538834541533216309804270295, 829937, 8232050688012696635994436401244653868026407863920403415040, 524288, 3, [], [(524287, 262144), (507901, 262144), (786431, 524288), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (5667351445686913007490125228691386589347871945385158433565, 829937, 11329487356471089009559322467643803353759983831808642908160, 524288, 3, [], [(524287, 262144), (699007, 524288), (786431, 524288), (253951, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (103, 64)]), (4596354364728555708296532629176335376832837771911076073245, 829937, 9188481871783639117989056804467021617616364839970789130240, 524288, 3, [], [(524287, 262144), (566911, 524288), (786431, 524288), (253951, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64)]), (9698905888899051180745341331319343410382981276377347601630000092630812638695, 4853412, 19388942238200217107716853629095477490488144907981916042197526669985872609280, 4194304, 3, [], [(2096893, 1048576), (1048573, 524288), (803497, 524288), (507901, 262144), (131071, 65536), (127, 64), (103, 64)]), (3660147510227634469415933621357225160397254824559392182615, 829937, 7316931772011285209825133005728687300340529515766491381760, 524288, 3, [], [(524287, 262144), (699007, 524288), (507901, 262144), (131071, 65536), (8191, 4096), (9343, 8192), (103, 64)]), (2968465101452000458780893961315474484384230958839882263895, 829937, 5934204508009152571747942516457124345945468819873611120640, 524288, 3, [], [(524287, 262144), (566911, 524288), (507901, 262144), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64)]), (5236210095503527817913030372166838329798206347803945, 829937, 10467593750016144607536870830846982152336639231262720, 524288, 3, [], [(524287, 262144), (507901, 262144), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (7206419184501771938657206072359032883174584859174115, 829937, 14406188146554424298043978967849481396687804961914880, 524288, 3, [], [(524287, 262144), (699007, 524288), (253951, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (103, 64)]), (5844574240751643447799657731163109512255795831943395, 829937, 11683758890512643328334880580224382550069637095096320, 524288, 3, [], [(524287, 262144), (566911, 524288), (253951, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d194 C
  · exact d195 C
  · exact d201 C
  · exact d202 C
  · exact d204 C
  · exact d208 C
  · exact d209 C
  · exact d211 C
  · exact d212 C
  · exact d217 C
  · exact d220 C
  · exact d222 C
  · exact d223 C
  · exact d224 C

set_option maxHeartbeats 0 in
private theorem d226 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 414969 262144 3 [] [(131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (31, 16), (43, 32)] 154790884241161194940847147565711360 77431732976848481058890542142147485 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d227 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 207485 131072 3 [] [(131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (31, 16), (43, 32)] 154790884241161194940847147565711360 77431732976848481058890542142147485 → False := by
  refine chunk_sound C [(5799090392179189216222370678150435205013597085, 414969, 11592829885261490094032883986185184269188464640, 262144, 3, [], [(253951, 131072), (294911, 262144), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (5320053303159431272324428040631360286767756045, 414969, 10635200927733469762744282738124330028194856960, 262144, 3, [], [(262111, 131072), (262127, 131072), (131071, 65536), (9343, 8192), (103, 64), (31, 16)]), (5154430208540048800081113823328187585354900845, 414969, 10304108724513834212811454988371954963222364160, 262144, 3, [], [(253951, 131072), (262127, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (103, 64)]), (6871741436162712729382616710316017034697355135, 414969, 13737134531655731776878031870077259619751690240, 262144, 3, [], [(338581, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (103, 64)]), (8294917140016743942031193709500199686727587005, 414969, 16582162760057605543523161708029535875005153280, 262144, 3, [], [(408703, 262144), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (43, 32)]), (4281237735633337698435994095132897538108057405, 414969, 8558535618094248022463567333176534645163950080, 262144, 3, [], [(210943, 131072), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (31, 16), (43, 32)]), (5154115586683709541703299642335106937419489085, 414969, 10303479773239677230927013100134857242721648640, 262144, 3, [], [(253951, 131072), (262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (20295708962294732218826858891420419440835, 414969, 40572548250219243128335327542743735992320, 262144, 3, [], [(262111, 131072), (131071, 65536), (9343, 8192), (127, 64), (103, 64), (31, 16), (43, 32)]), (2899450975373068713318380827639344520494498627161185, 829937, 5796239762090256651166132162845689780698609027645440, 524288, 3, [], [(524287, 262144), (210943, 131072), (338581, 262144), (131071, 65536), (8191, 4096), (9343, 8192)]), (4147954890110761249453548826463194839972680605, 414969, 8292093598485649164481854517896347081433415680, 262144, 3, [], [(253951, 131072), (210943, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (43, 32)]), (16333682049335349140005547631091016928355, 414969, 32652208285367507105602060696101417123840, 262144, 3, [], [(210943, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (31, 16), (43, 32)]), (19663866021203648613386312067540495963235, 414969, 39309454634811367777618014818607531294720, 262144, 3, [], [(253951, 131072), (131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (77431732976848481058890542142147485, 414969, 154790884241161194940847147565711360, 262144, 3, [], [(131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (31, 16), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d62 C
  · exact d64 C
  · exact d68 C
  · exact d70 C
  · exact d73 C
  · exact d81 C
  · exact d151 C
  · exact d156 C
  · exact d158 C
  · exact d190 C
  · exact d193 C
  · exact d225 C
  · exact d226 C

set_option maxHeartbeats 0 in
private theorem d228 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 998981 524288 3 [] [(524287, 262144), (524221, 262144), (507901, 262144), (210943, 131072), (9343, 8192), (127, 64), (43, 32)] 2314761536237257309757718723653086006456025393047910985404252160 1157911136523711590017347796283801209606289554979222258945790235 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d229 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 414969 262144 3 [] [(253951, 131072), (210943, 131072), (262111, 131072), (9343, 8192), (127, 64), (43, 32)] 16582162760057605543523161708029535875005153280 8294928734821751126149332319529830875632895805 → False := by
  refine chunk_sound C [(1157911136523711590017347796283801209606289554979222258945790235, 998981, 2314761536237257309757718723653086006456025393047910985404252160, 524288, 3, [], [(524287, 262144), (524221, 262144), (507901, 262144), (210943, 131072), (9343, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d228 C

set_option maxHeartbeats 0 in
private theorem d230 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 414969 262144 3 [] [(253951, 131072), (262111, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)] 78609312234799783561149697114065988485120 39323081281776361984751010081063751229635 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d231 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 414969 262144 3 [] [(253951, 131072), (210943, 131072), (8191, 4096), (9343, 8192), (127, 64), (43, 32)] 63263653552899545017103992598696495677440 31646625799076540573075270856735622982755 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d232 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 207485 131072 3 [] [(8191, 4096), (9343, 8192), (127, 64), (103, 64), (31, 16), (43, 32)] 1180960725716867026831414394880 590761747273222002265112360035 → False := by
  refine chunk_sound C [(8294928734821751126149332319529830875632895805, 414969, 16582162760057605543523161708029535875005153280, 262144, 3, [], [(253951, 131072), (210943, 131072), (262111, 131072), (9343, 8192), (127, 64), (43, 32)]), (39323081281776361984751010081063751229635, 414969, 78609312234799783561149697114065988485120, 262144, 3, [], [(253951, 131072), (262111, 131072), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (31646625799076540573075270856735622982755, 414969, 63263653552899545017103992598696495677440, 262144, 3, [], [(253951, 131072), (210943, 131072), (8191, 4096), (9343, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d229 C
  · exact d230 C
  · exact d231 C

set_option maxHeartbeats 0 in
private theorem d233 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 103743 65536 3 [] [(8191, 4096), (9343, 8192), (127, 64), (103, 64), (31, 16), (43, 32)] 1180960725716867026831414394880 590761747273222002265112360035 → False := by
  refine chunk_sound C [(15221762363787804951999879445929779043755, 207485, 30429411187664432346251495657057801994240, 131072, 3, [], [(131071, 65536), (196583, 131072), (9343, 8192), (127, 64), (103, 64), (31, 16), (43, 32)]), (116133716564211800871282583072760405, 207485, 232157983304324587602626767403089920, 131072, 3, [], [(196583, 131072), (9343, 8192), (127, 64), (103, 64), (31, 16), (43, 32)]), (3086656713214357926491862791553899191844961185, 745926, 6170483712935610022788255022106461402394787840, 524288, 3, [], [(253951, 131072), (131071, 65536), (156971, 131072), (8191, 4096), (9343, 8192), (43, 32)]), (12154536557108882920295107290595032867935, 414969, 24297834681103555092254658447684843601920, 262144, 3, [], [(131071, 65536), (156971, 131072), (8191, 4096), (9343, 8192), (31, 16), (43, 32)]), (92732462231224930917556952267053985, 207485, 185377767037228050935780780393103360, 131072, 3, [], [(156971, 131072), (8191, 4096), (9343, 8192), (31, 16), (43, 32)]), (10148435219144692473021371124776275826555, 248814, 20287512452183550853727190548552393687040, 131072, 3, [], [(131071, 65536), (131063, 65536), (8191, 4096), (9343, 8192), (103, 64), (31, 16)]), (77427006882870295282872421243267205, 207485, 154781436555355460004632496250552320, 131072, 3, [], [(131063, 65536), (8191, 4096), (9343, 8192), (103, 64), (31, 16)]), (3959104242983795708658774190808272640743124285, 414969, 7914568132266768195530629014418106067493847040, 262144, 3, [], [(262111, 131072), (131071, 65536), (195071, 131072), (9343, 8192), (103, 64), (31, 16), (43, 32)]), (6173330312044157847308838576427213863934123805, 414969, 12340967425871220045576510044212922804789575680, 262144, 3, [], [(408703, 262144), (131071, 65536), (195071, 131072), (8191, 4096), (9343, 8192), (43, 32)]), (3340590863993996410374107486593223656292397157617635, 1207384, 6678122640371524600952052027269651865205688280023040, 1048576, 3, [], [(1048447, 524288), (210943, 131072), (131071, 65536), (195071, 131072), (9343, 8192), (31, 16), (43, 32)]), (3835850008622216938661881281327192088044214685, 414969, 7668173934521923135115501386695408344723619840, 262144, 3, [], [(253951, 131072), (131071, 65536), (195071, 131072), (8191, 4096), (9343, 8192), (103, 64), (43, 32)]), (15104685583526810048638836946210852046435, 414969, 30195367370691796619500934769938446417920, 262144, 3, [], [(131071, 65536), (195071, 131072), (8191, 4096), (9343, 8192), (103, 64), (31, 16), (43, 32)]), (115240484802334689203857733184387485, 207485, 230372370687040684658057668838031360, 131072, 3, [], [(195071, 131072), (8191, 4096), (9343, 8192), (103, 64), (31, 16), (43, 32)]), (77431732976848481058890542142147485, 207485, 154790884241161194940847147565711360, 131072, 3, [], [(131071, 65536), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (31, 16), (43, 32)]), (590761747273222002265112360035, 207485, 1180960725716867026831414394880, 131072, 3, [], [(8191, 4096), (9343, 8192), (127, 64), (103, 64), (31, 16), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d38 C
  · exact d39 C
  · exact d40 C
  · exact d41 C
  · exact d42 C
  · exact d45 C
  · exact d46 C
  · exact d48 C
  · exact d49 C
  · exact d50 C
  · exact d56 C
  · exact d57 C
  · exact d60 C
  · exact d227 C
  · exact d232 C

set_option maxHeartbeats 0 in
private theorem d234 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 51872 32768 3 [] [(8191, 4096), (9343, 8192), (127, 64), (103, 64), (31, 16), (43, 32)] 1180960725716867026831414394880 590761747273222002265112360035 → False := by
  refine chunk_sound C [(11867390909318401601152790804057769088355, 370513, 23723870082337329381413997224511185879040, 262144, 3, [], [(253951, 131072), (79103, 65536), (8191, 4096), (9343, 8192), (127, 64), (43, 32)]), (46731026494553680045177183015848605, 301353, 93418717247107049290472204292587520, 262144, 3, [], [(79103, 65536), (8191, 4096), (9343, 8192), (127, 64), (31, 16), (43, 32)]), (56258831954576204497708915158493085, 113926, 112465251831468680699209255653212160, 65536, 3, [], [(95231, 65536), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (39018041122154493583603876043231645, 483351, 78000094012147633388161257953034240, 262144, 3, [], [(66047, 65536), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (31, 16)]), (19663746243077865473078908811479274146915, 617322, 39309454634811367777618014818607531294720, 524288, 3, [], [(524287, 262144), (63487, 32768), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (37505691049135045257805188401542045, 567013, 74976834554312453799472837102141440, 524288, 3, [], [(63487, 32768), (8191, 4096), (9343, 8192), (127, 64), (103, 64), (43, 32)]), (590761747273222002265112360035, 103743, 1180960725716867026831414394880, 65536, 3, [], [(8191, 4096), (9343, 8192), (127, 64), (103, 64), (31, 16), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d6 C
  · exact d7 C
  · exact d10 C
  · exact d12 C
  · exact d16 C
  · exact d17 C
  · exact d233 C

set_option maxHeartbeats 0 in
private theorem d235 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 8051 4096 2 [] [(127, 64), (103, 64), (73, 64), (31, 16), (43, 32)] 15428108394529617346560 7719498577912026100195 → False := by
  refine chunk_sound C [(769050483600826054224501659755, 21018, 1537324850957601315201440808960, 16384, 2, [], [(10663, 8192), (9343, 8192), (127, 64), (103, 64)]), (590761747273222002265112360035, 51872, 1180960725716867026831414394880, 32768, 3, [], [(8191, 4096), (9343, 8192), (127, 64), (103, 64), (31, 16), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d5 C
  · exact d234 C

set_option maxHeartbeats 0 in
private theorem d236 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 4993 4096 2 [] [(4111, 4096), (3061, 2048), (103, 64), (73, 64), (31, 16)] 230340709270115872627573489422827520 115266542119743896890104915517533835 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d237 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 72967 65536 3 [] [(8191, 4096), (9343, 8192), (7933, 4096), (3061, 2048), (257, 256), (103, 64)] 134990817314180596430562003038935349617187880960 67527196197820172854930788088688591132932747855 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d238 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 160585 131072 3 [] [(131071, 65536), (97927, 65536), (16447, 16384), (16381, 8192), (9343, 8192), (103, 64), (31, 16)] 1111432002705349543015951464888530092750486120446025511211022417920 555974030344213982173709773179577896021243652941113010701075038495 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d239 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 9985 8192 2 [] [(8191, 4096), (9343, 8192), (6121, 4096), (257, 256), (103, 64), (31, 16)] 26250265026609828824314600704182813731061760 13134133988706249158768949909197077398835405 → False := by
  refine chunk_sound C [(555974030344213982173709773179577896021243652941113010701075038495, 160585, 1111432002705349543015951464888530092750486120446025511211022417920, 131072, 3, [], [(131071, 65536), (97927, 65536), (16447, 16384), (16381, 8192), (9343, 8192), (103, 64), (31, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d238 C

set_option maxHeartbeats 0 in
private theorem d240 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 9985 8192 2 [] [(8191, 4096), (9343, 8192), (8221, 8192), (3967, 2048), (1531, 1024), (103, 64)] 187861343009283523102160270151305090148524359680 93983163372644443618318233998276677908061801885 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d241 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2497 2048 2 [] [(1531, 1024), (257, 256), (103, 64), (73, 64), (31, 16)] 18294157234764595301795758080 9159936406959717948626442385 → False := by
  refine chunk_sound C [(115266542119743896890104915517533835, 4993, 230340709270115872627573489422827520, 4096, 2, [], [(4111, 4096), (3061, 2048), (103, 64), (73, 64), (31, 16)]), (67527196197820172854930788088688591132932747855, 72967, 134990817314180596430562003038935349617187880960, 65536, 3, [], [(8191, 4096), (9343, 8192), (7933, 4096), (3061, 2048), (257, 256), (103, 64)]), (13134133988706249158768949909197077398835405, 9985, 26250265026609828824314600704182813731061760, 8192, 2, [], [(8191, 4096), (9343, 8192), (6121, 4096), (257, 256), (103, 64), (31, 16)]), (93983163372644443618318233998276677908061801885, 9985, 187861343009283523102160270151305090148524359680, 8192, 2, [], [(8191, 4096), (9343, 8192), (8221, 8192), (3967, 2048), (1531, 1024), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d236 C
  · exact d237 C
  · exact d239 C
  · exact d240 C

set_option maxHeartbeats 0 in
private theorem d242 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 193 128 2 [547] [(103, 64), (73, 64), (31, 16), (43, 32)] 120532096832262635520 60783453369386032285 → False := by
  refine chunk_sound C [(9159936406959717948626442385, 2497, 18294157234764595301795758080, 2048, 2, [], [(1531, 1024), (257, 256), (103, 64), (73, 64), (31, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d241 C

set_option maxHeartbeats 0 in
private theorem d243 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1333304 1048576 3 [] [(524287, 262144), (783487, 524288), (131071, 65536), (16381, 8192), (9343, 8192), (8221, 8192), (1663, 1024), (991, 512), (127, 64)] 1590321791735127882068807748450242430144170959825619256060738144202955937546240 795525077753100335285593465098627948435462348854528948879775786672059074016365 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d244 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 4067393 2097152 3 [] [(3405823, 2097152), (2029567, 1048576), (1048573, 524288), (131071, 65536), (16381, 8192), (9343, 8192), (8221, 8192), (6121, 4096), (127, 64)] 14712197762726908045368307855610662513188087482479102385498882883367017748698112490880368640 7359464545645784403185473221659591583673710958240033819201605766886709203212607988027841735 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d245 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1016849 524288 3 [] [(524287, 262144), (131071, 65536), (16381, 8192), (9343, 8192), (8221, 8192), (6121, 4096), (1663, 1024), (991, 512), (127, 64)] 2029797255012365067580879028715490767113434998143710249628249755201044480 1015364744728502623892411061190074562099259271506137241434479176644997395 → False := by
  refine chunk_sound C [(7359464545645784403185473221659591583673710958240033819201605766886709203212607988027841735, 4067393, 14712197762726908045368307855610662513188087482479102385498882883367017748698112490880368640, 2097152, 3, [], [(3405823, 2097152), (2029567, 1048576), (1048573, 524288), (131071, 65536), (16381, 8192), (9343, 8192), (8221, 8192), (6121, 4096), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d244 C

set_option maxHeartbeats 0 in
private theorem d246 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (9343, 8192), (12241, 8192), (4111, 4096), (1663, 1024), (991, 512), (127, 64)] 2684607493391274682541046682127976940046707915420745072640 1343068666200217035507936819895277355620407754516721545035 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private theorem d247 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 193 128 2 [547] [(127, 64), (73, 64), (31, 16), (43, 32), (13, 8)] 148347196101246320640 74946588135068214565 → False := by
  refine chunk_sound C [(795525077753100335285593465098627948435462348854528948879775786672059074016365, 1333304, 1590321791735127882068807748450242430144170959825619256060738144202955937546240, 1048576, 3, [], [(524287, 262144), (783487, 524288), (131071, 65536), (16381, 8192), (9343, 8192), (8221, 8192), (1663, 1024), (991, 512), (127, 64)]), (1015364744728502623892411061190074562099259271506137241434479176644997395, 1016849, 2029797255012365067580879028715490767113434998143710249628249755201044480, 524288, 3, [], [(524287, 262144), (131071, 65536), (16381, 8192), (9343, 8192), (8221, 8192), (6121, 4096), (1663, 1024), (991, 512), (127, 64)]), (1343068666200217035507936819895277355620407754516721545035, 12289, 2684607493391274682541046682127976940046707915420745072640, 8192, 2, [], [(8191, 4096), (9343, 8192), (12241, 8192), (4111, 4096), (1663, 1024), (991, 512), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d243 C
  · exact d245 C
  · exact d246 C

set_option maxHeartbeats 0 in
private theorem d248 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 49 32 1 [137, 547] [(31, 16), (43, 32), (37, 32), (13, 8)] 15661654993797120 8083981030640515 → False := by
  refine chunk_sound C [(62357961141080334608991721589231176260335, 801610, 124658766807168555880386657414839764254720, 524288, 3, [], [(524287, 262144), (131071, 65536), (9343, 8192), (8191, 4096), (283, 256), (31, 16), (43, 32), (13, 8)]), (907436418313649544492997679855, 185455, 1814023807050668341695369707520, 131072, 3, [], [(9343, 8192), (8191, 4096), (283, 256), (31, 16), (43, 32), (13, 8)]), (74425593178699559440440146292897955, 148845, 148782156068713775508328911124561920, 131072, 3, [], [(131071, 65536), (9343, 8192), (7873, 4096), (103, 64), (43, 32)]), (7719498577912026100195, 8051, 15428108394529617346560, 4096, 2, [], [(127, 64), (103, 64), (73, 64), (31, 16), (43, 32)]), (60783453369386032285, 193, 120532096832262635520, 128, 2, [547], [(103, 64), (73, 64), (31, 16), (43, 32)]), (74946588135068214565, 193, 148347196101246320640, 128, 2, [547], [(127, 64), (73, 64), (31, 16), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d0 C
  · exact d1 C
  · exact d4 C
  · exact d235 C
  · exact d242 C
  · exact d247 C

set_option maxHeartbeats 0 in
private theorem d249 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 13 8 1 [23, 137, 547] [(5, 4), (7, 4), (11, 8)] 1045426176 663584845 → False := by
  refine chunk_sound C [(8083981030640515, 49, 15661654993797120, 32, 1, [137, 547], [(31, 16), (43, 32), (37, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d248 C

set_option maxHeartbeats 0 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 13 (2 ^ Nat.log2 13) 1 (keepGe 13 x0) (mkOQ x0) (succProd x0) x0.prod → False := by
  exact d249 C

theorem excluded {m : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3P : 3 ∉ P) (hbad : ∀ p ∈ P, isBad p = false)
    (hmust : ∀ y, isMust y = true → y ∈ P)
    (hmust_kill : ∀ (N Pi : ℕ) (X : List ℕ), Pi = X.prod → (∀ p ∈ P, p < N → p ∈ X) → mustKill N Pi = true → False)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * (∏ p ∈ P, (p + 1)) = 2 ^ (m + 1) * 3 ^ 7 * (∏ p ∈ P, p))
    (hodd : Odd m) (hm256 : 256 ≤ m)
    (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h11 : 11 ∈ P) : False := by
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, _, S3, _, _, S6, S7, S8⟩ := facts hp (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have hdiv : 547 ∣ 1 + 3 ^ 7 := by decide
  have h547 := S7 547 (by norm_num) (by decide) (hn3 (by decide)) hdiv
  have h137 := S1 137 (by norm_num) (by decide) (hn3 (by decide)) 547 h547 (by decide)
  have h23 := S1 23 (by norm_num) (by decide) (hn3 (by decide)) 137 h137 (by decide)
  have closed := S8 547 (by norm_num) (by decide) (hn3 (by decide)) hdiv
  have hj := three_dvd_two_pow_add_one (Nat.odd_iff.mp hodd)
  have hled : ¬ 3 ^ 7 ∣ ∏ p ∈ P, (p + 1) := by
    intro h
    have hprod := Nat.mul_dvd_mul hj h
    have h8 : 3 ^ 7 * 3 ∣ (2 ^ m + 1) * (1 + 3 ^ 7) * (∏ p ∈ P, (p + 1)) := by
      convert Nat.dvd_mul_right_of_dvd hprod (1 + 3 ^ 7) using 1 <;> ring
    rw [E, show 2 ^ (m + 1) * 3 ^ 7 * (∏ p ∈ P, p) = 3 ^ 7 * (2 ^ (m + 1) * (∏ p ∈ P, p)) by ring] at h8
    have hh := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3 ^ 7) h8
    rcases Nat.prime_three.dvd_mul.mp hh with htwo | hsup
    · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow htwo)
    obtain ⟨p, hpP, hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hsup
    exact h3P (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p hpP).1).mp hd).symm ▸ hpP)
  have C : Ctx P m := {
    hP := hp, hz := h3P, hbad := hbad, hmust := hmust, hmust_kill := hmust_kill, E := E,
    s1 := fun c hc hc2 hcz => S1 c hc hc2 (hn3 hcz),
    s3 := fun c hc hc2 hcz => S3 c hc hc2 (hn3 hcz),
    s6 := fun c hc hc2 hcz => S6 c hc hc2 (hn3 hcz),
    hc547 := closed, led := hled, hm := hm256
  }
  apply root_false C x0
  apply inv_root C _ (by decide +kernel) (by decide +kernel) _ (by decide) (by decide)
  · intro x hx
    simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro p hpP hlt
    have hpr := (hp p hpP).1
    have hn2 := (hp p hpP).2
    interval_cases p <;> first | decide | exact absurd hpr (by decide) | exact False.elim (h3P hpP) | exact False.elim (hn2 rfl)

theorem result : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
  refine ⟨255, ?_⟩
  intro R hR ho hv hw he h_47 h_61 h_191 h_9343
  let b := ∑ x ∈ R, (x + 1).factorization 2
  change Odd (b + 13) at ho
  change (2 ^ (b + 13) + 1) * (∏ x ∈ R, (x + 1)) = 2 ^ b * 10395 * (∏ x ∈ R, x) at he
  change b + 13 ≤ 255
  by_contra! hbig
  let D : Finset ℕ := {5, 7, 11, 23, 137, 547}
  let P := D ∪ R
  have dis : Disjoint D R := by
    refine Finset.disjoint_left.mpr fun x hx h => (hR x h).2 ?_
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  have hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p h
    rcases Finset.mem_union.mp h with hd | hr
    · simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact ⟨(hR p hr).1, fun e => (hR p hr).2 (e.symm ▸ Finset.mem_insert_self 2 _)⟩
  have h3P : 3 ∉ P := fun h => (Finset.mem_union.mp h).elim (by decide) fun hr => (hR 3 hr).2 (by decide)
  have E : (2 ^ (b + 13) + 1) * (1 + 3 ^ 7) * (∏ p ∈ P, (p + 1)) = 2 ^ (b + 13 + 1) * 3 ^ 7 * (∏ p ∈ P, p) := by
    simp only [P, Finset.prod_union dis]
    calc
      _ = ((2 ^ (b + 13) + 1) * (∏ p ∈ R, (p + 1))) * ((1 + 3 ^ 7) * ∏ p ∈ D, (p + 1)) := by ring
      _ = _ := by
        rw [he]
        simp only [show (∏ p ∈ D, (p + 1)) = 1045426176 from by dsimp [D]; decide +kernel,
          show (∏ p ∈ D, p) = 663584845 from by dsimp [D]; decide +kernel, pow_add]
        ring
  have hbad : ∀ p ∈ P, isBad p = false := by
    intro p hpP
    rcases Finset.mem_union.mp hpP with hpD | hpR
    · simp only [D, Finset.mem_insert, Finset.mem_singleton] at hpD
      rcases hpD with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · have hne17 : p ≠ 17 := fun h => (hR p hpR).2 (by rw [h]; decide)
      have hne47 : p ≠ 47 := fun h => h_47 (h ▸ hpR)
      have hne61 : p ≠ 61 := fun h => h_61 (h ▸ hpR)
      have hne191 : p ≠ 191 := fun h => h_191 (h ▸ hpR)
      unfold isBad
      rw [beq_false_iff.mpr hne17]
      rw [beq_false_iff.mpr hne47]
      rw [beq_false_iff.mpr hne61]
      rw [beq_false_iff.mpr hne191]
      rfl
  have hmust : ∀ y, isMust y = true → y ∈ P := by
    intro y hy
    unfold isMust at hy
    rw [Nat.eq_of_beq_eq_true hy]; exact Finset.mem_union_right _ h_9343
  have hmust_kill : ∀ (N Pi : ℕ) (X : List ℕ), Pi = X.prod → (∀ p ∈ P, p < N → p ∈ X) → mustKill N Pi = true → False := by
    intro N Pi X hPi hcl hm
    unfold mustKill at hm
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff, Nat.blt_eq] at hm
    have hmem : 9343 ∈ X := hcl 9343 (Finset.mem_union_right _ h_9343) hm.1
    exact hm.2 (Nat.mod_eq_zero_of_dvd (hPi ▸ List.dvd_prod hmem))
  exact excluded hp h3P hbad hmust hmust_kill E ho (by omega)
    (Finset.mem_union_left _ (by decide)) (Finset.mem_union_left _ (by decide)) (Finset.mem_union_left _ (by decide))

end OMA.H3H2_H4_H3

theorem oma_aux_c94d3c6cf0 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := OMA.H3H2_H4_H3.result

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H3]
  have aux2 := oma_aux_c94d3c6cf0
  dsimp only [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3] at aux2
  obtain ⟨oma_w0, aux2⟩ := aux2
  refine ⟨oma_w0, ?_⟩
  intros
  apply aux2
  all_goals assumption
