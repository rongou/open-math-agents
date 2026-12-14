import OMAReductions.R_oeis_a261177_R1_H1_R1
import Mathlib

-- Step oeis-a261177.R1.H1.R1.H2: the Delacorte score of every 4-by-4 filling is at most 1392.
-- Credit: @adammcarter

/-!
Proof outline.

Write the doubled score O as a sum over ordered pairs of cells of gcd times squared distance.
For distinct labels up to 16, gcd(i, j) = 1 + the sum over d = 2..8 of phi(d) [d | i] [d | j].
Using the identity sum a_p a_q (x_p - x_q)^2 = 2 (sum a)(sum a x^2) - 2 (sum a x)^2 for each
divisor class, and the fixed sums of the grid coordinates, one gets the exact identity

  2 O + lbv + beta(1) + beta(11) + beta(13) = 5596,

where lbv is a quantity built from the places of the 13 labels other than 1, 11, 13, and beta
is a nonnegative weight of a cell (corner, edge or centre). This identity is the theorem key.
A kernel-checked branch-and-bound search over all placements of the 13 labels (theorem main28,
using the soundness lemma thmQ and the 17 search theorems ending in nroot) shows lbv >= 28.
So 2 O <= 5568, O <= 2784 and the score O / 2 is at most 1392.
-/

namespace A261177H2N

def ad (A B : Nat) : Nat := Nat.add (Nat.sub A B) (Nat.sub B A)

def clb (A B m : Nat) : Nat :=
  cond (Nat.ble (Nat.mul 3 m) (ad A B)) (Nat.mul (Nat.sub (ad A B) (Nat.mul 3 m)) (Nat.sub (ad A B) (Nat.mul 3 m)))
    (Nat.mod (Nat.add (ad A B) m) 2)

def gq (q : Nat) : Nat :=
  Nat.add (clb (Nat.mod q 128) (Nat.mod (Nat.div q 16384) 128) (Nat.div q 2097152))
    (clb (Nat.mod (Nat.div q 128) 128) (Nat.mod (Nat.div q 16384) 128) (Nat.div q 2097152))

def lbA : List Nat → Nat → Nat
  | [], t => t
  | k :: ks, t => Nat.add (Nat.mul k (gq (Nat.mod t 268435456))) (lbA ks (Nat.div t 268435456))

def cfs : List Nat := [1,2,2,4,2,6,4]

def lbP (s : Nat) : Nat := lbA cfs s

def ers (c : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => cond (Nat.beq x c) xs (x :: ers c xs)

def chkQ : List (List Nat × Nat) → List Nat → Nat → Bool
  | [], _, s => Nat.ble 28 (lbP s)
  | r :: R, free, s => Nat.ble 28 (lbP s) ||
      free.all (fun c => chkQ R (ers c free) (Nat.sub (Nat.add s (r.1.getD c 0)) r.2))

def bd (x : Nat) : Nat := if x = 0 then 1 else if x = 3 then 1 else 0

def cls (c : Nat) : Nat := bd (c / 4) + bd (c % 4)

def rcv (l k : Nat) : Nat :=
  ([[0,72,248],[0,8,120],[8,0,96],[56,0,48],[24,0,80],[104,0,0],[24,0,80],[136,16,0],
    [8,0,96],[88,0,16],[0,72,248],[232,64,0],[0,72,248],[88,0,16],[104,0,0],[136,16,0]].getD (l-1) []).getD k 0

def fl (g l : Nat) : Nat := if l % (g + 2) = 0 then 1 else 0

def cf (g : Nat) : Nat := [1,2,2,4,2,6,4].getD g 0

def gidx : List Nat := [0,1,2,3,4,5,6]

def stOf (P R : List Nat) (pos : Nat → Nat) : Nat × List (Nat × Nat × Nat × Nat) :=
  ((P.map fun l => rcv l (cls (pos l))).sum,
   gidx.map fun g => ((P.map fun l => fl g l * (2 * (pos l / 4))).sum,
     (P.map fun l => fl g l * (2 * (pos l % 4))).sum, 3 * (P.map (fl g)).sum, (R.map (fl g)).sum))

def lbv (s : Nat × List (Nat × Nat × Nat × Nat)) : Nat :=
  s.1 + (List.zipWith (fun g q => cf g * (clb q.1 q.2.2.1 q.2.2.2 + clb q.2.1 q.2.2.1 q.2.2.2)) gidx s.2).sum

def pkg : List (Nat × Nat × Nat × Nat) → Nat → Nat
  | [], a => a
  | q :: qs, a => q.1 + 128 * q.2.1 + 16384 * q.2.2.1 + 2097152 * q.2.2.2 + 268435456 * pkg qs a

def pk (s : Nat × List (Nat × Nat × Nat × Nat)) : Nat := pkg s.2 s.1

def dlt (l c : Nat) : Nat :=
  pkg (gidx.map fun g => (fl g l * (2 * (c / 4)), fl g l * (2 * (c % 4)), 3 * fl g l, 0)) (rcv l (cls c))

def mm (l : Nat) : Nat := pkg (gidx.map fun g => (0, 0, 0, fl g l)) 0

def cells0 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def rowsOf (R : List Nat) : List (List Nat × Nat) := R.map fun l => (cells0.map (dlt l), mm l)

def LT : List Nat := [16,12,6,15,4,7,14,10,5,3,9,2]

def LL : List Nat := 8 :: LT

theorem clb_eq (A B m : Nat) : clb A B m =
    if 3 * m ≤ (A - B) + (B - A) then ((A - B) + (B - A) - 3 * m) ^ 2 else ((A - B) + (B - A) + m) % 2 := by
  unfold clb ad
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  by_cases h : 3 * m ≤ (A - B) + (B - A)
  · have hb : Nat.ble (3 * m) ((A - B) + (B - A)) = true := Nat.ble_eq_true_of_le h
    rw [hb, if_pos h, sq]
    rfl
  · have hb : Nat.ble (3 * m) ((A - B) + (B - A)) = false := by
      rcases hh : Nat.ble (3 * m) ((A - B) + (B - A)) with _ | _
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hh) h
    rw [hb, if_neg h]
    rfl

theorem clb_step (A B m r f : Nat) (hf : f ≤ 1) (hr : r ≤ 3) :
    clb A (3 * B) (f + m) ≤ clb (A + f * (2 * r)) (3 * (B + f)) m := by
  interval_cases f
  · simp
  · simp only [one_mul]
    rw [clb_eq, clb_eq]
    split_ifs with h1 h2 h2
    · exact Nat.pow_le_pow_left (by omega) 2
    · omega
    · rcases Nat.mod_two_eq_zero_or_one ((A - 3 * B) + (3 * B - A) + (1 + m)) with h | h
      · rw [h]; exact Nat.zero_le _
      · rw [h]; exact Nat.one_le_pow _ _ (by omega)
    · omega

theorem fl_le (g l : Nat) : fl g l ≤ 1 := by
  unfold fl; split_ifs <;> simp

theorem lbv_stOf (P R : List Nat) (pos : Nat → Nat) :
    lbv (stOf P R pos) = (P.map fun l => rcv l (cls (pos l))).sum +
      (gidx.map fun g => cf g * (clb (P.map fun l => fl g l * (2 * (pos l / 4))).sum (3 * (P.map (fl g)).sum) (R.map (fl g)).sum +
        clb (P.map fun l => fl g l * (2 * (pos l % 4))).sum (3 * (P.map (fl g)).sum) (R.map (fl g)).sum)).sum := by
  unfold lbv stOf
  simp only [List.zipWith_map_right, List.zipWith_self]

theorem mono (P R : List Nat) (l : Nat) (pos : Nat → Nat) (h : pos l < 16) :
    lbv (stOf P (l :: R) pos) ≤ lbv (stOf (P ++ [l]) R pos) := by
  rw [lbv_stOf, lbv_stOf]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  apply add_le_add (Nat.le_add_right _ _)
  apply List.sum_le_sum
  intro g _
  apply Nat.mul_le_mul_left
  apply add_le_add
  · exact clb_step _ _ _ _ _ (fl_le g l) (by omega)
  · exact clb_step _ _ _ _ _ (fl_le g l) (by omega)

theorem chain (pos : Nat → Nat) : ∀ (R P : List Nat), (∀ l ∈ R, pos l < 16) →
    lbv (stOf P R pos) ≤ lbv (stOf (P ++ R) [] pos)
  | [], P, _ => by simp
  | l :: R, P, h => by
    have h1 := mono P R l pos (h l (by simp))
    have h2 := chain pos R (P ++ [l]) (fun x hx => h x (by simp [hx]))
    simp only [List.append_assoc, List.singleton_append] at h2
    exact le_trans h1 h2

theorem gq_pk (a b c d : Nat) (ha : a < 128) (hb : b < 128) (hc : c < 128) (hd : d < 128) :
    gq (a + 128 * b + 16384 * c + 2097152 * d) = clb a c d + clb b c d := by
  unfold gq
  have h1 : Nat.mod (a + 128 * b + 16384 * c + 2097152 * d) 128 = a := by
    show (a + 128 * b + 16384 * c + 2097152 * d) % 128 = a; omega
  have h2 : Nat.mod (Nat.div (a + 128 * b + 16384 * c + 2097152 * d) 16384) 128 = c := by
    show (a + 128 * b + 16384 * c + 2097152 * d) / 16384 % 128 = c; omega
  have h3 : Nat.div (a + 128 * b + 16384 * c + 2097152 * d) 2097152 = d := by
    show (a + 128 * b + 16384 * c + 2097152 * d) / 2097152 = d; omega
  have h4 : Nat.mod (Nat.div (a + 128 * b + 16384 * c + 2097152 * d) 128) 128 = b := by
    show (a + 128 * b + 16384 * c + 2097152 * d) / 128 % 128 = b; omega
  rw [h1, h2, h3, h4]
  rfl

def Bq (q : Nat × Nat × Nat × Nat) : Prop := q.1 < 128 ∧ q.2.1 < 128 ∧ q.2.2.1 < 128 ∧ q.2.2.2 < 128

theorem lbA_pk : ∀ (idx : List Nat) (gs : List (Nat × Nat × Nat × Nat)) (a : Nat), idx.length = gs.length →
    (∀ q ∈ gs, Bq q) → lbA (idx.map cf) (pkg gs a) =
      a + (List.zipWith (fun g q => cf g * (clb q.1 q.2.2.1 q.2.2.2 + clb q.2.1 q.2.2.1 q.2.2.2)) idx gs).sum
  | [], [], a, _, _ => by simp [lbA, pkg]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | g :: idx, q :: gs, a, h, hb => by
    obtain ⟨b1, b2, b3, b4⟩ := hb q (by simp)
    have ih := lbA_pk idx gs a (by simpa using h) (fun x hx => hb x (by simp [hx]))
    have e1 : Nat.mod (q.1 + 128 * q.2.1 + 16384 * q.2.2.1 + 2097152 * q.2.2.2 + 268435456 * pkg gs a) 268435456 =
        q.1 + 128 * q.2.1 + 16384 * q.2.2.1 + 2097152 * q.2.2.2 := by
      show (q.1 + 128 * q.2.1 + 16384 * q.2.2.1 + 2097152 * q.2.2.2 + 268435456 * pkg gs a) % 268435456 = _
      omega
    have e2 : Nat.div (q.1 + 128 * q.2.1 + 16384 * q.2.2.1 + 2097152 * q.2.2.2 + 268435456 * pkg gs a) 268435456 =
        pkg gs a := by
      show (q.1 + 128 * q.2.1 + 16384 * q.2.2.1 + 2097152 * q.2.2.2 + 268435456 * pkg gs a) / 268435456 = _
      omega
    simp only [List.map_cons, lbA, pkg, e1, e2, gq_pk _ _ _ _ b1 b2 b3 b4, ih, List.zipWith_cons_cons, List.sum_cons,
      Nat.add_eq, Nat.mul_eq]
    ring

theorem pkg_comb : ∀ (idx : List Nat) (F G H K : Nat → Nat × Nat × Nat × Nat) (a b c d : Nat), a + b = c + d →
    (∀ g ∈ idx, (F g).1 + (G g).1 = (H g).1 + (K g).1 ∧ (F g).2.1 + (G g).2.1 = (H g).2.1 + (K g).2.1 ∧
      (F g).2.2.1 + (G g).2.2.1 = (H g).2.2.1 + (K g).2.2.1 ∧ (F g).2.2.2 + (G g).2.2.2 = (H g).2.2.2 + (K g).2.2.2) →
    pkg (idx.map F) a + pkg (idx.map G) b = pkg (idx.map H) c + pkg (idx.map K) d
  | [], _, _, _, _, a, b, c, d, h, _ => by simpa [pkg] using h
  | g :: idx, F, G, H, K, a, b, c, d, h, hc => by
    have ih := pkg_comb idx F G H K a b c d h (fun x hx => hc x (by simp [hx]))
    obtain ⟨e1, e2, e3, e4⟩ := hc g (by simp)
    simp only [List.map_cons, pkg]
    omega

theorem upd_pk (P R : List Nat) (l : Nat) (pos : Nat → Nat) :
    pk (stOf (P ++ [l]) R pos) + mm l = pk (stOf P (l :: R) pos) + dlt l (pos l) := by
  unfold pk stOf mm dlt
  dsimp only
  apply pkg_comb
  · simp [List.map_append, List.sum_append]
  · intro g _
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    refine ⟨by ring, by ring, by ring, by ring⟩

theorem mem_ers (c x : Nat) : ∀ (xs : List Nat), x ≠ c → x ∈ xs → x ∈ ers c xs
  | [], _, h => by simp at h
  | y :: ys, hne, h => by
    unfold ers
    rcases hy : Nat.beq y c with _ | _
    · simp only [cond_false, List.mem_cons] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (mem_ers c x ys hne h)
    · have : y = c := Nat.eq_of_beq_eq_true hy
      simp only [cond_true]
      rcases List.mem_cons.1 h with h | h
      · exact absurd (h.trans this) hne
      · exact h

theorem getD_row (f : Nat → Nat) (c : Nat) (hc : c < 16) : (cells0.map f).getD c 0 = f c := by
  interval_cases c <;> rfl

theorem sum_le_len (P : List Nat) (f : Nat → Nat) (k : Nat) (h : ∀ x ∈ P, f x ≤ k) :
    (P.map f).sum ≤ P.length * k := by
  induction P with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    nlinarith

theorem bnd_stOf (P R : List Nat) (pos : Nat → Nat) (hP : ∀ l ∈ P, pos l < 16) (h1 : P.length ≤ 13)
    (h2 : R.length ≤ 13) : ∀ q ∈ (stOf P R pos).2, Bq q := by
  intro q hq
  simp only [stOf, List.mem_map] at hq
  obtain ⟨g, _, rfl⟩ := hq
  have a1 := sum_le_len P (fun l => fl g l * (2 * (pos l / 4))) 6 (fun x hx => by
    have hf := fl_le g x; have hp := hP x hx
    calc fl g x * (2 * (pos x / 4)) ≤ 1 * 6 := Nat.mul_le_mul hf (by omega)
      _ = 6 := by norm_num)
  have a2 := sum_le_len P (fun l => fl g l * (2 * (pos l % 4))) 6 (fun x hx => by
    have := fl_le g x
    calc fl g x * (2 * (pos x % 4)) ≤ 1 * 6 := Nat.mul_le_mul this (by omega)
      _ = 6 := by norm_num)
  have a3 := sum_le_len P (fl g) 1 (fun x _ => fl_le g x)
  have a4 := sum_le_len R (fl g) 1 (fun x _ => fl_le g x)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> nlinarith

theorem lbP_pk (P R : List Nat) (pos : Nat → Nat) (hP : ∀ l ∈ P, pos l < 16) (h1 : P.length ≤ 13)
    (h2 : R.length ≤ 13) : lbP (pk (stOf P R pos)) = lbv (stOf P R pos) := by
  unfold lbP pk lbv
  rw [show cfs = gidx.map cf from rfl]
  exact lbA_pk gidx _ _ (by simp [stOf, gidx]) (bnd_stOf P R pos hP h1 h2)

theorem thmQ (pos : Nat → Nat) : ∀ (R P free : List Nat), chkQ (rowsOf R) free (pk (stOf P R pos)) = true →
    (∀ l ∈ R, pos l ∈ free) → (R.map pos).Nodup → (∀ l ∈ P ++ R, pos l < 16) → P.length + R.length ≤ 13 →
    28 ≤ lbv (stOf (P ++ R) [] pos)
  | [], P, free, h, _, _, hlt, hlen => by
    simp only [rowsOf, List.map_nil, chkQ, Nat.ble_eq] at h
    rw [lbP_pk P [] pos (fun x hx => hlt x (by simp [hx])) (by simp at hlen; omega) (by simp)] at h
    simpa using h
  | l :: R, P, free, h, hm, hnd, hlt, hlen => by
    simp only [rowsOf, List.map_cons, chkQ, Bool.or_eq_true, List.all_eq_true, Nat.ble_eq] at h
    have hPl : ∀ x ∈ P, pos x < 16 := fun x hx => hlt x (by simp [hx])
    have hl16 : pos l < 16 := hlt l (by simp)
    rcases h with h | h
    · rw [lbP_pk P (l :: R) pos hPl (by simp at hlen ⊢; omega) (by simp at hlen ⊢; omega)] at h
      exact le_trans h (chain pos (l :: R) P (fun x hx => hlt x (by simp [hx])))
    · have h1 := h (pos l) (hm l (by simp))
      have hu := upd_pk P R l pos
      have e : Nat.sub (Nat.add (pk (stOf P (l :: R) pos)) ((cells0.map (dlt l)).getD (pos l) 0)) (mm l) =
          pk (stOf (P ++ [l]) R pos) := by
        rw [getD_row _ _ hl16]
        show pk (stOf P (l :: R) pos) + dlt l (pos l) - mm l = _
        omega
      rw [e] at h1
      rw [List.map_cons, List.nodup_cons] at hnd
      have h2 := thmQ pos R (P ++ [l]) (ers (pos l) free) h1
        (fun x hx => mem_ers _ _ _ (fun e => hnd.1 (List.mem_map.2 ⟨x, hx, e⟩)) (hm x (by simp [hx])))
        hnd.2 (by rw [List.append_assoc, List.singleton_append]; exact hlt) (by simp at hlen ⊢; omega)
      simpa using h2
def ro0 : List Nat × Nat := ([18389946490390666300300164325803713745199731618437185536, 1606956529986451970326316039902177603130290616429680118513920, 1606956625767423274444369687298866800024633039344948964540928, 18677289404303020461242354393394396772468477424975266560, 1606956434953769504521684686625775040586685243693436810346498, 13658991862677167875204454026581183756397550119979651921133826, 13658991958458139179322507673977872953291892542894920767160834, 1606956722296683416875845628815842631269712512439243348427522, 1606956435702058342835106980746061674937422293872462348206084, 13658991863425456713517876320701470390748287170158677458993412, 13658991959206428017635929968098159587642629593073946305020420, 1606956723044972255189267922936129265620449562618268886287108, 18392191356905606567182525185706765956350268695050764294, 1606956532231318485266582922263037506182501766966756732092678, 1606956628012289789384636569659726703076844189882025578119686, 18679534270817960728124715253297448983619014501588845318], 784637716923335095479473677900958453128521882386653249536)

def ro1 : List Nat × Nat := ([18389946490390666300300164325803713745199731618437185536, 1606956529986451970326316039902177603130290616429680118513920, 1606956625767423274444369687298866800024633039344948964540928, 18677289404303020461242354393394396772468477424975266560, 1606956434953769504521684686625775040586685243693436810346498, 13658991862677167875204454026581183756397550119979651921133826, 13658991958458139179322507673977872953291892542894920767160834, 1606956722296683416875845628815842631269712512439243348427522, 1606956435702058342835106980746061674937422293872462348206084, 13658991863425456713517876320701470390748287170158677458993412, 13658991959206428017635929968098159587642629593073946305020420, 1606956723044972255189267922936129265620449562618268886287108, 18392191356905606567182525185706765956350268695050764294, 1606956532231318485266582922263037506182501766966756732092678, 1606956628012289789384636569659726703076844189882025578119686, 18679534270817960728124715253297448983619014501588845318], 784637716923335095479473677900958453128521882386653249536)

def ro2 : List Nat × Nat := ([255211775190703851139305830920199651328, 6427752177035961102168104910367836898855842631513294250230016, 6427752177035961102168106239595832683771733982064496959603200, 259199459178058598813357484528327770880, 6427752177035961102168103591524434831009606682138272812023810, 23300601641755358995358706890334637942408629467408800292061442, 23300601641755358995358708219562633727324520817960003001434626, 6427752177035961102168107579208422185757280733791880940143362, 6427752177035961102168103601909028548079262083314454083190788, 23300601641755358995358706900719231659478284868584981563228420, 23300601641755358995358708229947227444394176219136184272601604, 6427752177035961102168107589593015902826936134968062211310340, 255242928971855060105509359464013152262, 6427752177035961102168104941521618050064808835041838063730950, 6427752177035961102168106270749613834980700185593040773104134, 259230612959209807779561013072141271814], 10889035741470030981943715452595185123328)

def ro3 : List Nat × Nat := ([255211775190703847597530968767965741056, 256541003186488763470434775896965562624, 257870231182273679343338583025965384192, 259199459178058595216242390154965205760, 255222159784420917252788029761161052162, 10445097287683436791023010151605337122227445151425043590332674, 10445097287683436791023011480833332907143318055232172590154242, 259209843771775664871499451148160516866, 255232544378137986908045090754356363268, 10445097287683436791023010161989930839297100408486036785643780, 10445097287683436791023011491217926624212973312293165785465348, 259220228365492734526756512141355827972, 255242928971855056563302151747551674374, 256572156967639972436205958876551495942, 257901384963424888309109766005551317510, 259230612959209804182013573134551139078], 10889035741470030830827988000766538285056)

def ro4 : List Nat × Nat := ([950737950171172064316666937344, 955689710328313585484982910976, 960641470485455106653298884608, 965593230642596627821614858240, 950776635797399732450794405888, 10445097287683436791022753600218512644790274000841772539838464, 10445097287683436791022753600218517596550431142362940855812096, 965631916268824295955742326784, 950815321423627400584921874432, 10445097287683436791022753600218512683475900228509906667307008, 10445097287683436791022753600218517635236057370031074983280640, 965670601895051964089869795328, 950854007049855068719049342976, 955805767206996589887365316608, 960757527364138111055681290240, 965709287521279632223997263872], 40564819207303341410844455993344)

def ro5 : List Nat × Nat := ([4820814132776970826625886277023487807570150756210530739863552, 3560221606225943511296, 3578668350299653063168, 4820814132776970826625886277023487807570206096442751868519168, 3541918977340309815298, 5624283154906465964396867323194069108831270843961188942921986, 5624283154906465964396867323194069108831289290705262652473858, 3597259209561438470914, 3542063092528385671172, 5624283154906465964396867323194069108831270988076377018777860, 5624283154906465964396867323194069108831289434820450728329732, 3597403324749514326788, 4820814132776970826625886277023487807570151188556094967431174, 3560653951790171078918, 3579100695863880630790, 4820814132776970826625886277023487807570206528788316096086790], 151115727451828648935424)

def ro6 : List Nat × Nat := ([8034690221295019885599060347780103810337548544680510548344832, 68864701173062564261062298025938140330467524608, 69221513096239054231326869518300514114563211264, 8034690221295020956034829877250014604052025631801862835404800, 68510676843035890618690418498359847591560085504, 2410407066388554280801709350892332858773295212895564908724224, 2410407066388554637613632527382303123344787575269349004410880, 69581112612565360529484132975446968943847145472, 68513464436185706946583110463143928636748333056, 2410407066388554283589302500708660751465259996976610096971776, 2410407066388554640401225677198631016036752359350394192658432, 69583900205715176857376824940231049989035393024, 8034690221295019893961839797229087488413442896923646113087488, 68873063952512013244740373920290383466032267264, 69229875875688503215004945412652757250127953920, 8034690221295020964397609326698998282127919984044998400147456], 2923003274661805836407369665432566039311865085952)

def ro7 : List Nat × Nat := ([1606938044259058783431211978415453400248736569549339207188480, 68864701173062564261062298025938140330467574016, 69221513096239054231326869518300514114563260928, 1606938044259059853866981507885364193963213656670691494249216, 68510676843035890618690418498359847591560134658, 8838159243424515382969557720256983268862107188026736249979138, 8838159243424515739781480896746953533433599550400520345666050, 69581112612565360529484132975446968943847195394, 68513464436185706946583110463143928636748382212, 8838159243424515385757150870073311161554071972107781438226692, 8838159243424515742569074046563281426125564334481565533913604, 69583900205715176857376824940231049989035442948, 1606938044259058791793991427864437078324630921792474771931142, 68873063952512013244740373920290383466032316678, 69229875875688503215004945412652757250128003590, 1606938044259059862229760957334347872039108008913827058991878], 2923003274661805836407369665432566039311867183104)

def ro8 : List Nat × Nat := ([1606938044258990275541962092342113340472374165833915362754560, 955689710328313572222123950336, 960641470485455093321720447488, 1606938044258990275541962092342128195752845590397214152246016, 950776635797399719256118050818, 8838159243424446515480791507877350042268071007045716308705538, 8838159243424446515480791507877354994028228148566815905202690, 965631916268824282554907542274, 950815321423627387389708648452, 8838159243424446515480791507877350080953697234713849899303172, 8838159243424446515480791507877355032713854376234949495800324, 965670601895051950688498139908, 1606938044258990275541962092342113456529252848838316134547462, 955805767206996576622895743238, 960757527364138097722492240390, 1606938044258990275541962092342128311809724273401614924038918], 40564819207303340847894504669184)

def ro9 : List Nat × Nat := ([8034690221294951377709810461706763750561186140965086703910912, 955689710328313572222123900928, 960641470485455093321720397824, 8034690221294951377709810461706778605841657565528385493401600, 950776635797399719256118001664, 2410407066388485413312943138512699632179259031914544967450624, 2410407066388485413312943138512704583939416173435644563947520, 965631916268824282554907492352, 950815321423627387389708599296, 2410407066388485413312943138512699670864885259582678558048256, 2410407066388485413312943138512704622625042401103778154545152, 965670601895051950688498089984, 8034690221294951377709810461706763866618064823969487475703808, 955805767206996576622895693824, 960757527364138097722492190720, 8034690221294951377709810461706778721898536248532786265194496], 40564819207303340847894502572032)

def ro10 : List Nat × Nat := ([9641628265553941653251772554046975615133217962709951151341568, 13262859010048, 13331578486784, 9641628265553941653251772554046975615133217962710157309771776, 13194676404224, 803469022129495137770981046170581301261101496904659813531648, 803469022129495137770981046170581301261101496904728533008384, 13400834834432, 13195213275136, 803469022129495137770981046170581301261101496904660350402560, 803469022129495137770981046170581301261101496904729069879296, 13401371705344, 9641628265553941653251772554046975615133217962709952761954304, 13264469622784, 13333189099520, 9641628265553941653251772554046975615133217962710158920384512], 562949953421312)

def ro11 : List Nat × Nat := ([9641628265553941653251772554046975615133217962709951151341568, 13262859010048, 13331578486784, 9641628265553941653251772554046975615133217962710157309771776, 13194676404224, 803469022129495137770981046170581301261101496904659813531648, 803469022129495137770981046170581301261101496904728533008384, 13400834834432, 13195213275136, 803469022129495137770981046170581301261101496904660350402560, 803469022129495137770981046170581301261101496904729069879296, 13401371705344, 9641628265553941653251772554046975615133217962709952761954304, 13264469622784, 13333189099520, 9641628265553941653251772554046975615133217962710158920384512], 562949953421312)

def ro12 : List Nat × Nat := ([12052035331942427066564715692558719518916522453370946264809472, 803469022129495137770981046170581301261101496891396417700096, 803469022129495137770981046170581301261101496891396417700352, 12052035331942427066564715692558719518916522453370946264810240, 803469022129495137770981046170581301261101496891396417699842, 49410, 49666, 803469022129495137770981046170581301261101496891396417700610, 803469022129495137770981046170581301261101496891396417699844, 49412, 49668, 803469022129495137770981046170581301261101496891396417700612, 12052035331942427066564715692558719518916522453370946264809478, 803469022129495137770981046170581301261101496891396417700102, 803469022129495137770981046170581301261101496891396417700358, 12052035331942427066564715692558719518916522453370946264810246], 2097152)

def R13 : List (List Nat × Nat) := []

def R12 : List (List Nat × Nat) := ro12 :: R13

def R11 : List (List Nat × Nat) := ro11 :: R12

def R10 : List (List Nat × Nat) := ro10 :: R11

def R9 : List (List Nat × Nat) := ro9 :: R10

def R8 : List (List Nat × Nat) := ro8 :: R9

def R7 : List (List Nat × Nat) := ro7 :: R8

def R6 : List (List Nat × Nat) := ro6 :: R7

def R5 : List (List Nat × Nat) := ro5 :: R6

def R4 : List (List Nat × Nat) := ro4 :: R5

def R3 : List (List Nat × Nat) := ro3 :: R4

def R2 : List (List Nat × Nat) := ro2 :: R3

def R1 : List (List Nat × Nat) := ro1 :: R2

def R0 : List (List Nat × Nat) := ro0 :: R1

def nx (r : List Nat × Nat) (s c : Nat) : Nat := Nat.sub (Nat.add s (r.1.getD c 0)) r.2

theorem chkQ_split (r : List Nat × Nat) (R : List (List Nat × Nat)) (free : List Nat) (s : Nat) (bad : List Nat)
    (hb : ∀ c ∈ bad, chkQ R (ers c free) (nx r s c) = true)
    (hr : free.all (fun c => bad.contains c || chkQ R (ers c free) (nx r s c)) = true) :
    chkQ (r :: R) free s = true := by
  unfold chkQ
  simp only [Bool.or_eq_true, List.all_eq_true] at hr ⊢
  right
  intro c hc
  rcases hr c hc with h | h
  · exact hb c (by simpa using h)
  · exact h

theorem rows_eq : rowsOf LL = R0 := by decide +kernel

def S0 : Nat := pk (stOf [] LL (fun _ => 0))

theorem n0_15_3 : chkQ R3 (ers 3 (ers 15 (ers 0 cells0))) (nx ro2 (nx ro1 (nx ro0 S0 0) 15) 3) = true := by
  decide +kernel

theorem n0_15_12 : chkQ R3 (ers 12 (ers 15 (ers 0 cells0))) (nx ro2 (nx ro1 (nx ro0 S0 0) 15) 12) = true := by
  decide +kernel

theorem n0_15 : chkQ R2 (ers 15 (ers 0 cells0)) (nx ro1 (nx ro0 S0 0) 15) = true := by
  apply chkQ_split ro2 R3 _ _ [3, 12]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨n0_15_3, n0_15_12⟩
  · decide +kernel

theorem n0 : chkQ R1 (ers 0 cells0) (nx ro0 S0 0) = true := by
  apply chkQ_split ro1 R2 _ _ [15]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact n0_15
  · decide +kernel

theorem n3_12_0 : chkQ R3 (ers 0 (ers 12 (ers 3 cells0))) (nx ro2 (nx ro1 (nx ro0 S0 3) 12) 0) = true := by
  decide +kernel

theorem n3_12_15 : chkQ R3 (ers 15 (ers 12 (ers 3 cells0))) (nx ro2 (nx ro1 (nx ro0 S0 3) 12) 15) = true := by
  decide +kernel

theorem n3_12 : chkQ R2 (ers 12 (ers 3 cells0)) (nx ro1 (nx ro0 S0 3) 12) = true := by
  apply chkQ_split ro2 R3 _ _ [0, 15]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨n3_12_0, n3_12_15⟩
  · decide +kernel

theorem n3 : chkQ R1 (ers 3 cells0) (nx ro0 S0 3) = true := by
  apply chkQ_split ro1 R2 _ _ [12]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact n3_12
  · decide +kernel

theorem n12_3_0 : chkQ R3 (ers 0 (ers 3 (ers 12 cells0))) (nx ro2 (nx ro1 (nx ro0 S0 12) 3) 0) = true := by
  decide +kernel

theorem n12_3_15 : chkQ R3 (ers 15 (ers 3 (ers 12 cells0))) (nx ro2 (nx ro1 (nx ro0 S0 12) 3) 15) = true := by
  decide +kernel

theorem n12_3 : chkQ R2 (ers 3 (ers 12 cells0)) (nx ro1 (nx ro0 S0 12) 3) = true := by
  apply chkQ_split ro2 R3 _ _ [0, 15]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨n12_3_0, n12_3_15⟩
  · decide +kernel

theorem n12 : chkQ R1 (ers 12 cells0) (nx ro0 S0 12) = true := by
  apply chkQ_split ro1 R2 _ _ [3]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact n12_3
  · decide +kernel

theorem n15_0_3 : chkQ R3 (ers 3 (ers 0 (ers 15 cells0))) (nx ro2 (nx ro1 (nx ro0 S0 15) 0) 3) = true := by
  decide +kernel

theorem n15_0_12 : chkQ R3 (ers 12 (ers 0 (ers 15 cells0))) (nx ro2 (nx ro1 (nx ro0 S0 15) 0) 12) = true := by
  decide +kernel

theorem n15_0 : chkQ R2 (ers 0 (ers 15 cells0)) (nx ro1 (nx ro0 S0 15) 0) = true := by
  apply chkQ_split ro2 R3 _ _ [3, 12]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨n15_0_3, n15_0_12⟩
  · decide +kernel

theorem n15 : chkQ R1 (ers 15 cells0) (nx ro0 S0 15) = true := by
  apply chkQ_split ro1 R2 _ _ [0]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact n15_0
  · decide +kernel

theorem nroot : chkQ R0 cells0 S0 = true := by
  apply chkQ_split ro0 R1 _ _ [0, 3, 12, 15]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨n0, n3, n12, n15⟩
  · decide +kernel

open OMA.S_oeis_a261177 in
theorem toNat_sq (a b c d : ℕ) :
    (((((a : ℤ) - (b : ℤ)) ^ 2 + ((c : ℤ) - (d : ℤ)) ^ 2).toNat : ℕ) : ℤ) = ((a : ℤ) - b) ^ 2 + ((c : ℤ) - d) ^ 2 :=
  Int.toNat_of_nonneg (by positivity)

theorem clb0 (A B : ℕ) : ((clb A B 0 : ℕ) : ℤ) = ((A : ℤ) - B) ^ 2 := by
  rw [clb_eq]
  simp only [mul_zero, Nat.zero_le, if_true, Nat.sub_zero]
  rcases le_total A B with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add]; push_cast [h]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero]; push_cast [h]; ring

def cell (l : ℕ) : Fin 4 × Fin 4 := (⟨(l - 1) / 4 % 4, Nat.mod_lt _ (by norm_num)⟩, ⟨(l - 1) % 4, Nat.mod_lt _ (by norm_num)⟩)

theorem cell1 : cell 1 = ((0 : Fin 4), (0 : Fin 4)) := rfl
theorem cell2 : cell 2 = ((0 : Fin 4), (1 : Fin 4)) := rfl
theorem cell3 : cell 3 = ((0 : Fin 4), (2 : Fin 4)) := rfl
theorem cell4 : cell 4 = ((0 : Fin 4), (3 : Fin 4)) := rfl
theorem cell5 : cell 5 = ((1 : Fin 4), (0 : Fin 4)) := rfl
theorem cell6 : cell 6 = ((1 : Fin 4), (1 : Fin 4)) := rfl
theorem cell7 : cell 7 = ((1 : Fin 4), (2 : Fin 4)) := rfl
theorem cell8 : cell 8 = ((1 : Fin 4), (3 : Fin 4)) := rfl
theorem cell9 : cell 9 = ((2 : Fin 4), (0 : Fin 4)) := rfl
theorem cell10 : cell 10 = ((2 : Fin 4), (1 : Fin 4)) := rfl
theorem cell11 : cell 11 = ((2 : Fin 4), (2 : Fin 4)) := rfl
theorem cell12 : cell 12 = ((2 : Fin 4), (3 : Fin 4)) := rfl
theorem cell13 : cell 13 = ((3 : Fin 4), (0 : Fin 4)) := rfl
theorem cell14 : cell 14 = ((3 : Fin 4), (1 : Fin 4)) := rfl
theorem cell15 : cell 15 = ((3 : Fin 4), (2 : Fin 4)) := rfl
theorem cell16 : cell 16 = ((3 : Fin 4), (3 : Fin 4)) := rfl

def posF (t : Fin 4 × Fin 4 → Fin 4 × Fin 4) (l : ℕ) : ℕ := (finProdFinEquiv (t (cell l)) : ℕ)

theorem fpf_div (c : Fin 4 × Fin 4) : (finProdFinEquiv c : ℕ) / 4 = c.1 := by
  rw [finProdFinEquiv_apply_val]; have := c.2.isLt; omega

theorem fpf_mod (c : Fin 4 × Fin 4) : (finProdFinEquiv c : ℕ) % 4 = c.2 := by
  rw [finProdFinEquiv_apply_val]; have := c.2.isLt; omega

theorem posF_nodup (t : Fin 4 × Fin 4 → Fin 4 × Fin 4) (ht : Function.Injective t) : (LL.map (posF t)).Nodup := by
  have key : ∀ x ∈ LL, ∀ y ∈ LL, cell x = cell y → x = y := by decide
  apply List.Nodup.map_on _ (by decide)
  intro x hx y hy hxy
  exact key x hx y hy (ht (finProdFinEquiv.injective (Fin.ext hxy)))

theorem mem_cells0 (c : ℕ) (h : c < 16) : c ∈ cells0 := by
  simp only [cells0, List.mem_cons, List.not_mem_nil, or_false]; omega

theorem rr1 (c : Fin 4 × Fin 4) : (0 : ℤ) * ((2 * (((c.1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * (((c.2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 1 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) = 0 + ((rcv 1 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) := by
  revert c; decide

theorem rr2 (c : Fin 4 × Fin 4) : (8 : ℤ) * ((2 * (((c.1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * (((c.2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 2 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) = 16 + ((rcv 1 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) := by
  revert c; decide

theorem rr3 (c : Fin 4 × Fin 4) : (10 : ℤ) * ((2 * (((c.1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * (((c.2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 3 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) = 28 + ((rcv 1 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) := by
  revert c; decide

theorem rr4 (c : Fin 4 × Fin 4) : (16 : ℤ) * ((2 * (((c.1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * (((c.2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 4 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) = 88 + ((rcv 1 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) := by
  revert c; decide

theorem rr5 (c : Fin 4 × Fin 4) : (12 : ℤ) * ((2 * (((c.1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * (((c.2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 5 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) = 48 + ((rcv 1 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) := by
  revert c; decide

theorem rr6 (c : Fin 4 × Fin 4) : (22 : ℤ) * ((2 * (((c.1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * (((c.2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 6 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) = 148 + ((rcv 1 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) := by
  revert c; decide

theorem rr7 (c : Fin 4 × Fin 4) : (12 : ℤ) * ((2 * (((c.1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * (((c.2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 7 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) = 48 + ((rcv 1 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) := by
  revert c; decide

theorem rr8 (c : Fin 4 × Fin 4) : (24 : ℤ) * ((2 * (((c.1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * (((c.2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 8 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) = 184 + ((rcv 1 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) := by
  revert c; decide

theorem rr9 (c : Fin 4 × Fin 4) : (10 : ℤ) * ((2 * (((c.1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * (((c.2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 9 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) = 28 + ((rcv 1 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) := by
  revert c; decide

theorem rr10 (c : Fin 4 × Fin 4) : (20 : ℤ) * ((2 * (((c.1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * (((c.2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 10 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) = 128 + ((rcv 1 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) := by
  revert c; decide

theorem rr11 (c : Fin 4 × Fin 4) : (0 : ℤ) * ((2 * (((c.1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * (((c.2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 11 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) = 0 + ((rcv 1 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) := by
  revert c; decide

theorem rr12 (c : Fin 4 × Fin 4) : (30 : ℤ) * ((2 * (((c.1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * (((c.2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 12 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) = 292 + ((rcv 1 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) := by
  revert c; decide

theorem rr13 (c : Fin 4 × Fin 4) : (0 : ℤ) * ((2 * (((c.1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * (((c.2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 13 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) = 0 + ((rcv 1 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) := by
  revert c; decide

theorem rr14 (c : Fin 4 × Fin 4) : (20 : ℤ) * ((2 * (((c.1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * (((c.2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 14 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) = 128 + ((rcv 1 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) := by
  revert c; decide

theorem rr15 (c : Fin 4 × Fin 4) : (22 : ℤ) * ((2 * (((c.1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * (((c.2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 15 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) = 148 + ((rcv 1 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) := by
  revert c; decide

theorem rr16 (c : Fin 4 × Fin 4) : (24 : ℤ) * ((2 * (((c.1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * (((c.2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 16 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) = 184 + ((rcv 1 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) := by
  revert c; decide

theorem main28 (pos : ℕ → ℕ) (h16 : ∀ l ∈ LL, pos l < 16) (hnd : (LL.map pos).Nodup) :
    28 ≤ lbv (stOf LL [] pos) := by
  have hs : stOf [] LL pos = stOf [] LL (fun _ => 0) := by simp [stOf]
  have hc : chkQ (rowsOf LL) cells0 (pk (stOf [] LL pos)) = true := by
    rw [rows_eq, hs]; exact nroot
  have h := thmQ pos LL [] cells0 hc (fun l hl => mem_cells0 _ (h16 l hl)) hnd (by simpa using h16) (by decide)
  simpa using h
theorem cf0 : cf 0 = 1 := rfl
theorem cf1 : cf 1 = 2 := rfl
theorem cf2 : cf 2 = 2 := rfl
theorem cf3 : cf 3 = 4 := rfl
theorem cf4 : cf 4 = 2 := rfl
theorem cf5 : cf 5 = 6 := rfl
theorem cf6 : cf 6 = 4 := rfl
theorem fpf00 : (finProdFinEquiv ((0 : Fin 4), (0 : Fin 4)) : ℕ) = 0 := rfl
theorem fpf01 : (finProdFinEquiv ((0 : Fin 4), (1 : Fin 4)) : ℕ) = 1 := rfl
theorem fpf02 : (finProdFinEquiv ((0 : Fin 4), (2 : Fin 4)) : ℕ) = 2 := rfl
theorem fpf03 : (finProdFinEquiv ((0 : Fin 4), (3 : Fin 4)) : ℕ) = 3 := rfl
theorem fpf10 : (finProdFinEquiv ((1 : Fin 4), (0 : Fin 4)) : ℕ) = 4 := rfl
theorem fpf11 : (finProdFinEquiv ((1 : Fin 4), (1 : Fin 4)) : ℕ) = 5 := rfl
theorem fpf12 : (finProdFinEquiv ((1 : Fin 4), (2 : Fin 4)) : ℕ) = 6 := rfl
theorem fpf13 : (finProdFinEquiv ((1 : Fin 4), (3 : Fin 4)) : ℕ) = 7 := rfl
theorem fpf20 : (finProdFinEquiv ((2 : Fin 4), (0 : Fin 4)) : ℕ) = 8 := rfl
theorem fpf21 : (finProdFinEquiv ((2 : Fin 4), (1 : Fin 4)) : ℕ) = 9 := rfl
theorem fpf22 : (finProdFinEquiv ((2 : Fin 4), (2 : Fin 4)) : ℕ) = 10 := rfl
theorem fpf23 : (finProdFinEquiv ((2 : Fin 4), (3 : Fin 4)) : ℕ) = 11 := rfl
theorem fpf30 : (finProdFinEquiv ((3 : Fin 4), (0 : Fin 4)) : ℕ) = 12 := rfl
theorem fpf31 : (finProdFinEquiv ((3 : Fin 4), (1 : Fin 4)) : ℕ) = 13 := rfl
theorem fpf32 : (finProdFinEquiv ((3 : Fin 4), (2 : Fin 4)) : ℕ) = 14 := rfl
theorem fpf33 : (finProdFinEquiv ((3 : Fin 4), (3 : Fin 4)) : ℕ) = 15 := rfl
theorem rrP8 (t : Fin 4 × Fin 4 → Fin 4 × Fin 4) : (24 : ℤ) * ((2 * ((((t (cell 8)).1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * ((((t (cell 8)).2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 8 (cls (posF t 8)) : ℕ) : ℤ) = 184 + ((rcv 1 (cls (posF t 8)) : ℕ) : ℤ) := rr8 (t (cell 8))
theorem rrP16 (t : Fin 4 × Fin 4 → Fin 4 × Fin 4) : (24 : ℤ) * ((2 * ((((t (cell 16)).1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * ((((t (cell 16)).2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 16 (cls (posF t 16)) : ℕ) : ℤ) = 184 + ((rcv 1 (cls (posF t 16)) : ℕ) : ℤ) := rr16 (t (cell 16))
theorem rrP12 (t : Fin 4 × Fin 4 → Fin 4 × Fin 4) : (30 : ℤ) * ((2 * ((((t (cell 12)).1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * ((((t (cell 12)).2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 12 (cls (posF t 12)) : ℕ) : ℤ) = 292 + ((rcv 1 (cls (posF t 12)) : ℕ) : ℤ) := rr12 (t (cell 12))
theorem rrP6 (t : Fin 4 × Fin 4 → Fin 4 × Fin 4) : (22 : ℤ) * ((2 * ((((t (cell 6)).1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * ((((t (cell 6)).2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 6 (cls (posF t 6)) : ℕ) : ℤ) = 148 + ((rcv 1 (cls (posF t 6)) : ℕ) : ℤ) := rr6 (t (cell 6))
theorem rrP15 (t : Fin 4 × Fin 4 → Fin 4 × Fin 4) : (22 : ℤ) * ((2 * ((((t (cell 15)).1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * ((((t (cell 15)).2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 15 (cls (posF t 15)) : ℕ) : ℤ) = 148 + ((rcv 1 (cls (posF t 15)) : ℕ) : ℤ) := rr15 (t (cell 15))
theorem rrP4 (t : Fin 4 × Fin 4 → Fin 4 × Fin 4) : (16 : ℤ) * ((2 * ((((t (cell 4)).1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * ((((t (cell 4)).2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 4 (cls (posF t 4)) : ℕ) : ℤ) = 88 + ((rcv 1 (cls (posF t 4)) : ℕ) : ℤ) := rr4 (t (cell 4))
theorem rrP7 (t : Fin 4 × Fin 4 → Fin 4 × Fin 4) : (12 : ℤ) * ((2 * ((((t (cell 7)).1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * ((((t (cell 7)).2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 7 (cls (posF t 7)) : ℕ) : ℤ) = 48 + ((rcv 1 (cls (posF t 7)) : ℕ) : ℤ) := rr7 (t (cell 7))
theorem rrP14 (t : Fin 4 × Fin 4 → Fin 4 × Fin 4) : (20 : ℤ) * ((2 * ((((t (cell 14)).1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * ((((t (cell 14)).2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 14 (cls (posF t 14)) : ℕ) : ℤ) = 128 + ((rcv 1 (cls (posF t 14)) : ℕ) : ℤ) := rr14 (t (cell 14))
theorem rrP10 (t : Fin 4 × Fin 4 → Fin 4 × Fin 4) : (20 : ℤ) * ((2 * ((((t (cell 10)).1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * ((((t (cell 10)).2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 10 (cls (posF t 10)) : ℕ) : ℤ) = 128 + ((rcv 1 (cls (posF t 10)) : ℕ) : ℤ) := rr10 (t (cell 10))
theorem rrP5 (t : Fin 4 × Fin 4 → Fin 4 × Fin 4) : (12 : ℤ) * ((2 * ((((t (cell 5)).1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * ((((t (cell 5)).2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 5 (cls (posF t 5)) : ℕ) : ℤ) = 48 + ((rcv 1 (cls (posF t 5)) : ℕ) : ℤ) := rr5 (t (cell 5))
theorem rrP3 (t : Fin 4 × Fin 4 → Fin 4 × Fin 4) : (10 : ℤ) * ((2 * ((((t (cell 3)).1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * ((((t (cell 3)).2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 3 (cls (posF t 3)) : ℕ) : ℤ) = 28 + ((rcv 1 (cls (posF t 3)) : ℕ) : ℤ) := rr3 (t (cell 3))
theorem rrP9 (t : Fin 4 × Fin 4 → Fin 4 × Fin 4) : (10 : ℤ) * ((2 * ((((t (cell 9)).1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * ((((t (cell 9)).2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 9 (cls (posF t 9)) : ℕ) : ℤ) = 28 + ((rcv 1 (cls (posF t 9)) : ℕ) : ℤ) := rr9 (t (cell 9))
theorem rrP2 (t : Fin 4 × Fin 4 → Fin 4 × Fin 4) : (8 : ℤ) * ((2 * ((((t (cell 2)).1 : ℕ) : ℤ)) - 3) ^ 2 + (2 * ((((t (cell 2)).2 : ℕ) : ℤ)) - 3) ^ 2) +
    ((rcv 2 (cls (posF t 2)) : ℕ) : ℤ) = 16 + ((rcv 1 (cls (posF t 2)) : ℕ) : ℤ) := rr2 (t (cell 2))

theorem posF_div (t : Fin 4 × Fin 4 → Fin 4 × Fin 4) (l : ℕ) : posF t l / 4 = (t (cell l)).1 := fpf_div _
theorem posF_mod (t : Fin 4 × Fin 4 → Fin 4 × Fin 4) (l : ℕ) : posF t l % 4 = (t (cell l)).2 := fpf_mod _

theorem sX : ∑ c : Fin 4 × Fin 4, (((c.1 : ℕ) : ℤ)) = 24 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four]; decide
theorem sY : ∑ c : Fin 4 × Fin 4, (((c.2 : ℕ) : ℤ)) = 24 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four]; decide
theorem sX2 : ∑ c : Fin 4 × Fin 4, (((c.1 : ℕ) : ℤ)) ^ 2 = 56 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four]; decide
theorem sY2 : ∑ c : Fin 4 × Fin 4, (((c.2 : ℕ) : ℤ)) ^ 2 = 56 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four]; decide
theorem sB : ∑ c : Fin 4 × Fin 4, ((rcv 1 (cls (finProdFinEquiv c : ℕ)) : ℕ) : ℤ) = 1568 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four]; decide

theorem sumB (t : Fin 4 × Fin 4 → Fin 4 × Fin 4) (ht : Function.Bijective t) :
    (((rcv 1 (cls (posF t 1)) : ℕ) : ℤ) + ((rcv 1 (cls (posF t 2)) : ℕ) : ℤ) + ((rcv 1 (cls (posF t 3)) : ℕ) : ℤ) + ((rcv 1 (cls (posF t 4)) : ℕ) : ℤ)) + (((rcv 1 (cls (posF t 5)) : ℕ) : ℤ) + ((rcv 1 (cls (posF t 6)) : ℕ) : ℤ) + ((rcv 1 (cls (posF t 7)) : ℕ) : ℤ) + ((rcv 1 (cls (posF t 8)) : ℕ) : ℤ)) + (((rcv 1 (cls (posF t 9)) : ℕ) : ℤ) + ((rcv 1 (cls (posF t 10)) : ℕ) : ℤ) + ((rcv 1 (cls (posF t 11)) : ℕ) : ℤ) + ((rcv 1 (cls (posF t 12)) : ℕ) : ℤ)) + (((rcv 1 (cls (posF t 13)) : ℕ) : ℤ) + ((rcv 1 (cls (posF t 14)) : ℕ) : ℤ) + ((rcv 1 (cls (posF t 15)) : ℕ) : ℤ) + ((rcv 1 (cls (posF t 16)) : ℕ) : ℤ)) = 1568 := by
  have h := sB
  rw [← Equiv.sum_comp (Equiv.ofBijective t ht)] at h
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Equiv.ofBijective_apply] at h
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem key (σ : Equiv.Perm (Fin 4 × Fin 4)) :
    2 * ((∑ x : Fin 4 × Fin 4, ∑ y : Fin 4 × Fin 4, ((finProdFinEquiv x : ℕ) + 1).gcd ((finProdFinEquiv y : ℕ) + 1) * (((((σ.symm x).1 : ℕ) : ℤ) - (((σ.symm y).1 : ℕ) : ℤ)) ^ 2 + ((((σ.symm x).2 : ℕ) : ℤ) - (((σ.symm y).2 : ℕ) : ℤ)) ^ 2).toNat : ℕ) : ℤ) +
    ((lbv (stOf LL [] (posF σ.symm)) : ℕ) : ℤ) + ((rcv 1 (cls (posF σ.symm 1)) : ℕ) : ℤ) +
    ((rcv 1 (cls (posF σ.symm 11)) : ℕ) : ℤ) + ((rcv 1 (cls (posF σ.symm 13)) : ℕ) : ℤ) = 5596 := by
  have hX := sX2
  rw [← Equiv.sum_comp σ.symm (fun c => (((c.1 : ℕ) : ℤ)) ^ 2)] at hX
  have hY := sY2
  rw [← Equiv.sum_comp σ.symm (fun c => (((c.2 : ℕ) : ℤ)) ^ 2)] at hY
  have hXs : (∑ p, ((((σ.symm p).1 : ℕ) : ℤ))) ^ 2 = 576 := by
    rw [Equiv.sum_comp σ.symm (fun c => (((c.1 : ℕ) : ℤ))), sX]; norm_num
  have hYs : (∑ p, ((((σ.symm p).2 : ℕ) : ℤ))) ^ 2 = 576 := by
    rw [Equiv.sum_comp σ.symm (fun c => (((c.2 : ℕ) : ℤ))), sY]; norm_num
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four] at hX hY hXs hYs
  have hB := sumB σ.symm σ.symm.bijective
  have r8 := rrP8 σ.symm
  rw [cell8] at r8
  have r16 := rrP16 σ.symm
  rw [cell16] at r16
  have r12 := rrP12 σ.symm
  rw [cell12] at r12
  have r6 := rrP6 σ.symm
  rw [cell6] at r6
  have r15 := rrP15 σ.symm
  rw [cell15] at r15
  have r4 := rrP4 σ.symm
  rw [cell4] at r4
  have r7 := rrP7 σ.symm
  rw [cell7] at r7
  have r14 := rrP14 σ.symm
  rw [cell14] at r14
  have r10 := rrP10 σ.symm
  rw [cell10] at r10
  have r5 := rrP5 σ.symm
  rw [cell5] at r5
  have r3 := rrP3 σ.symm
  rw [cell3] at r3
  have r9 := rrP9 σ.symm
  rw [cell9] at r9
  have r2 := rrP2 σ.symm
  rw [cell2] at r2
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four, fpf00, fpf01, fpf02, fpf03, fpf10, fpf11, fpf12, fpf13, fpf20, fpf21, fpf22, fpf23, fpf30, fpf31, fpf32, fpf33, Nat.reduceAdd, Nat.reduceGcd, one_mul]
  simp only [lbv, stOf, LL, LT, gidx, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.zipWith_cons_cons, List.zipWith_nil_left, fl, cf0, cf1, cf2, cf3, cf4, cf5, cf6, posF_div, posF_mod, cell2, cell3, cell4, cell5, cell6, cell7, cell8, cell9,
    cell10, cell12, cell14, cell15, cell16, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    one_mul, zero_mul, add_zero, zero_add]
  push_cast [clb0, toNat_sq]
  linear_combination 64 * hX - 4 * hXs + 64 * hY - 4 * hYs + hB + r8 + r16 + r12 + r6 + r15 + r4 + r7 + r14 + r10 + r5 + r3 + r9 + r2

open OMA.S_oeis_a261177 in
theorem bridge (σ : Equiv.Perm (Fin 4 × Fin 4)) : val 4 (fun p => (finProdFinEquiv (σ p) : ℕ) + 1) ≤ 1392 := by
  have h28 := main28 (posF σ.symm) (fun l _ => lt_of_lt_of_eq (finProdFinEquiv (σ.symm (cell l))).isLt (by norm_num))
    (posF_nodup σ.symm σ.symm.injective)
  have hk := key σ
  unfold val
  apply Nat.div_le_of_le_mul
  rw [← Equiv.sum_comp σ.symm]
  simp only [Equiv.apply_symm_apply]
  conv_lhs => arg 2; ext p; rw [← Equiv.sum_comp σ.symm]
  simp only [Equiv.apply_symm_apply]
  omega

end A261177H2N

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1.H2 := by
  intro n hn σ
  subst hn
  exact A261177H2N.bridge σ
