import OMAStatements.S_mo_512386
import Mathlib

open scoped BigOperators

namespace OMA.Aux512386
open OMA.S_mo_512386 MvPolynomial

-- The formula matrix

noncomputable def Fm (n : ℕ) : Matrix (Index n) (Index n) (MvPolynomial ℕ ℤ) :=
  fun r c => monomial (if c.val = 0 then 0 else Finsupp.single (c.val - rowShift n r) 1)
    (entryWeight n r c)

def NN (n : ℕ) : ℕ := n - 1 + n

def rsN (n r : ℕ) : ℕ := if r < n - 1 then r else r - (n - 1)

def ewN (n r c : ℕ) : ℤ :=
  if c < rsN n r then 0
  else if r < n - 1 then (if c - rsN n r ≤ n then 1 else 0) else ((n - (c - rsN n r) : ℕ) : ℤ)

/-- DP matrix: row k is column `NN n - 1 - k` of `Fm n`, column j is row j of `Fm n`. -/
noncomputable def A (n : ℕ) (k j : ℕ) : MvPolynomial ℕ ℤ :=
  if h : k < NN n ∧ j < NN n then Fm n ⟨j, h.2⟩ ⟨NN n - 1 - k, by have := h.1; unfold NN at this ⊢; lia⟩ else 0

/-- Laplace expansion along the first row, on lists of row and column indices. -/
noncomputable def lap {R : Type*} [CommRing R] (B : ℕ → ℕ → R) : List ℕ → List ℕ → R
  | [], _ => 1
  | r :: rs, cols => ∑ p : Fin cols.length, (-1) ^ (p : ℕ) * B r cols[p] * lap B rs (cols.eraseIdx p)

-- Targets

noncomputable def toF (a : List ℕ) : ℕ →₀ ℕ :=
  ∑ i ∈ Finset.range a.length, Finsupp.single i (a.getD i 0)

def pk : List ℕ → ℕ
  | [] => 0
  | x :: l => x + 16 * pk l

/-- big-endian pack, increasing along gen's lexicographic order -/
def pkr (a : List ℕ) : ℕ := a.foldl (fun s x => 16 * s + x) 0

def key0 (n : ℕ) (a : List ℕ) : ℕ := pk a * 2 ^ NN n + (2 ^ NN n - 1)

def par0 (n : ℕ) : ℕ := ((List.range (NN n)).filter (fun j => j % 2 == 1)).foldr (fun j s => 2 ^ j + s) 0

def wsum : ℕ → List ℕ → ℕ
  | _, [] => 0
  | pos, x :: l => pos * x + wsum (pos + 1) l

def gen : ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, d, w => if d = 0 ∧ w = 0 then [[]] else []
  | len + 1, pos, d, w => (List.range (d + 1)).flatMap
      (fun x => if pos * x ≤ w then (gen len (pos + 1) (d - x) (w - pos * x)).map (x :: ·) else [])

def sortedB : List ℕ → Bool
  | a :: b :: l => Nat.blt a b && sortedB (b :: l)
  | _ => true

-- The kernel DP

/-- table entry: (key, par, value); key = budget * 2^NN + S -/
abbrev Tab := List (ℕ × ℕ × ℤ)
/-- row entry: (j, digit shift, isConst, delta, U, w) -/
abbrev Ent := ℕ × ℕ × Bool × ℕ × ℕ × ℤ

def mkRow (n c : ℕ) : List Ent :=
  (List.range (NN n)).filterMap (fun r =>
    if c < rsN n r then none else
    if ewN n r c = 0 then none else
    some (r, NN n + 4 * (c - rsN n r), decide (c = 0),
      2 ^ r + (if c = 0 then 0 else 16 ^ (c - rsN n r) * 2 ^ NN n), 2 ^ NN n - 2 ^ (r + 1), ewN n r c))

def mkRows (n : ℕ) : List (List Ent) := (List.range (NN n)).map (fun k => mkRow n (NN n - 1 - k))

noncomputable def izero (c : ℤ) : Bool :=
  Int.casesOn (motive := fun _ => Bool) c (fun k => Nat.beq k 0) (fun _ => false)

noncomputable def stream (e : Ent) (T : Tab) : Tab :=
  List.rec (motive := fun _ => Tab) []
    (fun x _ ih => cond (Nat.beq (Nat.land (Nat.shiftRight x.1 e.1) 1) 0) ih
      (cond (e.2.2.1 || !Nat.beq (Nat.land (Nat.shiftRight x.1 e.2.1) 15) 0)
        ((Nat.sub x.1 e.2.2.2.1, Nat.xor x.2.1 e.2.2.2.2.1,
          cond (Nat.beq (Nat.land (Nat.shiftRight x.2.1 e.1) 1) 0) (Int.mul e.2.2.2.2.2 x.2.2)
            (Int.neg (Int.mul e.2.2.2.2.2 x.2.2))) :: ih)
        ih)) T

noncomputable def mergeGo (a : ℕ × ℕ × ℤ) (p : Tab) (rec : Tab → Tab) : Tab → Tab :=
  fun q => List.rec (motive := fun _ => Tab) (a :: p)
    (fun b q' ih => cond (Nat.blt b.1 a.1) (b :: ih)
      (cond (Nat.beq b.1 a.1)
        (cond (izero (Int.add a.2.2 b.2.2)) (rec q') ((a.1, a.2.1, Int.add a.2.2 b.2.2) :: rec q'))
        (a :: rec (b :: q')))) q

noncomputable def merge : Tab → Tab → Tab :=
  fun p => List.rec (motive := fun _ => Tab → Tab) (fun q => q) (fun a p' ih => mergeGo a p' ih) p

noncomputable def mergeAll (L : List Tab) : Tab :=
  List.rec (motive := fun _ => Tab) [] (fun t _ ih => merge t ih) L

noncomputable def stepRow (es : List Ent) (T : Tab) : Tab :=
  mergeAll (List.rec (motive := fun _ => List Tab) [] (fun e _ ih => stream e T :: ih) es)

noncomputable def runRows (rows : List (List Ent)) (T : Tab) : Tab :=
  List.rec (motive := fun _ => Tab → Tab) (fun T => T) (fun es _ ih T => ih (stepRow es T)) rows T

noncomputable def total (T : Tab) : ℤ :=
  List.rec (motive := fun _ => ℤ) 0 (fun x _ ih => Int.add x.2.2 ih) T

/-- the DP coefficient for a key -/
noncomputable def cf (n : ℕ) (key : ℕ) : ℤ := total (runRows (mkRows n) [(key, par0 n, 1)])

noncomputable def cnt (n : ℕ) (L : List (List ℕ)) : ℕ :=
  (L.filter (fun a => !izero (cf n (key0 n a)))).length

end OMA.Aux512386
namespace OMA.Aux512386

noncomputable def lapp (a b : List (List ℕ)) : List (List ℕ) :=
  List.rec (motive := fun _ => List (List ℕ)) b (fun x _ ih => x :: ih) a

noncomputable def mapc (x : ℕ) (l : List (List ℕ)) : List (List ℕ) :=
  List.rec (motive := fun _ => List (List ℕ)) [] (fun t _ ih => (x :: t) :: ih) l

noncomputable def xloop (g : ℕ → List (List ℕ)) (m : ℕ) : ℕ → List (List ℕ) :=
  Nat.rec (motive := fun _ => ℕ → List (List ℕ)) (fun _ => []) (fun _ rec x => lapp (g x) (rec (Nat.add x 1))) m

noncomputable def gbody (len pos d w : ℕ) (ih : ℕ → ℕ → ℕ → List (List ℕ)) (x : ℕ) : List (List ℕ) :=
  cond (Nat.ble (Nat.mul pos x) w && Nat.ble (Nat.mul (Nat.add pos 1) (Nat.sub d x)) (Nat.sub w (Nat.mul pos x))
      && Nat.ble (Nat.add (Nat.sub w (Nat.mul pos x)) (Nat.sub d x)) (Nat.mul (Nat.add (Nat.add pos 1) len) (Nat.sub d x)))
    (mapc x (ih (Nat.add pos 1) (Nat.sub d x) (Nat.sub w (Nat.mul pos x)))) []

noncomputable def gen3 (len : ℕ) : ℕ → ℕ → ℕ → List (List ℕ) :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ))
    (fun _ d w => cond (Nat.beq d 0 && Nat.beq w 0) [[]] [])
    (fun len ih pos d w => xloop (gbody len pos d w ih) (Nat.add d 1) 0) len

end OMA.Aux512386
namespace OMA.Aux512386
noncomputable def unpkr (m : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ rec k => rec (Nat.div k 16) ++ [Nat.mod k 16]) m
end OMA.Aux512386
namespace OMA.Aux512386
open OMA.S_mo_512386


def cK1_0 : List ℕ := [0]
def h1_0 : cnt 1 ((cK1_0).map (unpkr 2)) = 1 := by decide +kernel
def Kseg1_0 : List (List ℕ) := [cK1_0]
def Ks1 : List (List ℕ) := [(Kseg1_0).flatten]
def gx1_0 : ((gbody 1 0 0 0 (gen3 1) 0).map pkr == (Ks1)[0]'(by decide)) = true := by decide +kernel
def srt1 : sortedB (Ks1).flatten = true := by decide +kernel

def cK2_0 : List ℕ := [32]
def h2_0 : cnt 2 ((cK2_0).map (unpkr 3)) = 1 := by decide +kernel
def Kseg2_0 : List (List ℕ) := [cK2_0]
def cK2_1 : List ℕ := [257]
def h2_1 : cnt 2 ((cK2_1).map (unpkr 3)) = 1 := by decide +kernel
def Kseg2_1 : List (List ℕ) := [cK2_1]
def Kseg2_2 : List (List ℕ) := []
def Ks2 : List (List ℕ) := [(Kseg2_0).flatten, (Kseg2_1).flatten, (Kseg2_2).flatten]
def gx2_0 : ((gbody 2 0 2 2 (gen3 2) 0).map pkr == (Ks2)[0]'(by decide)) = true := by decide +kernel
def gx2_1 : ((gbody 2 0 2 2 (gen3 2) 1).map pkr == (Ks2)[1]'(by decide)) = true := by decide +kernel
def gx2_2 : ((gbody 2 0 2 2 (gen3 2) 2).map pkr == (Ks2)[2]'(by decide)) = true := by decide +kernel
def srt2 : sortedB (Ks2).flatten = true := by decide +kernel

def cK3_0 : List ℕ := [544, 769]
def h3_0 : cnt 3 ((cK3_0).map (unpkr 4)) = 2 := by decide +kernel
def Kseg3_0 : List (List ℕ) := [cK3_0]
def cK3_1 : List ℕ := [4144, 4369]
def h3_1 : cnt 3 ((cK3_1).map (unpkr 4)) = 2 := by decide +kernel
def Kseg3_1 : List (List ℕ) := [cK3_1]
def cK3_2 : List ℕ := [8194]
def h3_2 : cnt 3 ((cK3_2).map (unpkr 4)) = 1 := by decide +kernel
def Kseg3_2 : List (List ℕ) := [cK3_2]
def Kseg3_3 : List (List ℕ) := []
def Kseg3_4 : List (List ℕ) := []
def Ks3 : List (List ℕ) := [(Kseg3_0).flatten, (Kseg3_1).flatten, (Kseg3_2).flatten, (Kseg3_3).flatten, (Kseg3_4).flatten]
def gx3_0 : ((gbody 3 0 4 6 (gen3 3) 0).map pkr == (Ks3)[0]'(by decide)) = true := by decide +kernel
def gx3_1 : ((gbody 3 0 4 6 (gen3 3) 1).map pkr == (Ks3)[1]'(by decide)) = true := by decide +kernel
def gx3_2 : ((gbody 3 0 4 6 (gen3 3) 2).map pkr == (Ks3)[2]'(by decide)) = true := by decide +kernel
def gx3_3 : ((gbody 3 0 4 6 (gen3 3) 3).map pkr == (Ks3)[3]'(by decide)) = true := by decide +kernel
def gx3_4 : ((gbody 3 0 4 6 (gen3 3) 4).map pkr == (Ks3)[4]'(by decide)) = true := by decide +kernel
def srt3 : sortedB (Ks3).flatten = true := by decide +kernel

def cK4_0 : List ℕ := [1536, 5136, 8736, 8961, 12336, 12561, 16386]
def h4_0 : cnt 4 ((cK4_0).map (unpkr 5)) = 5 := by decide +kernel
def Kseg4_0 : List (List ℕ) := [cK4_0]
def cK4_1 : List ℕ := [66336, 66561, 69936, 70161, 73761, 73986]
def h4_1 : cnt 4 ((cK4_1).map (unpkr 5)) = 6 := by decide +kernel
def Kseg4_1 : List (List ℕ) := [cK4_1]
def cK4_2 : List ℕ := [131136, 131361, 131586, 135186]
def h4_2 : cnt 4 ((cK4_2).map (unpkr 5)) = 4 := by decide +kernel
def Kseg4_2 : List (List ℕ) := [cK4_2]
def cK4_3 : List ℕ := [196611]
def h4_3 : cnt 4 ((cK4_3).map (unpkr 5)) = 1 := by decide +kernel
def Kseg4_3 : List (List ℕ) := [cK4_3]
def Kseg4_4 : List (List ℕ) := []
def Kseg4_5 : List (List ℕ) := []
def Kseg4_6 : List (List ℕ) := []
def Ks4 : List (List ℕ) := [(Kseg4_0).flatten, (Kseg4_1).flatten, (Kseg4_2).flatten, (Kseg4_3).flatten, (Kseg4_4).flatten, (Kseg4_5).flatten, (Kseg4_6).flatten]
def gx4_0 : ((gbody 4 0 6 12 (gen3 4) 0).map pkr == (Ks4)[0]'(by decide)) = true := by decide +kernel
def gx4_1 : ((gbody 4 0 6 12 (gen3 4) 1).map pkr == (Ks4)[1]'(by decide)) = true := by decide +kernel
def gx4_2 : ((gbody 4 0 6 12 (gen3 4) 2).map pkr == (Ks4)[2]'(by decide)) = true := by decide +kernel
def gx4_3 : ((gbody 4 0 6 12 (gen3 4) 3).map pkr == (Ks4)[3]'(by decide)) = true := by decide +kernel
def gx4_4 : ((gbody 4 0 6 12 (gen3 4) 4).map pkr == (Ks4)[4]'(by decide)) = true := by decide +kernel
def gx4_5 : ((gbody 4 0 6 12 (gen3 4) 5).map pkr == (Ks4)[5]'(by decide)) = true := by decide +kernel
def gx4_6 : ((gbody 4 0 6 12 (gen3 4) 6).map pkr == (Ks4)[6]'(by decide)) = true := by decide +kernel
def srt4 : sortedB (Ks4).flatten = true := by decide +kernel

def cK5_0 : List ℕ := [17408, 21008, 24608, 24833, 75008, 78608, 82208, 82433, 86033, 132608, 136208, 139808, 140033, 143408, 143633, 147458, 197408, 197633, 201008, 201233, 204833, 205058, 262208, 262433, 262658, 266258, 327683]
def h5_0 : cnt 5 ((cK5_0).map (unpkr 6)) = 16 := by decide +kernel
def Kseg5_0 : List (List ℕ) := [cK5_0]
def cK5_1 : List ℕ := [1054208, 1057808, 1061408, 1061633, 1065008, 1065233, 1069058, 1115408, 1119008, 1119233, 1122608, 1122833, 1126433, 1126658, 1180208, 1180433, 1183808, 1184033, 1184258, 1187858, 1245233, 1245458, 1249283]
def h5_1 : cnt 5 ((cK5_1).map (unpkr 6)) = 20 := by decide +kernel
def Kseg5_1 : List (List ℕ) := [cK5_1]
def cK5_2 : List ℕ := [2098208, 2098433, 2101808, 2102033, 2105408, 2105633, 2105858, 2109458, 2163008, 2163233, 2163458, 2166833, 2167058, 2170883, 2228258, 2228483]
def h5_2 : cnt 5 ((cK5_2).map (unpkr 6)) = 16 := by decide +kernel
def Kseg5_2 : List (List ℕ) := [cK5_2]
def cK5_3 : List ℕ := [3145808, 3146033, 3146258, 3149858, 3150083, 3211283]
def h5_3 : cnt 5 ((cK5_3).map (unpkr 6)) = 6 := by decide +kernel
def Kseg5_3 : List (List ℕ) := [cK5_3]
def cK5_4 : List ℕ := [4194308]
def h5_4 : cnt 5 ((cK5_4).map (unpkr 6)) = 1 := by decide +kernel
def Kseg5_4 : List (List ℕ) := [cK5_4]
def Kseg5_5 : List (List ℕ) := []
def Kseg5_6 : List (List ℕ) := []
def Kseg5_7 : List (List ℕ) := []
def Kseg5_8 : List (List ℕ) := []
def Ks5 : List (List ℕ) := [(Kseg5_0).flatten, (Kseg5_1).flatten, (Kseg5_2).flatten, (Kseg5_3).flatten, (Kseg5_4).flatten, (Kseg5_5).flatten, (Kseg5_6).flatten, (Kseg5_7).flatten, (Kseg5_8).flatten]
def gx5_0 : ((gbody 5 0 8 20 (gen3 5) 0).map pkr == (Ks5)[0]'(by decide)) = true := by decide +kernel
def gx5_1 : ((gbody 5 0 8 20 (gen3 5) 1).map pkr == (Ks5)[1]'(by decide)) = true := by decide +kernel
def gx5_2 : ((gbody 5 0 8 20 (gen3 5) 2).map pkr == (Ks5)[2]'(by decide)) = true := by decide +kernel
def gx5_3 : ((gbody 5 0 8 20 (gen3 5) 3).map pkr == (Ks5)[3]'(by decide)) = true := by decide +kernel
def gx5_4 : ((gbody 5 0 8 20 (gen3 5) 4).map pkr == (Ks5)[4]'(by decide)) = true := by decide +kernel
def gx5_5 : ((gbody 5 0 8 20 (gen3 5) 5).map pkr == (Ks5)[5]'(by decide)) = true := by decide +kernel
def gx5_6 : ((gbody 5 0 8 20 (gen3 5) 6).map pkr == (Ks5)[6]'(by decide)) = true := by decide +kernel
def gx5_7 : ((gbody 5 0 8 20 (gen3 5) 7).map pkr == (Ks5)[7]'(by decide)) = true := by decide +kernel
def gx5_8 : ((gbody 5 0 8 20 (gen3 5) 8).map pkr == (Ks5)[8]'(by decide)) = true := by decide +kernel
def srt5 : sortedB (Ks5).flatten = true := by decide +kernel

def cK6_0 : List ℕ := [40960, 98560, 156160, 159760, 213760, 217360, 221185, 271360, 274960, 278560, 278785, 328960, 332560, 336160, 336385, 339985, 393760, 393985, 397360, 397585, 401410, 458785, 459010, 1077760, 1081360, 1135360, 1138960, 1142785, 1192960, 1196560, 1200160, 1200385, 1250560, 1254160, 1257760, 1257985, 1261585, 1311760, 1315360, 1315585, 1318960, 1319185, 1323010, 1376560, 1376785, 1380385, 1380610, 1441810, 2114560, 2118160, 2121760]
def h6_0 : cnt 6 ((cK6_0).map (unpkr 7)) = 0 := by decide +kernel
def cK6_1 : List ℕ := [2121985, 2172160, 2175760, 2179360, 2179585, 2183185, 2229760, 2233360, 2236960, 2237185, 2240560, 2240785, 2244610, 2294560, 2294785, 2298160, 2298385, 2301985, 2302210, 2359360, 2359585, 2359810, 2363410, 2424835, 3151360, 3154960, 3158560, 3158785, 3162160, 3162385, 3166210, 3212560, 3216160, 3216385]
def h6_1 : cnt 6 ((cK6_1).map (unpkr 7)) = 23 := by decide +kernel
def cK6_2 : List ℕ := [3219760, 3219985, 3223585, 3223810, 3277360, 3277585, 3280960, 3281185, 3281410, 3285010, 3342385, 3342610, 3346435, 4195360, 4195585, 4198960, 4199185, 4202560]
def h6_2 : cnt 6 ((cK6_2).map (unpkr 7)) = 18 := by decide +kernel
def cK6_3 : List ℕ := [4202785, 4203010, 4206610, 4260160, 4260385, 4260610, 4263985, 4264210, 4268035, 4325410, 4325635, 5242960, 5243185, 5243410]
def h6_3 : cnt 6 ((cK6_3).map (unpkr 7)) = 14 := by decide +kernel
def cK6_4 : List ℕ := [5247010, 5247235, 5308435, 6291460]
def h6_4 : cnt 6 ((cK6_4).map (unpkr 7)) = 4 := by decide +kernel
def Kseg6_0 : List (List ℕ) := [cK6_0, cK6_1, cK6_2, cK6_3, cK6_4]
def cK6_5 : List ℕ := [16802560, 16806160, 16809985, 16860160, 16863760, 16867360, 16867585, 16917760, 16921360, 16924960, 16925185, 16928785, 16975360, 16978960, 16982560, 16982785, 16986160, 16986385, 16990210, 17040160, 17040385, 17043760, 17043985, 17047585, 17047810, 17104960, 17105185, 17105410, 17109010, 17170435, 17839360, 17842960, 17846560, 17846785, 17850385, 17896960, 17900560, 17904160]
def h6_5 : cnt 6 ((cK6_5).map (unpkr 7)) = 17 := by decide +kernel
def cK6_6 : List ℕ := [17904385, 17907760, 17907985, 17911810, 17958160, 17961760, 17961985, 17965360, 17965585, 17969185, 17969410, 18022960, 18023185, 18026560, 18026785, 18027010, 18030610]
def h6_6 : cnt 6 ((cK6_6).map (unpkr 7)) = 16 := by decide +kernel
def cK6_7 : List ℕ := [18087985, 18088210, 18092035, 18876160, 18879760, 18883360, 18883585, 18886960, 18887185, 18890785, 18891010, 18940960, 18941185, 18944560, 18944785, 18948160]
def h6_7 : cnt 6 ((cK6_7).map (unpkr 7)) = 13 := by decide +kernel
def cK6_8 : List ℕ := [18948385, 18948610, 18952210, 19005760, 19005985, 19006210, 19009585, 19009810, 19013635]
def h6_8 : cnt 6 ((cK6_8).map (unpkr 7)) = 9 := by decide +kernel
def cK6_9 : List ℕ := [19071010, 19071235, 19923760, 19923985, 19927360, 19927585, 19927810, 19931185, 19931410, 19935235]
def h6_9 : cnt 6 ((cK6_9).map (unpkr 7)) = 10 := by decide +kernel
def cK6_10 : List ℕ := [19988560, 19988785, 19989010, 19992610, 19992835, 20054035, 20971585]
def h6_10 : cnt 6 ((cK6_10).map (unpkr 7)) = 7 := by decide +kernel
def cK6_11 : List ℕ := [20971810, 20972035, 20975635, 21037060]
def h6_11 : cnt 6 ((cK6_11).map (unpkr 7)) = 4 := by decide +kernel
def Kseg6_1 : List (List ℕ) := [cK6_5, cK6_6, cK6_7, cK6_8, cK6_9, cK6_10, cK6_11]
def cK6_12 : List ℕ := [33564160, 33567760, 33571360, 33571585, 33574960, 33575185, 33579010, 33621760, 33625360, 33628960, 33629185, 33632560, 33632785, 33636385, 33636610, 33686560, 33686785, 33690160, 33690385]
def h6_12 : cnt 6 ((cK6_12).map (unpkr 7)) = 15 := by decide +kernel
def cK6_13 : List ℕ := [33693760, 33693985, 33694210, 33697810, 33751360, 33751585, 33751810, 33755185, 33755410, 33759235]
def h6_13 : cnt 6 ((cK6_13).map (unpkr 7)) = 10 := by decide +kernel
def cK6_14 : List ℕ := [33816610, 33816835, 34604560, 34608160, 34608385, 34611760, 34611985, 34615360, 34615585, 34615810, 34619410]
def h6_14 : cnt 6 ((cK6_14).map (unpkr 7)) = 10 := by decide +kernel
def cK6_15 : List ℕ := [34669360, 34669585, 34672960, 34673185, 34673410]
def h6_15 : cnt 6 ((cK6_15).map (unpkr 7)) = 5 := by decide +kernel
def cK6_16 : List ℕ := [34676785, 34677010, 34680835, 34734160, 34734385]
def h6_16 : cnt 6 ((cK6_16).map (unpkr 7)) = 5 := by decide +kernel
def cK6_17 : List ℕ := [34734610, 34738210, 34738435, 34799635, 35652160, 35652385, 35652610]
def h6_17 : cnt 6 ((cK6_17).map (unpkr 7)) = 7 := by decide +kernel
def cK6_18 : List ℕ := [35655760, 35655985, 35656210, 35659810, 35660035]
def h6_18 : cnt 6 ((cK6_18).map (unpkr 7)) = 5 := by decide +kernel
def cK6_19 : List ℕ := [35717185, 35717410, 35717635, 35721235, 35782660, 36700210]
def h6_19 : cnt 6 ((cK6_19).map (unpkr 7)) = 6 := by decide +kernel
def cK6_20 : List ℕ := [36700435, 36704260]
def h6_20 : cnt 6 ((cK6_20).map (unpkr 7)) = 2 := by decide +kernel
def Kseg6_2 : List (List ℕ) := [cK6_12, cK6_13, cK6_14, cK6_15, cK6_16, cK6_17, cK6_18, cK6_19, cK6_20]
def cK6_21 : List ℕ := [50332960, 50333185, 50336560, 50336785, 50340160, 50340385, 50340610, 50343985]
def h6_21 : cnt 6 ((cK6_21).map (unpkr 7)) = 8 := by decide +kernel
def cK6_22 : List ℕ := [50344210, 50348035, 50397760, 50397985, 50398210, 50401360]
def h6_22 : cnt 6 ((cK6_22).map (unpkr 7)) = 6 := by decide +kernel
def cK6_23 : List ℕ := [50401585, 50401810, 50405410, 50405635]
def h6_23 : cnt 6 ((cK6_23).map (unpkr 7)) = 4 := by decide +kernel
def cK6_24 : List ℕ := [50462785, 50463010, 50463235, 50466835, 50528260, 51380560]
def h6_24 : cnt 6 ((cK6_24).map (unpkr 7)) = 6 := by decide +kernel
def cK6_25 : List ℕ := [51380785, 51381010, 51384385, 51384610]
def h6_25 : cnt 6 ((cK6_25).map (unpkr 7)) = 4 := by decide +kernel
def cK6_26 : List ℕ := [51384835, 51388435, 51445810, 51446035, 51449860, 52428835, 52429060]
def h6_26 : cnt 6 ((cK6_26).map (unpkr 7)) = 7 := by decide +kernel
def Kseg6_3 : List (List ℕ) := [cK6_21, cK6_22, cK6_23, cK6_24, cK6_25, cK6_26]
def cK6_27 : List ℕ := [67108960, 67109185, 67109410, 67109635, 67113010, 67113235, 67117060]
def h6_27 : cnt 6 ((cK6_27).map (unpkr 7)) = 7 := by decide +kernel
def cK6_28 : List ℕ := [67174435, 67174660, 68157460]
def h6_28 : cnt 6 ((cK6_28).map (unpkr 7)) = 3 := by decide +kernel
def Kseg6_4 : List (List ℕ) := [cK6_27, cK6_28]
def cK6_29 : List ℕ := [83886085]
def h6_29 : cnt 6 ((cK6_29).map (unpkr 7)) = 1 := by decide +kernel
def Kseg6_5 : List (List ℕ) := [cK6_29]
def Kseg6_6 : List (List ℕ) := []
def Kseg6_7 : List (List ℕ) := []
def Kseg6_8 : List (List ℕ) := []
def Kseg6_9 : List (List ℕ) := []
def Kseg6_10 : List (List ℕ) := []
def Ks6 : List (List ℕ) := [(Kseg6_0).flatten, (Kseg6_1).flatten, (Kseg6_2).flatten, (Kseg6_3).flatten, (Kseg6_4).flatten, (Kseg6_5).flatten, (Kseg6_6).flatten, (Kseg6_7).flatten, (Kseg6_8).flatten, (Kseg6_9).flatten, (Kseg6_10).flatten]
def gx6_0 : ((gbody 6 0 10 30 (gen3 6) 0).map pkr == (Ks6)[0]'(by decide)) = true := by decide +kernel
def gx6_1 : ((gbody 6 0 10 30 (gen3 6) 1).map pkr == (Ks6)[1]'(by decide)) = true := by decide +kernel
def gx6_2 : ((gbody 6 0 10 30 (gen3 6) 2).map pkr == (Ks6)[2]'(by decide)) = true := by decide +kernel
def gx6_3 : ((gbody 6 0 10 30 (gen3 6) 3).map pkr == (Ks6)[3]'(by decide)) = true := by decide +kernel
def gx6_4 : ((gbody 6 0 10 30 (gen3 6) 4).map pkr == (Ks6)[4]'(by decide)) = true := by decide +kernel
def gx6_5 : ((gbody 6 0 10 30 (gen3 6) 5).map pkr == (Ks6)[5]'(by decide)) = true := by decide +kernel
def gx6_6 : ((gbody 6 0 10 30 (gen3 6) 6).map pkr == (Ks6)[6]'(by decide)) = true := by decide +kernel
def gx6_7 : ((gbody 6 0 10 30 (gen3 6) 7).map pkr == (Ks6)[7]'(by decide)) = true := by decide +kernel
def gx6_8 : ((gbody 6 0 10 30 (gen3 6) 8).map pkr == (Ks6)[8]'(by decide)) = true := by decide +kernel
def gx6_9 : ((gbody 6 0 10 30 (gen3 6) 9).map pkr == (Ks6)[9]'(by decide)) = true := by decide +kernel
def gx6_10 : ((gbody 6 0 10 30 (gen3 6) 10).map pkr == (Ks6)[10]'(by decide)) = true := by decide +kernel
def srt6 : sortedB (Ks6).flatten = true := by decide +kernel

def cK7_0 : List ℕ := [417792, 475392, 532992, 536592, 590592, 594192, 598017, 655392, 655617, 1339392, 1396992, 1454592, 1458192, 1512192, 1515792, 1519617, 1573392, 1576992, 1577217, 1638417, 2260992, 2318592, 2376192, 2379792, 2433792, 2437392, 2441217, 2491392, 2494992, 2498592, 2498817, 2556192, 2556417, 2560017, 2621442, 3182592, 3240192, 3297792, 3301392, 3355392, 3358992, 3362817, 3412992, 3416592, 3420192, 3420417, 3474192, 3477792, 3478017, 3481617, 3538992, 3539217, 3543042, 4219392, 4222992, 4276992, 4280592]
def h7_0 : cnt 7 ((cK7_0).map (unpkr 8)) = 0 := by decide +kernel
def cK7_1 : List ℕ := [4284417, 4334592, 4338192, 4341792, 4342017, 4392192, 4395792, 4399392, 4399617, 4403217, 4456992, 4457217, 4460592, 4460817, 4464642, 4522017, 4522242, 5256192, 5259792, 5263392, 5263617, 5313792, 5317392, 5320992, 5321217, 5324817, 5374992, 5378592, 5378817, 5382192, 5382417, 5386242, 5439792, 5440017, 5443617, 5443842, 5505042, 6292992, 6296592, 6300192, 6300417, 6303792, 6304017, 6307842, 6357792, 6358017, 6361392]
def h7_1 : cnt 7 ((cK7_1).map (unpkr 8)) = 0 := by decide +kernel
def cK7_2 : List ℕ := [6361617, 6365217, 6365442, 6422592, 6422817, 6423042, 6426642, 6488067, 7340592, 7340817, 7344192, 7344417, 7344642, 7348242, 7405617, 7405842, 7409667, 8388642, 8388867, 17006592, 17064192, 17121792, 17125392, 17179392, 17182992, 17186817, 17236992, 17240592, 17244192, 17244417, 17301792, 17302017, 17305617, 17367042, 17928192, 17985792, 18043392, 18046992, 18100992]
def h7_2 : cnt 7 ((cK7_2).map (unpkr 8)) = 0 := by decide +kernel
def cK7_3 : List ℕ := [18104592, 18108417, 18158592, 18162192, 18165792, 18166017, 18219792, 18223392, 18223617, 18227217, 18284592, 18284817, 18288642, 18907392, 18964992, 18968592, 19022592, 19026192, 19030017, 19080192, 19083792, 19087392, 19087617, 19137792, 19141392, 19144992, 19145217, 19148817, 19202592, 19202817, 19206192, 19206417, 19210242, 19267617, 19267842, 19944192, 19947792, 19951617, 20001792, 20005392, 20008992, 20009217, 20059392, 20062992, 20066592, 20066817, 20070417, 20120592, 20124192, 20124417, 20127792, 20128017, 20131842]
def h7_3 : cnt 7 ((cK7_3).map (unpkr 8)) = 0 := by decide +kernel
def cK7_4 : List ℕ := [20185392, 20185617, 20189217, 20189442, 20250642, 20980992, 20984592, 20988192, 20988417, 20992017, 21038592, 21042192, 21045792, 21046017, 21049392, 21049617, 21053442, 21103392, 21103617, 21106992, 21107217, 21110817, 21111042, 21168192, 21168417, 21168642, 21172242, 21233667, 22021392, 22024992, 22025217, 22028592, 22028817, 22032417, 22032642, 22086192]
def h7_4 : cnt 7 ((cK7_4).map (unpkr 8)) = 0 := by decide +kernel
def cK7_5 : List ℕ := [22086417, 22089792, 22090017, 22090242, 22093842, 22151217, 22151442, 22155267, 23068992, 23069217, 23069442, 23072817, 23073042, 23076867, 23134242, 23134467, 24117267, 33595392, 33652992, 33710592, 33714192, 33768192, 33771792, 33775617, 33825792, 33829392, 33832992, 33833217, 33883392, 33886992]
def h7_5 : cnt 7 ((cK7_5).map (unpkr 8)) = 0 := by decide +kernel
def cK7_6 : List ℕ := [33890592, 33890817, 33894417, 33948192, 33948417, 33951792, 33952017, 33955842, 34013217, 34013442, 34632192, 34635792, 34689792, 34693392, 34697217, 34747392, 34750992, 34754592, 34754817, 34804992, 34808592, 34812192, 34812417, 34816017, 34866192, 34869792, 34870017, 34873392, 34873617, 34877442, 34930992, 34931217, 34934817, 34935042, 34996242, 35668992, 35672592, 35676192, 35676417, 35726592, 35730192, 35733792, 35734017, 35737617, 35784192, 35787792, 35791392, 35791617, 35794992]
def h7_6 : cnt 7 ((cK7_6).map (unpkr 8)) = 3 := by decide +kernel
def cK7_7 : List ℕ := [35795217, 35799042, 35848992, 35849217, 35852592, 35852817, 35856417, 35856642, 35913792, 35914017, 35914242, 35917842, 35979267, 36705792, 36709392, 36712992, 36713217, 36716592, 36716817, 36720642, 36766992, 36770592, 36770817, 36774192, 36774417, 36778017]
def h7_7 : cnt 7 ((cK7_7).map (unpkr 8)) = 23 := by decide +kernel
def cK7_8 : List ℕ := [36778242, 36831792, 36832017, 36835392, 36835617, 36835842, 36839442, 36896817, 36897042, 36900867, 37749792, 37750017, 37753392, 37753617, 37756992, 37757217, 37757442]
def h7_8 : cnt 7 ((cK7_8).map (unpkr 8)) = 17 := by decide +kernel
def cK7_9 : List ℕ := [37761042, 37814592, 37814817, 37815042, 37818417, 37818642, 37822467, 37879842, 37880067, 38797392, 38797617, 38797842, 38801442]
def h7_9 : cnt 7 ((cK7_9).map (unpkr 8)) = 13 := by decide +kernel
def cK7_10 : List ℕ := [38801667, 38862867, 39845892, 50356992, 50360592, 50364417, 50414592, 50418192, 50421792, 50422017, 50472192, 50475792, 50479392, 50479617, 50483217, 50529792, 50533392, 50536992, 50537217, 50540592, 50540817, 50544642, 50594592, 50594817, 50598192, 50598417, 50602017, 50602242, 50659392, 50659617, 50659842, 50663442, 50724867]
def h7_10 : cnt 7 ((cK7_10).map (unpkr 8)) = 19 := by decide +kernel
def cK7_11 : List ℕ := [51393792, 51397392, 51400992, 51401217, 51404817, 51451392, 51454992, 51458592, 51458817, 51462192, 51462417, 51466242, 51512592, 51516192, 51516417, 51519792, 51520017, 51523617, 51523842, 51577392, 51577617, 51580992]
def h7_11 : cnt 7 ((cK7_11).map (unpkr 8)) = 14 := by decide +kernel
def cK7_12 : List ℕ := [51581217, 51581442, 51585042, 51642417, 51642642, 51646467, 52430592, 52434192, 52437792, 52438017, 52441392, 52441617, 52445217, 52445442, 52495392, 52495617]
def h7_12 : cnt 7 ((cK7_12).map (unpkr 8)) = 13 := by decide +kernel
def cK7_13 : List ℕ := [52498992, 52499217, 52502592, 52502817, 52503042, 52506642, 52560192, 52560417, 52560642]
def h7_13 : cnt 7 ((cK7_13).map (unpkr 8)) = 9 := by decide +kernel
def cK7_14 : List ℕ := [52564017, 52564242, 52568067, 52625442, 52625667, 53478192, 53478417, 53481792, 53482017]
def h7_14 : cnt 7 ((cK7_14).map (unpkr 8)) = 9 := by decide +kernel
def cK7_15 : List ℕ := [53482242, 53485617, 53485842, 53489667, 53542992, 53543217, 53543442, 53547042]
def h7_15 : cnt 7 ((cK7_15).map (unpkr 8)) = 8 := by decide +kernel
def cK7_16 : List ℕ := [53547267, 53608467, 54526017, 54526242, 54526467, 54530067, 54591492, 67118592, 67122192, 67125792, 67126017, 67129392, 67129617, 67133442, 67176192, 67179792, 67183392, 67183617]
def h7_16 : cnt 7 ((cK7_16).map (unpkr 8)) = 14 := by decide +kernel
def cK7_17 : List ℕ := [67186992, 67187217, 67190817, 67191042, 67240992, 67241217, 67244592, 67244817, 67248192, 67248417, 67248642]
def h7_17 : cnt 7 ((cK7_17).map (unpkr 8)) = 11 := by decide +kernel
def cK7_18 : List ℕ := [67252242, 67305792, 67306017, 67306242, 67309617, 67309842, 67313667, 67371042, 67371267, 68158992, 68162592, 68162817]
def h7_18 : cnt 7 ((cK7_18).map (unpkr 8)) = 11 := by decide +kernel
def cK7_19 : List ℕ := [68166192, 68166417, 68169792, 68170017, 68170242, 68173842, 68223792, 68224017]
def h7_19 : cnt 7 ((cK7_19).map (unpkr 8)) = 8 := by decide +kernel
def cK7_20 : List ℕ := [68227392, 68227617, 68227842, 68231217]
def h7_20 : cnt 7 ((cK7_20).map (unpkr 8)) = 4 := by decide +kernel
def cK7_21 : List ℕ := [68231442, 68235267, 68288592, 68288817, 68289042]
def h7_21 : cnt 7 ((cK7_21).map (unpkr 8)) = 5 := by decide +kernel
def cK7_22 : List ℕ := [68292642, 68292867, 68354067, 69206592, 69206817, 69207042, 69210192]
def h7_22 : cnt 7 ((cK7_22).map (unpkr 8)) = 7 := by decide +kernel
def cK7_23 : List ℕ := [69210417, 69210642, 69214242, 69214467, 69271617]
def h7_23 : cnt 7 ((cK7_23).map (unpkr 8)) = 5 := by decide +kernel
def cK7_24 : List ℕ := [69271842, 69272067, 69275667, 69337092, 70254642, 70254867, 70258692, 83887392]
def h7_24 : cnt 7 ((cK7_24).map (unpkr 8)) = 8 := by decide +kernel
def cK7_25 : List ℕ := [83887617, 83890992, 83891217, 83894592, 83894817, 83895042, 83898417]
def h7_25 : cnt 7 ((cK7_25).map (unpkr 8)) = 7 := by decide +kernel
def cK7_26 : List ℕ := [83898642, 83902467, 83952192, 83952417, 83952642, 83955792]
def h7_26 : cnt 7 ((cK7_26).map (unpkr 8)) = 6 := by decide +kernel
def cK7_27 : List ℕ := [83956017, 83956242, 83959842, 83960067]
def h7_27 : cnt 7 ((cK7_27).map (unpkr 8)) = 4 := by decide +kernel
def cK7_28 : List ℕ := [84017217, 84017442, 84017667, 84021267, 84082692, 84934992]
def h7_28 : cnt 7 ((cK7_28).map (unpkr 8)) = 6 := by decide +kernel
def cK7_29 : List ℕ := [84935217, 84935442, 84938817]
def h7_29 : cnt 7 ((cK7_29).map (unpkr 8)) = 3 := by decide +kernel
def cK7_30 : List ℕ := [84939042, 84939267, 84942867, 85000242]
def h7_30 : cnt 7 ((cK7_30).map (unpkr 8)) = 4 := by decide +kernel
def cK7_31 : List ℕ := [85000467, 85004292, 85983267, 85983492, 100663392, 100663617, 100663842]
def h7_31 : cnt 7 ((cK7_31).map (unpkr 8)) = 7 := by decide +kernel
def cK7_32 : List ℕ := [100664067, 100667442, 100667667, 100671492, 100728867, 100729092, 101711892, 117440517]
def h7_32 : cnt 7 ((cK7_32).map (unpkr 8)) = 8 := by decide +kernel
def Kseg7_0 : List (List ℕ) := [cK7_0, cK7_1, cK7_2, cK7_3, cK7_4, cK7_5, cK7_6, cK7_7, cK7_8, cK7_9, cK7_10, cK7_11, cK7_12, cK7_13, cK7_14, cK7_15, cK7_16, cK7_17, cK7_18, cK7_19, cK7_20, cK7_21, cK7_22, cK7_23, cK7_24, cK7_25, cK7_26, cK7_27, cK7_28, cK7_29, cK7_30, cK7_31, cK7_32]
def cK7_33 : List ℕ := [268603392, 268660992, 268718592, 268722192, 268776192, 268779792, 268783617, 268833792, 268837392, 268840992, 268841217, 268894992, 268898592, 268898817, 268902417, 268959792, 268960017, 268963842, 269524992, 269582592, 269640192, 269643792, 269697792, 269701392, 269705217, 269755392, 269758992, 269762592, 269762817, 269812992, 269816592, 269820192, 269820417, 269824017, 269877792, 269878017, 269881392, 269881617, 269885442, 269942817, 269943042, 270561792, 270565392, 270619392, 270622992, 270626817, 270676992, 270680592, 270684192, 270684417, 270734592, 270738192, 270741792, 270742017, 270745617]
def h7_33 : cnt 7 ((cK7_33).map (unpkr 8)) = 0 := by decide +kernel
def cK7_34 : List ℕ := [270795792, 270799392, 270799617, 270802992, 270803217, 270807042, 270860592, 270860817, 270864417, 270864642, 270925842, 271598592, 271602192, 271605792, 271606017, 271656192, 271659792, 271663392, 271663617, 271667217, 271713792, 271717392, 271720992, 271721217, 271724592, 271724817, 271728642, 271778592, 271778817, 271782192, 271782417, 271786017, 271786242, 271843392, 271843617, 271843842]
def h7_34 : cnt 7 ((cK7_34).map (unpkr 8)) = 14 := by decide +kernel
def cK7_35 : List ℕ := [271847442, 271908867, 272635392, 272638992, 272642592, 272642817, 272646192, 272646417, 272650242, 272696592, 272700192, 272700417, 272703792, 272704017, 272707617, 272707842, 272761392, 272761617, 272764992, 272765217, 272765442, 272769042]
def h7_35 : cnt 7 ((cK7_35).map (unpkr 8)) = 19 := by decide +kernel
def cK7_36 : List ℕ := [272826417, 272826642, 272830467, 273679392, 273679617, 273682992, 273683217, 273686592, 273686817, 273687042, 273690642, 273744192, 273744417, 273744642, 273748017]
def h7_36 : cnt 7 ((cK7_36).map (unpkr 8)) = 15 := by decide +kernel
def cK7_37 : List ℕ := [273748242, 273752067, 273809442, 273809667, 274726992, 274727217, 274727442, 274731042, 274731267, 274792467, 275775492, 285249792, 285307392, 285310992, 285364992, 285368592, 285372417, 285422592, 285426192, 285429792, 285430017, 285480192, 285483792, 285487392, 285487617, 285491217, 285541392]
def h7_37 : cnt 7 ((cK7_37).map (unpkr 8)) = 11 := by decide +kernel
def cK7_38 : List ℕ := [285544992, 285545217, 285548592, 285548817, 285552642, 285606192, 285606417, 285610017, 285610242, 285671442, 286286592, 286290192, 286294017, 286344192, 286347792, 286351392, 286351617, 286401792, 286405392, 286408992, 286409217, 286412817, 286459392, 286462992, 286466592, 286466817, 286470192, 286470417, 286474242, 286524192, 286524417, 286527792, 286528017, 286531617]
def h7_38 : cnt 7 ((cK7_38).map (unpkr 8)) = 10 := by decide +kernel
def cK7_39 : List ℕ := [286531842, 286588992, 286589217, 286589442, 286593042, 286654467, 287323392, 287326992, 287330592, 287330817, 287334417, 287380992, 287384592, 287388192, 287388417, 287391792, 287392017, 287395842, 287442192, 287445792, 287446017, 287449392]
def h7_39 : cnt 7 ((cK7_39).map (unpkr 8)) = 14 := by decide +kernel
def cK7_40 : List ℕ := [287449617, 287453217, 287453442, 287506992, 287507217, 287510592, 287510817, 287511042, 287514642, 287572017, 287572242, 287576067, 288360192, 288363792]
def h7_40 : cnt 7 ((cK7_40).map (unpkr 8)) = 12 := by decide +kernel
def cK7_41 : List ℕ := [288367392, 288367617, 288370992, 288371217, 288374817, 288375042, 288424992, 288425217, 288428592, 288428817, 288432192, 288432417]
def h7_41 : cnt 7 ((cK7_41).map (unpkr 8)) = 11 := by decide +kernel
def cK7_42 : List ℕ := [288432642, 288436242, 288489792, 288490017, 288490242, 288493617, 288493842, 288497667]
def h7_42 : cnt 7 ((cK7_42).map (unpkr 8)) = 8 := by decide +kernel
def cK7_43 : List ℕ := [288555042, 288555267, 289407792, 289408017, 289411392, 289411617, 289411842, 289415217, 289415442]
def h7_43 : cnt 7 ((cK7_43).map (unpkr 8)) = 9 := by decide +kernel
def cK7_44 : List ℕ := [289419267, 289472592, 289472817, 289473042, 289476642, 289476867, 289538067]
def h7_44 : cnt 7 ((cK7_44).map (unpkr 8)) = 7 := by decide +kernel
def cK7_45 : List ℕ := [290455617, 290455842, 290456067, 290459667, 290521092, 302011392, 302014992, 302018592, 302018817, 302068992, 302072592, 302076192, 302076417, 302080017, 302126592, 302130192, 302133792, 302134017, 302137392, 302137617, 302141442, 302187792, 302191392]
def h7_45 : cnt 7 ((cK7_45).map (unpkr 8)) = 11 := by decide +kernel
def cK7_46 : List ℕ := [302191617, 302194992, 302195217, 302198817, 302199042, 302252592, 302252817, 302256192, 302256417, 302256642, 302260242, 302317617, 302317842, 302321667, 303048192, 303051792, 303055392]
def h7_46 : cnt 7 ((cK7_46).map (unpkr 8)) = 11 := by decide +kernel
def cK7_47 : List ℕ := [303055617, 303058992, 303059217, 303063042, 303105792, 303109392, 303112992, 303113217, 303116592, 303116817, 303120417, 303120642]
def h7_47 : cnt 7 ((cK7_47).map (unpkr 8)) = 10 := by decide +kernel
def cK7_48 : List ℕ := [303170592, 303170817, 303174192, 303174417, 303177792, 303178017]
def h7_48 : cnt 7 ((cK7_48).map (unpkr 8)) = 6 := by decide +kernel
def cK7_49 : List ℕ := [303178242, 303181842, 303235392, 303235617, 303235842, 303239217]
def h7_49 : cnt 7 ((cK7_49).map (unpkr 8)) = 6 := by decide +kernel
def cK7_50 : List ℕ := [303239442, 303243267, 303300642, 303300867, 304088592, 304092192, 304092417, 304095792]
def h7_50 : cnt 7 ((cK7_50).map (unpkr 8)) = 7 := by decide +kernel
def cK7_51 : List ℕ := [304096017, 304099392, 304099617, 304099842, 304103442, 304153392]
def h7_51 : cnt 7 ((cK7_51).map (unpkr 8)) = 6 := by decide +kernel
def cK7_52 : List ℕ := [304153617, 304156992, 304157217, 304157442]
def h7_52 : cnt 7 ((cK7_52).map (unpkr 8)) = 4 := by decide +kernel
def cK7_53 : List ℕ := [304160817, 304161042, 304164867, 304218192]
def h7_53 : cnt 7 ((cK7_53).map (unpkr 8)) = 4 := by decide +kernel
def cK7_54 : List ℕ := [304218417, 304218642, 304222242, 304222467]
def h7_54 : cnt 7 ((cK7_54).map (unpkr 8)) = 4 := by decide +kernel
def cK7_55 : List ℕ := [304283667, 305136192, 305136417, 305136642, 305139792]
def h7_55 : cnt 7 ((cK7_55).map (unpkr 8)) = 5 := by decide +kernel
def cK7_56 : List ℕ := [305140017, 305140242, 305143842, 305144067]
def h7_56 : cnt 7 ((cK7_56).map (unpkr 8)) = 4 := by decide +kernel
def cK7_57 : List ℕ := [305201217, 305201442, 305201667, 305205267]
def h7_57 : cnt 7 ((cK7_57).map (unpkr 8)) = 4 := by decide +kernel
def cK7_58 : List ℕ := [305266692, 306184242, 306184467, 306188292, 318772992, 318776592, 318780192, 318780417, 318783792, 318784017, 318787617, 318787842, 318834192]
def h7_58 : cnt 7 ((cK7_58).map (unpkr 8)) = 9 := by decide +kernel
def cK7_59 : List ℕ := [318837792, 318838017, 318841392, 318841617, 318844992, 318845217]
def h7_59 : cnt 7 ((cK7_59).map (unpkr 8)) = 6 := by decide +kernel
def cK7_60 : List ℕ := [318845442, 318849042, 318898992, 318899217, 318902592]
def h7_60 : cnt 7 ((cK7_60).map (unpkr 8)) = 5 := by decide +kernel
def cK7_61 : List ℕ := [318902817, 318903042, 318906417, 318906642, 318910467]
def h7_61 : cnt 7 ((cK7_61).map (unpkr 8)) = 5 := by decide +kernel
def cK7_62 : List ℕ := [318963792, 318964017, 318964242, 318967842, 318968067, 319029267]
def h7_62 : cnt 7 ((cK7_62).map (unpkr 8)) = 6 := by decide +kernel
def cK7_63 : List ℕ := [319816992, 319817217, 319820592, 319820817, 319824192]
def h7_63 : cnt 7 ((cK7_63).map (unpkr 8)) = 5 := by decide +kernel
def cK7_64 : List ℕ := [319824417, 319824642, 319828017, 319828242]
def h7_64 : cnt 7 ((cK7_64).map (unpkr 8)) = 4 := by decide +kernel
def cK7_65 : List ℕ := [319832067, 319881792, 319882017, 319882242]
def h7_65 : cnt 7 ((cK7_65).map (unpkr 8)) = 4 := by decide +kernel
def cK7_66 : List ℕ := [319885392, 319885617]
def h7_66 : cnt 7 ((cK7_66).map (unpkr 8)) = 2 := by decide +kernel
def cK7_67 : List ℕ := [319885842, 319889442]
def h7_67 : cnt 7 ((cK7_67).map (unpkr 8)) = 2 := by decide +kernel
def cK7_68 : List ℕ := [319889667, 319946817, 319947042]
def h7_68 : cnt 7 ((cK7_68).map (unpkr 8)) = 3 := by decide +kernel
def cK7_69 : List ℕ := [319947267, 319950867, 320012292, 320864592]
def h7_69 : cnt 7 ((cK7_69).map (unpkr 8)) = 4 := by decide +kernel
def cK7_70 : List ℕ := [320864817, 320865042, 320868417]
def h7_70 : cnt 7 ((cK7_70).map (unpkr 8)) = 3 := by decide +kernel
def cK7_71 : List ℕ := [320868642, 320868867, 320872467]
def h7_71 : cnt 7 ((cK7_71).map (unpkr 8)) = 3 := by decide +kernel
def cK7_72 : List ℕ := [320929842, 320930067, 320933892, 321912867]
def h7_72 : cnt 7 ((cK7_72).map (unpkr 8)) = 4 := by decide +kernel
def cK7_73 : List ℕ := [321913092, 335545392, 335545617, 335548992, 335549217]
def h7_73 : cnt 7 ((cK7_73).map (unpkr 8)) = 5 := by decide +kernel
def cK7_74 : List ℕ := [335549442, 335552592, 335552817, 335553042]
def h7_74 : cnt 7 ((cK7_74).map (unpkr 8)) = 4 := by decide +kernel
def cK7_75 : List ℕ := [335556642, 335556867, 335610192, 335610417]
def h7_75 : cnt 7 ((cK7_75).map (unpkr 8)) = 4 := by decide +kernel
def cK7_76 : List ℕ := [335610642, 335614017]
def h7_76 : cnt 7 ((cK7_76).map (unpkr 8)) = 2 := by decide +kernel
def cK7_77 : List ℕ := [335614242, 335614467, 335618067]
def h7_77 : cnt 7 ((cK7_77).map (unpkr 8)) = 3 := by decide +kernel
def cK7_78 : List ℕ := [335675442, 335675667, 335679492, 336592992]
def h7_78 : cnt 7 ((cK7_78).map (unpkr 8)) = 4 := by decide +kernel
def cK7_79 : List ℕ := [336593217, 336593442]
def h7_79 : cnt 7 ((cK7_79).map (unpkr 8)) = 2 := by decide +kernel
def cK7_80 : List ℕ := [336593667, 336597042]
def h7_80 : cnt 7 ((cK7_80).map (unpkr 8)) = 2 := by decide +kernel
def cK7_81 : List ℕ := [336597267, 336601092, 336658467, 336658692]
def h7_81 : cnt 7 ((cK7_81).map (unpkr 8)) = 4 := by decide +kernel
def cK7_82 : List ℕ := [337641492, 352321617, 352321842, 352322067]
def h7_82 : cnt 7 ((cK7_82).map (unpkr 8)) = 4 := by decide +kernel
def cK7_83 : List ℕ := [352325667, 352325892, 352387092, 353370117]
def h7_83 : cnt 7 ((cK7_83).map (unpkr 8)) = 4 := by decide +kernel
def Kseg7_1 : List (List ℕ) := [cK7_33, cK7_34, cK7_35, cK7_36, cK7_37, cK7_38, cK7_39, cK7_40, cK7_41, cK7_42, cK7_43, cK7_44, cK7_45, cK7_46, cK7_47, cK7_48, cK7_49, cK7_50, cK7_51, cK7_52, cK7_53, cK7_54, cK7_55, cK7_56, cK7_57, cK7_58, cK7_59, cK7_60, cK7_61, cK7_62, cK7_63, cK7_64, cK7_65, cK7_66, cK7_67, cK7_68, cK7_69, cK7_70, cK7_71, cK7_72, cK7_73, cK7_74, cK7_75, cK7_76, cK7_77, cK7_78, cK7_79, cK7_80, cK7_81, cK7_82, cK7_83]
def cK7_84 : List ℕ := [536904192, 536907792, 536961792, 536965392, 536969217, 537019392, 537022992, 537026592, 537026817, 537076992, 537080592, 537084192, 537084417, 537088017, 537134592, 537138192, 537141792, 537142017, 537145392, 537145617, 537149442, 537199392, 537199617, 537202992, 537203217, 537206817, 537207042, 537264192, 537264417, 537264642, 537268242]
def h7_84 : cnt 7 ((cK7_84).map (unpkr 8)) = 15 := by decide +kernel
def cK7_85 : List ℕ := [537329667, 537940992, 537944592, 537948192, 537948417, 537998592, 538002192, 538005792, 538006017, 538009617, 538056192, 538059792, 538063392, 538063617, 538066992, 538067217, 538071042, 538117392, 538120992, 538121217, 538124592, 538124817]
def h7_85 : cnt 7 ((cK7_85).map (unpkr 8)) = 10 := by decide +kernel
def cK7_86 : List ℕ := [538128417, 538128642, 538182192, 538182417, 538185792, 538186017, 538186242, 538189842, 538247217, 538247442, 538251267, 538977792, 538981392]
def h7_86 : cnt 7 ((cK7_86).map (unpkr 8)) = 11 := by decide +kernel
def cK7_87 : List ℕ := [538984992, 538985217, 538988592, 538988817, 538992642, 539035392, 539038992, 539042592, 539042817, 539046192, 539046417, 539050017, 539050242]
def h7_87 : cnt 7 ((cK7_87).map (unpkr 8)) = 11 := by decide +kernel
def cK7_88 : List ℕ := [539100192, 539100417, 539103792, 539104017, 539107392, 539107617, 539107842]
def h7_88 : cnt 7 ((cK7_88).map (unpkr 8)) = 7 := by decide +kernel
def cK7_89 : List ℕ := [539111442, 539164992, 539165217, 539165442, 539168817, 539169042]
def h7_89 : cnt 7 ((cK7_89).map (unpkr 8)) = 6 := by decide +kernel
def cK7_90 : List ℕ := [539172867, 539230242, 539230467, 540018192, 540021792, 540022017, 540025392, 540025617, 540028992]
def h7_90 : cnt 7 ((cK7_90).map (unpkr 8)) = 8 := by decide +kernel
def cK7_91 : List ℕ := [540029217, 540029442, 540033042, 540082992, 540083217, 540086592]
def h7_91 : cnt 7 ((cK7_91).map (unpkr 8)) = 6 := by decide +kernel
def cK7_92 : List ℕ := [540086817, 540087042, 540090417, 540090642]
def h7_92 : cnt 7 ((cK7_92).map (unpkr 8)) = 4 := by decide +kernel
def cK7_93 : List ℕ := [540094467, 540147792, 540148017, 540148242, 540151842]
def h7_93 : cnt 7 ((cK7_93).map (unpkr 8)) = 5 := by decide +kernel
def cK7_94 : List ℕ := [540152067, 540213267, 541065792, 541066017, 541066242, 541069392]
def h7_94 : cnt 7 ((cK7_94).map (unpkr 8)) = 6 := by decide +kernel
def cK7_95 : List ℕ := [541069617, 541069842, 541073442, 541073667, 541130817]
def h7_95 : cnt 7 ((cK7_95).map (unpkr 8)) = 5 := by decide +kernel
def cK7_96 : List ℕ := [541131042, 541131267, 541134867, 541196292, 542113842, 542114067, 542117892, 553665792, 553669392, 553672992, 553673217]
def h7_96 : cnt 7 ((cK7_96).map (unpkr 8)) = 7 := by decide +kernel
def cK7_97 : List ℕ := [553676817, 553723392, 553726992, 553730592, 553730817, 553734192, 553734417, 553738242, 553780992, 553784592, 553788192, 553788417, 553791792, 553792017]
def h7_97 : cnt 7 ((cK7_97).map (unpkr 8)) = 9 := by decide +kernel
def cK7_98 : List ℕ := [553795617, 553795842, 553845792, 553846017, 553849392, 553849617, 553852992, 553853217]
def h7_98 : cnt 7 ((cK7_98).map (unpkr 8)) = 8 := by decide +kernel
def cK7_99 : List ℕ := [553853442, 553857042, 553910592, 553910817, 553911042, 553914417, 553914642]
def h7_99 : cnt 7 ((cK7_99).map (unpkr 8)) = 7 := by decide +kernel
def cK7_100 : List ℕ := [553918467, 553975842, 553976067, 554702592, 554706192, 554709792, 554710017, 554713392, 554713617, 554717217, 554717442]
def h7_100 : cnt 7 ((cK7_100).map (unpkr 8)) = 8 := by decide +kernel
def cK7_101 : List ℕ := [554763792, 554767392, 554767617, 554770992, 554771217]
def h7_101 : cnt 7 ((cK7_101).map (unpkr 8)) = 4 := by decide +kernel
def cK7_102 : List ℕ := [554774592, 554774817, 554775042, 554778642]
def h7_102 : cnt 7 ((cK7_102).map (unpkr 8)) = 4 := by decide +kernel
def cK7_103 : List ℕ := [554828592, 554828817, 554832192]
def h7_103 : cnt 7 ((cK7_103).map (unpkr 8)) = 3 := by decide +kernel
def cK7_104 : List ℕ := [554832417, 554832642]
def h7_104 : cnt 7 ((cK7_104).map (unpkr 8)) = 2 := by decide +kernel
def cK7_105 : List ℕ := [554836017, 554836242, 554840067]
def h7_105 : cnt 7 ((cK7_105).map (unpkr 8)) = 3 := by decide +kernel
def cK7_106 : List ℕ := [554893392, 554893617, 554893842]
def h7_106 : cnt 7 ((cK7_106).map (unpkr 8)) = 3 := by decide +kernel
def cK7_107 : List ℕ := [554897442, 554897667, 554958867, 555746592, 555746817]
def h7_107 : cnt 7 ((cK7_107).map (unpkr 8)) = 5 := by decide +kernel
def cK7_108 : List ℕ := [555750192, 555750417, 555753792]
def h7_108 : cnt 7 ((cK7_108).map (unpkr 8)) = 3 := by decide +kernel
def cK7_109 : List ℕ := [555754017, 555754242, 555757617]
def h7_109 : cnt 7 ((cK7_109).map (unpkr 8)) = 3 := by decide +kernel
def cK7_110 : List ℕ := [555757842, 555761667, 555811392]
def h7_110 : cnt 7 ((cK7_110).map (unpkr 8)) = 3 := by decide +kernel
def cK7_111 : List ℕ := [555811617, 555811842]
def h7_111 : cnt 7 ((cK7_111).map (unpkr 8)) = 2 := by decide +kernel
def cK7_112 : List ℕ := [555814992, 555815217]
def h7_112 : cnt 7 ((cK7_112).map (unpkr 8)) = 2 := by decide +kernel
def cK7_113 : List ℕ := [555815442, 555819042]
def h7_113 : cnt 7 ((cK7_113).map (unpkr 8)) = 2 := by decide +kernel
def cK7_114 : List ℕ := [555819267, 555876417]
def h7_114 : cnt 7 ((cK7_114).map (unpkr 8)) = 2 := by decide +kernel
def cK7_115 : List ℕ := [555876642, 555876867]
def h7_115 : cnt 7 ((cK7_115).map (unpkr 8)) = 2 := by decide +kernel
def cK7_116 : List ℕ := [555880467, 555941892, 556794192]
def h7_116 : cnt 7 ((cK7_116).map (unpkr 8)) = 3 := by decide +kernel
def cK7_117 : List ℕ := [556794417, 556794642]
def h7_117 : cnt 7 ((cK7_117).map (unpkr 8)) = 2 := by decide +kernel
def cK7_118 : List ℕ := [556798017, 556798242]
def h7_118 : cnt 7 ((cK7_118).map (unpkr 8)) = 2 := by decide +kernel
def cK7_119 : List ℕ := [556798467, 556802067, 556859442]
def h7_119 : cnt 7 ((cK7_119).map (unpkr 8)) = 3 := by decide +kernel
def cK7_120 : List ℕ := [556859667, 556863492, 557842467, 557842692, 570427392, 570430992, 570434592]
def h7_120 : cnt 7 ((cK7_120).map (unpkr 8)) = 5 := by decide +kernel
def cK7_121 : List ℕ := [570434817, 570438192, 570438417, 570441792, 570442017, 570442242]
def h7_121 : cnt 7 ((cK7_121).map (unpkr 8)) = 6 := by decide +kernel
def cK7_122 : List ℕ := [570445842, 570492192, 570492417, 570495792]
def h7_122 : cnt 7 ((cK7_122).map (unpkr 8)) = 4 := by decide +kernel
def cK7_123 : List ℕ := [570496017, 570499392]
def h7_123 : cnt 7 ((cK7_123).map (unpkr 8)) = 2 := by decide +kernel
def cK7_124 : List ℕ := [570499617, 570499842, 570503217]
def h7_124 : cnt 7 ((cK7_124).map (unpkr 8)) = 3 := by decide +kernel
def cK7_125 : List ℕ := [570503442, 570507267, 570556992]
def h7_125 : cnt 7 ((cK7_125).map (unpkr 8)) = 3 := by decide +kernel
def cK7_126 : List ℕ := [570557217, 570557442, 570560592]
def h7_126 : cnt 7 ((cK7_126).map (unpkr 8)) = 3 := by decide +kernel
def cK7_127 : List ℕ := [570560817, 570561042]
def h7_127 : cnt 7 ((cK7_127).map (unpkr 8)) = 2 := by decide +kernel
def cK7_128 : List ℕ := [570564642, 570564867, 570622017]
def h7_128 : cnt 7 ((cK7_128).map (unpkr 8)) = 3 := by decide +kernel
def cK7_129 : List ℕ := [570622242, 570622467, 570626067, 570687492]
def h7_129 : cnt 7 ((cK7_129).map (unpkr 8)) = 4 := by decide +kernel
def cK7_130 : List ℕ := [571474992, 571475217, 571478592]
def h7_130 : cnt 7 ((cK7_130).map (unpkr 8)) = 3 := by decide +kernel
def cK7_131 : List ℕ := [571478817, 571479042]
def h7_131 : cnt 7 ((cK7_131).map (unpkr 8)) = 2 := by decide +kernel
def cK7_132 : List ℕ := [571482192, 571482417]
def h7_132 : cnt 7 ((cK7_132).map (unpkr 8)) = 2 := by decide +kernel
def cK7_133 : List ℕ := [571482642, 571486242]
def h7_133 : cnt 7 ((cK7_133).map (unpkr 8)) = 2 := by decide +kernel
def cK7_134 : List ℕ := [571486467, 571539792]
def h7_134 : cnt 7 ((cK7_134).map (unpkr 8)) = 2 := by decide +kernel
def cK7_135 : List ℕ := [571540017]
def h7_135 : cnt 7 ((cK7_135).map (unpkr 8)) = 1 := by decide +kernel
def cK7_136 : List ℕ := [571540242]
def h7_136 : cnt 7 ((cK7_136).map (unpkr 8)) = 1 := by decide +kernel
def cK7_137 : List ℕ := [571543617]
def h7_137 : cnt 7 ((cK7_137).map (unpkr 8)) = 1 := by decide +kernel
def cK7_138 : List ℕ := [571543842]
def h7_138 : cnt 7 ((cK7_138).map (unpkr 8)) = 1 := by decide +kernel
def cK7_139 : List ℕ := [571544067, 571547667]
def h7_139 : cnt 7 ((cK7_139).map (unpkr 8)) = 2 := by decide +kernel
def cK7_140 : List ℕ := [571605042]
def h7_140 : cnt 7 ((cK7_140).map (unpkr 8)) = 1 := by decide +kernel
def cK7_141 : List ℕ := [571605267, 571609092, 572522592]
def h7_141 : cnt 7 ((cK7_141).map (unpkr 8)) = 3 := by decide +kernel
def cK7_142 : List ℕ := [572522817]
def h7_142 : cnt 7 ((cK7_142).map (unpkr 8)) = 1 := by decide +kernel
def cK7_143 : List ℕ := [572523042, 572523267]
def h7_143 : cnt 7 ((cK7_143).map (unpkr 8)) = 2 := by decide +kernel
def cK7_144 : List ℕ := [572526642]
def h7_144 : cnt 7 ((cK7_144).map (unpkr 8)) = 1 := by decide +kernel
def cK7_145 : List ℕ := [572526867, 572530692]
def h7_145 : cnt 7 ((cK7_145).map (unpkr 8)) = 2 := by decide +kernel
def cK7_146 : List ℕ := [572588067, 572588292, 573571092]
def h7_146 : cnt 7 ((cK7_146).map (unpkr 8)) = 3 := by decide +kernel
def cK7_147 : List ℕ := [587203392, 587203617, 587203842]
def h7_147 : cnt 7 ((cK7_147).map (unpkr 8)) = 3 := by decide +kernel
def cK7_148 : List ℕ := [587206992, 587207217]
def h7_148 : cnt 7 ((cK7_148).map (unpkr 8)) = 2 := by decide +kernel
def cK7_149 : List ℕ := [587207442, 587210817]
def h7_149 : cnt 7 ((cK7_149).map (unpkr 8)) = 2 := by decide +kernel
def cK7_150 : List ℕ := [587211042, 587211267, 587214867]
def h7_150 : cnt 7 ((cK7_150).map (unpkr 8)) = 3 := by decide +kernel
def cK7_151 : List ℕ := [587268192, 587268417]
def h7_151 : cnt 7 ((cK7_151).map (unpkr 8)) = 2 := by decide +kernel
def cK7_152 : List ℕ := [587268642, 587268867]
def h7_152 : cnt 7 ((cK7_152).map (unpkr 8)) = 2 := by decide +kernel
def cK7_153 : List ℕ := [587272242]
def h7_153 : cnt 7 ((cK7_153).map (unpkr 8)) = 1 := by decide +kernel
def cK7_154 : List ℕ := [587272467, 587276292, 587333667]
def h7_154 : cnt 7 ((cK7_154).map (unpkr 8)) = 3 := by decide +kernel
def cK7_155 : List ℕ := [587333892, 588251217]
def h7_155 : cnt 7 ((cK7_155).map (unpkr 8)) = 2 := by decide +kernel
def cK7_156 : List ℕ := [588251442]
def h7_156 : cnt 7 ((cK7_156).map (unpkr 8)) = 1 := by decide +kernel
def cK7_157 : List ℕ := [588251667, 588255267]
def h7_157 : cnt 7 ((cK7_157).map (unpkr 8)) = 2 := by decide +kernel
def cK7_158 : List ℕ := [588255492, 588316692, 589299717, 603979842]
def h7_158 : cnt 7 ((cK7_158).map (unpkr 8)) = 4 := by decide +kernel
def cK7_159 : List ℕ := [603980067, 603980292, 603983892, 604045317]
def h7_159 : cnt 7 ((cK7_159).map (unpkr 8)) = 4 := by decide +kernel
def Kseg7_2 : List (List ℕ) := [cK7_84, cK7_85, cK7_86, cK7_87, cK7_88, cK7_89, cK7_90, cK7_91, cK7_92, cK7_93, cK7_94, cK7_95, cK7_96, cK7_97, cK7_98, cK7_99, cK7_100, cK7_101, cK7_102, cK7_103, cK7_104, cK7_105, cK7_106, cK7_107, cK7_108, cK7_109, cK7_110, cK7_111, cK7_112, cK7_113, cK7_114, cK7_115, cK7_116, cK7_117, cK7_118, cK7_119, cK7_120, cK7_121, cK7_122, cK7_123, cK7_124, cK7_125, cK7_126, cK7_127, cK7_128, cK7_129, cK7_130, cK7_131, cK7_132, cK7_133, cK7_134, cK7_135, cK7_136, cK7_137, cK7_138, cK7_139, cK7_140, cK7_141, cK7_142, cK7_143, cK7_144, cK7_145, cK7_146, cK7_147, cK7_148, cK7_149, cK7_150, cK7_151, cK7_152, cK7_153, cK7_154, cK7_155, cK7_156, cK7_157, cK7_158, cK7_159]
def cK7_160 : List ℕ := [805320192, 805323792, 805327392, 805327617, 805330992, 805331217, 805335042, 805377792, 805381392, 805384992, 805385217, 805388592, 805388817, 805392417]
def h7_160 : cnt 7 ((cK7_160).map (unpkr 8)) = 10 := by decide +kernel
def cK7_161 : List ℕ := [805392642, 805438992, 805442592, 805442817, 805446192, 805446417]
def h7_161 : cnt 7 ((cK7_161).map (unpkr 8)) = 5 := by decide +kernel
def cK7_162 : List ℕ := [805449792, 805450017, 805450242, 805453842, 805503792, 805504017]
def h7_162 : cnt 7 ((cK7_162).map (unpkr 8)) = 6 := by decide +kernel
def cK7_163 : List ℕ := [805507392, 805507617, 805507842, 805511217]
def h7_163 : cnt 7 ((cK7_163).map (unpkr 8)) = 4 := by decide +kernel
def cK7_164 : List ℕ := [805511442, 805515267, 805568592, 805568817, 805569042]
def h7_164 : cnt 7 ((cK7_164).map (unpkr 8)) = 5 := by decide +kernel
def cK7_165 : List ℕ := [805572642, 805572867, 805634067, 806356992, 806360592, 806364192, 806364417]
def h7_165 : cnt 7 ((cK7_165).map (unpkr 8)) = 5 := by decide +kernel
def cK7_166 : List ℕ := [806367792, 806368017, 806371392, 806371617, 806371842]
def h7_166 : cnt 7 ((cK7_166).map (unpkr 8)) = 5 := by decide +kernel
def cK7_167 : List ℕ := [806375442, 806421792, 806422017, 806425392]
def h7_167 : cnt 7 ((cK7_167).map (unpkr 8)) = 4 := by decide +kernel
def cK7_168 : List ℕ := [806425617, 806428992]
def h7_168 : cnt 7 ((cK7_168).map (unpkr 8)) = 2 := by decide +kernel
def cK7_169 : List ℕ := [806429217, 806429442]
def h7_169 : cnt 7 ((cK7_169).map (unpkr 8)) = 2 := by decide +kernel
def cK7_170 : List ℕ := [806432817, 806433042, 806436867]
def h7_170 : cnt 7 ((cK7_170).map (unpkr 8)) = 3 := by decide +kernel
def cK7_171 : List ℕ := [806486592, 806486817, 806487042]
def h7_171 : cnt 7 ((cK7_171).map (unpkr 8)) = 3 := by decide +kernel
def cK7_172 : List ℕ := [806490192]
def h7_172 : cnt 7 ((cK7_172).map (unpkr 8)) = 1 := by decide +kernel
def cK7_173 : List ℕ := [806490417]
def h7_173 : cnt 7 ((cK7_173).map (unpkr 8)) = 1 := by decide +kernel
def cK7_174 : List ℕ := [806490642]
def h7_174 : cnt 7 ((cK7_174).map (unpkr 8)) = 1 := by decide +kernel
def cK7_175 : List ℕ := [806494242, 806494467]
def h7_175 : cnt 7 ((cK7_175).map (unpkr 8)) = 2 := by decide +kernel
def cK7_176 : List ℕ := [806551617, 806551842, 806552067]
def h7_176 : cnt 7 ((cK7_176).map (unpkr 8)) = 3 := by decide +kernel
def cK7_177 : List ℕ := [806555667, 806617092, 807404592, 807404817]
def h7_177 : cnt 7 ((cK7_177).map (unpkr 8)) = 4 := by decide +kernel
def cK7_178 : List ℕ := [807408192, 807408417]
def h7_178 : cnt 7 ((cK7_178).map (unpkr 8)) = 2 := by decide +kernel
def cK7_179 : List ℕ := [807408642, 807411792]
def h7_179 : cnt 7 ((cK7_179).map (unpkr 8)) = 2 := by decide +kernel
def cK7_180 : List ℕ := [807412017, 807412242]
def h7_180 : cnt 7 ((cK7_180).map (unpkr 8)) = 2 := by decide +kernel
def cK7_181 : List ℕ := [807415842, 807416067, 807469392]
def h7_181 : cnt 7 ((cK7_181).map (unpkr 8)) = 3 := by decide +kernel
def cK7_182 : List ℕ := [807469617]
def h7_182 : cnt 7 ((cK7_182).map (unpkr 8)) = 1 := by decide +kernel
def cK7_183 : List ℕ := [807469842]
def h7_183 : cnt 7 ((cK7_183).map (unpkr 8)) = 1 := by decide +kernel
def cK7_184 : List ℕ := [807473217]
def h7_184 : cnt 7 ((cK7_184).map (unpkr 8)) = 1 := by decide +kernel
def cK7_185 : List ℕ := [807473442]
def h7_185 : cnt 7 ((cK7_185).map (unpkr 8)) = 1 := by decide +kernel
def cK7_186 : List ℕ := [807473667, 807477267]
def h7_186 : cnt 7 ((cK7_186).map (unpkr 8)) = 2 := by decide +kernel
def cK7_187 : List ℕ := [807534642, 807534867, 807538692]
def h7_187 : cnt 7 ((cK7_187).map (unpkr 8)) = 3 := by decide +kernel
def cK7_188 : List ℕ := [808452192, 808452417, 808452642]
def h7_188 : cnt 7 ((cK7_188).map (unpkr 8)) = 3 := by decide +kernel
def cK7_189 : List ℕ := [808452867, 808456242, 808456467]
def h7_189 : cnt 7 ((cK7_189).map (unpkr 8)) = 3 := by decide +kernel
def cK7_190 : List ℕ := [808460292, 808517667, 808517892, 809500692, 822085392, 822088992, 822089217]
def h7_190 : cnt 7 ((cK7_190).map (unpkr 8)) = 6 := by decide +kernel
def cK7_191 : List ℕ := [822092592, 822092817, 822096192]
def h7_191 : cnt 7 ((cK7_191).map (unpkr 8)) = 3 := by decide +kernel
def cK7_192 : List ℕ := [822096417, 822096642, 822100017]
def h7_192 : cnt 7 ((cK7_192).map (unpkr 8)) = 3 := by decide +kernel
def cK7_193 : List ℕ := [822100242, 822104067, 822150192]
def h7_193 : cnt 7 ((cK7_193).map (unpkr 8)) = 3 := by decide +kernel
def cK7_194 : List ℕ := [822150417, 822153792]
def h7_194 : cnt 7 ((cK7_194).map (unpkr 8)) = 2 := by decide +kernel
def cK7_195 : List ℕ := [822154017]
def h7_195 : cnt 7 ((cK7_195).map (unpkr 8)) = 1 := by decide +kernel
def cK7_196 : List ℕ := [822154242, 822157392]
def h7_196 : cnt 7 ((cK7_196).map (unpkr 8)) = 2 := by decide +kernel
def cK7_197 : List ℕ := [822157617]
def h7_197 : cnt 7 ((cK7_197).map (unpkr 8)) = 1 := by decide +kernel
def cK7_198 : List ℕ := [822157842]
def h7_198 : cnt 7 ((cK7_198).map (unpkr 8)) = 1 := by decide +kernel
def cK7_199 : List ℕ := [822161442, 822161667]
def h7_199 : cnt 7 ((cK7_199).map (unpkr 8)) = 2 := by decide +kernel
def cK7_200 : List ℕ := [822214992, 822215217]
def h7_200 : cnt 7 ((cK7_200).map (unpkr 8)) = 2 := by decide +kernel
def cK7_201 : List ℕ := [822215442]
def h7_201 : cnt 7 ((cK7_201).map (unpkr 8)) = 1 := by decide +kernel
def cK7_202 : List ℕ := [822218817]
def h7_202 : cnt 7 ((cK7_202).map (unpkr 8)) = 1 := by decide +kernel
def cK7_203 : List ℕ := [822219042]
def h7_203 : cnt 7 ((cK7_203).map (unpkr 8)) = 1 := by decide +kernel
def cK7_204 : List ℕ := [822219267, 822222867]
def h7_204 : cnt 7 ((cK7_204).map (unpkr 8)) = 2 := by decide +kernel
def cK7_205 : List ℕ := [822280242, 822280467, 822284292]
def h7_205 : cnt 7 ((cK7_205).map (unpkr 8)) = 3 := by decide +kernel
def cK7_206 : List ℕ := [823132992, 823133217]
def h7_206 : cnt 7 ((cK7_206).map (unpkr 8)) = 2 := by decide +kernel
def cK7_207 : List ℕ := [823133442, 823136592]
def h7_207 : cnt 7 ((cK7_207).map (unpkr 8)) = 2 := by decide +kernel
def cK7_208 : List ℕ := [823136817]
def h7_208 : cnt 7 ((cK7_208).map (unpkr 8)) = 1 := by decide +kernel
def cK7_209 : List ℕ := [823137042]
def h7_209 : cnt 7 ((cK7_209).map (unpkr 8)) = 1 := by decide +kernel
def cK7_210 : List ℕ := [823140417]
def h7_210 : cnt 7 ((cK7_210).map (unpkr 8)) = 1 := by decide +kernel
def cK7_211 : List ℕ := [823140642]
def h7_211 : cnt 7 ((cK7_211).map (unpkr 8)) = 1 := by decide +kernel
def cK7_212 : List ℕ := [823140867, 823144467]
def h7_212 : cnt 7 ((cK7_212).map (unpkr 8)) = 2 := by decide +kernel
def cK7_213 : List ℕ := [823197792]
def h7_213 : cnt 7 ((cK7_213).map (unpkr 8)) = 1 := by decide +kernel
def cK7_214 : List ℕ := [823198017]
def h7_214 : cnt 7 ((cK7_214).map (unpkr 8)) = 1 := by decide +kernel
def cK7_215 : List ℕ := [823198242]
def h7_215 : cnt 7 ((cK7_215).map (unpkr 8)) = 1 := by decide +kernel
def cK7_216 : List ℕ := [823198467]
def h7_216 : cnt 7 ((cK7_216).map (unpkr 8)) = 1 := by decide +kernel
def cK7_217 : List ℕ := [823201842]
def h7_217 : cnt 7 ((cK7_217).map (unpkr 8)) = 1 := by decide +kernel
def cK7_218 : List ℕ := [823202067]
def h7_218 : cnt 7 ((cK7_218).map (unpkr 8)) = 1 := by decide +kernel
def cK7_219 : List ℕ := [823205892, 823263267, 823263492]
def h7_219 : cnt 7 ((cK7_219).map (unpkr 8)) = 3 := by decide +kernel
def cK7_220 : List ℕ := [824180817]
def h7_220 : cnt 7 ((cK7_220).map (unpkr 8)) = 1 := by decide +kernel
def cK7_221 : List ℕ := [824181042]
def h7_221 : cnt 7 ((cK7_221).map (unpkr 8)) = 1 := by decide +kernel
def cK7_222 : List ℕ := [824181267]
def h7_222 : cnt 7 ((cK7_222).map (unpkr 8)) = 1 := by decide +kernel
def cK7_223 : List ℕ := [824184867, 824185092]
def h7_223 : cnt 7 ((cK7_223).map (unpkr 8)) = 2 := by decide +kernel
def cK7_224 : List ℕ := [824246292, 825229317, 838861392]
def h7_224 : cnt 7 ((cK7_224).map (unpkr 8)) = 3 := by decide +kernel
def cK7_225 : List ℕ := [838861617, 838861842]
def h7_225 : cnt 7 ((cK7_225).map (unpkr 8)) = 2 := by decide +kernel
def cK7_226 : List ℕ := [838864992]
def h7_226 : cnt 7 ((cK7_226).map (unpkr 8)) = 1 := by decide +kernel
def cK7_227 : List ℕ := [838865217]
def h7_227 : cnt 7 ((cK7_227).map (unpkr 8)) = 1 := by decide +kernel
def cK7_228 : List ℕ := [838865442]
def h7_228 : cnt 7 ((cK7_228).map (unpkr 8)) = 1 := by decide +kernel
def cK7_229 : List ℕ := [838865667, 838869042]
def h7_229 : cnt 7 ((cK7_229).map (unpkr 8)) = 2 := by decide +kernel
def cK7_230 : List ℕ := [838869267, 838873092]
def h7_230 : cnt 7 ((cK7_230).map (unpkr 8)) = 2 := by decide +kernel
def cK7_231 : List ℕ := [838926417]
def h7_231 : cnt 7 ((cK7_231).map (unpkr 8)) = 1 := by decide +kernel
def cK7_232 : List ℕ := [838926642]
def h7_232 : cnt 7 ((cK7_232).map (unpkr 8)) = 1 := by decide +kernel
def cK7_233 : List ℕ := [838926867]
def h7_233 : cnt 7 ((cK7_233).map (unpkr 8)) = 1 := by decide +kernel
def cK7_234 : List ℕ := [838930467, 838930692]
def h7_234 : cnt 7 ((cK7_234).map (unpkr 8)) = 2 := by decide +kernel
def cK7_235 : List ℕ := [838991892, 839909442]
def h7_235 : cnt 7 ((cK7_235).map (unpkr 8)) = 2 := by decide +kernel
def cK7_236 : List ℕ := [839909667, 839909892]
def h7_236 : cnt 7 ((cK7_236).map (unpkr 8)) = 2 := by decide +kernel
def cK7_237 : List ℕ := [839913492, 839974917, 855638067, 855638292, 855642117]
def h7_237 : cnt 7 ((cK7_237).map (unpkr 8)) = 5 := by decide +kernel
def Kseg7_3 : List (List ℕ) := [cK7_160, cK7_161, cK7_162, cK7_163, cK7_164, cK7_165, cK7_166, cK7_167, cK7_168, cK7_169, cK7_170, cK7_171, cK7_172, cK7_173, cK7_174, cK7_175, cK7_176, cK7_177, cK7_178, cK7_179, cK7_180, cK7_181, cK7_182, cK7_183, cK7_184, cK7_185, cK7_186, cK7_187, cK7_188, cK7_189, cK7_190, cK7_191, cK7_192, cK7_193, cK7_194, cK7_195, cK7_196, cK7_197, cK7_198, cK7_199, cK7_200, cK7_201, cK7_202, cK7_203, cK7_204, cK7_205, cK7_206, cK7_207, cK7_208, cK7_209, cK7_210, cK7_211, cK7_212, cK7_213, cK7_214, cK7_215, cK7_216, cK7_217, cK7_218, cK7_219, cK7_220, cK7_221, cK7_222, cK7_223, cK7_224, cK7_225, cK7_226, cK7_227, cK7_228, cK7_229, cK7_230, cK7_231, cK7_232, cK7_233, cK7_234, cK7_235, cK7_236, cK7_237]
def cK7_238 : List ℕ := [1073743392, 1073743617, 1073746992, 1073747217]
def h7_238 : cnt 7 ((cK7_238).map (unpkr 8)) = 4 := by decide +kernel
def cK7_239 : List ℕ := [1073750592, 1073750817]
def h7_239 : cnt 7 ((cK7_239).map (unpkr 8)) = 2 := by decide +kernel
def cK7_240 : List ℕ := [1073751042, 1073754192, 1073754417]
def h7_240 : cnt 7 ((cK7_240).map (unpkr 8)) = 3 := by decide +kernel
def cK7_241 : List ℕ := [1073754642, 1073758242, 1073758467]
def h7_241 : cnt 7 ((cK7_241).map (unpkr 8)) = 3 := by decide +kernel
def cK7_242 : List ℕ := [1073808192, 1073808417]
def h7_242 : cnt 7 ((cK7_242).map (unpkr 8)) = 2 := by decide +kernel
def cK7_243 : List ℕ := [1073808642, 1073811792]
def h7_243 : cnt 7 ((cK7_243).map (unpkr 8)) = 2 := by decide +kernel
def cK7_244 : List ℕ := [1073812017]
def h7_244 : cnt 7 ((cK7_244).map (unpkr 8)) = 1 := by decide +kernel
def cK7_245 : List ℕ := [1073812242]
def h7_245 : cnt 7 ((cK7_245).map (unpkr 8)) = 1 := by decide +kernel
def cK7_246 : List ℕ := [1073815617]
def h7_246 : cnt 7 ((cK7_246).map (unpkr 8)) = 1 := by decide +kernel
def cK7_247 : List ℕ := [1073815842]
def h7_247 : cnt 7 ((cK7_247).map (unpkr 8)) = 1 := by decide +kernel
def cK7_248 : List ℕ := [1073816067, 1073819667, 1073872992]
def h7_248 : cnt 7 ((cK7_248).map (unpkr 8)) = 3 := by decide +kernel
def cK7_249 : List ℕ := [1073873217]
def h7_249 : cnt 7 ((cK7_249).map (unpkr 8)) = 1 := by decide +kernel
def cK7_250 : List ℕ := [1073873442, 1073873667]
def h7_250 : cnt 7 ((cK7_250).map (unpkr 8)) = 2 := by decide +kernel
def cK7_251 : List ℕ := [1073877042]
def h7_251 : cnt 7 ((cK7_251).map (unpkr 8)) = 1 := by decide +kernel
def cK7_252 : List ℕ := [1073877267, 1073881092, 1073938467]
def h7_252 : cnt 7 ((cK7_252).map (unpkr 8)) = 3 := by decide +kernel
def cK7_253 : List ℕ := [1073938692, 1074790992]
def h7_253 : cnt 7 ((cK7_253).map (unpkr 8)) = 2 := by decide +kernel
def cK7_254 : List ℕ := [1074791217]
def h7_254 : cnt 7 ((cK7_254).map (unpkr 8)) = 1 := by decide +kernel
def cK7_255 : List ℕ := [1074791442, 1074794592]
def h7_255 : cnt 7 ((cK7_255).map (unpkr 8)) = 2 := by decide +kernel
def cK7_256 : List ℕ := [1074794817]
def h7_256 : cnt 7 ((cK7_256).map (unpkr 8)) = 1 := by decide +kernel
def cK7_257 : List ℕ := [1074795042]
def h7_257 : cnt 7 ((cK7_257).map (unpkr 8)) = 1 := by decide +kernel
def cK7_258 : List ℕ := [1074795267]
def h7_258 : cnt 7 ((cK7_258).map (unpkr 8)) = 1 := by decide +kernel
def cK7_259 : List ℕ := [1074798642]
def h7_259 : cnt 7 ((cK7_259).map (unpkr 8)) = 1 := by decide +kernel
def cK7_260 : List ℕ := [1074798867, 1074802692]
def h7_260 : cnt 7 ((cK7_260).map (unpkr 8)) = 2 := by decide +kernel
def cK7_261 : List ℕ := [1074856017]
def h7_261 : cnt 7 ((cK7_261).map (unpkr 8)) = 1 := by decide +kernel
def cK7_262 : List ℕ := [1074856242]
def h7_262 : cnt 7 ((cK7_262).map (unpkr 8)) = 1 := by decide +kernel
def cK7_263 : List ℕ := [1074856467]
def h7_263 : cnt 7 ((cK7_263).map (unpkr 8)) = 1 := by decide +kernel
def cK7_264 : List ℕ := [1074860067]
def h7_264 : cnt 7 ((cK7_264).map (unpkr 8)) = 1 := by decide +kernel
def cK7_265 : List ℕ := [1074860292, 1074921492, 1075839042]
def h7_265 : cnt 7 ((cK7_265).map (unpkr 8)) = 3 := by decide +kernel
def cK7_266 : List ℕ := [1075839267, 1075839492, 1075843092, 1075904517]
def h7_266 : cnt 7 ((cK7_266).map (unpkr 8)) = 4 := by decide +kernel
def cK7_267 : List ℕ := [1090519392]
def h7_267 : cnt 7 ((cK7_267).map (unpkr 8)) = 1 := by decide +kernel
def cK7_268 : List ℕ := [1090519617]
def h7_268 : cnt 7 ((cK7_268).map (unpkr 8)) = 1 := by decide +kernel
def cK7_269 : List ℕ := [1090519842, 1090520067]
def h7_269 : cnt 7 ((cK7_269).map (unpkr 8)) = 2 := by decide +kernel
def cK7_270 : List ℕ := [1090523217]
def h7_270 : cnt 7 ((cK7_270).map (unpkr 8)) = 1 := by decide +kernel
def cK7_271 : List ℕ := [1090523442]
def h7_271 : cnt 7 ((cK7_271).map (unpkr 8)) = 1 := by decide +kernel
def cK7_272 : List ℕ := [1090523667]
def h7_272 : cnt 7 ((cK7_272).map (unpkr 8)) = 1 := by decide +kernel
def cK7_273 : List ℕ := [1090527267, 1090527492]
def h7_273 : cnt 7 ((cK7_273).map (unpkr 8)) = 2 := by decide +kernel
def cK7_274 : List ℕ := [1090584642]
def h7_274 : cnt 7 ((cK7_274).map (unpkr 8)) = 1 := by decide +kernel
def cK7_275 : List ℕ := [1090584867, 1090585092]
def h7_275 : cnt 7 ((cK7_275).map (unpkr 8)) = 2 := by decide +kernel
def cK7_276 : List ℕ := [1090588692, 1090650117, 1091567667]
def h7_276 : cnt 7 ((cK7_276).map (unpkr 8)) = 3 := by decide +kernel
def cK7_277 : List ℕ := [1091567892, 1091571717, 1107296292, 1107296517]
def h7_277 : cnt 7 ((cK7_277).map (unpkr 8)) = 4 := by decide +kernel
def Kseg7_4 : List (List ℕ) := [cK7_238, cK7_239, cK7_240, cK7_241, cK7_242, cK7_243, cK7_244, cK7_245, cK7_246, cK7_247, cK7_248, cK7_249, cK7_250, cK7_251, cK7_252, cK7_253, cK7_254, cK7_255, cK7_256, cK7_257, cK7_258, cK7_259, cK7_260, cK7_261, cK7_262, cK7_263, cK7_264, cK7_265, cK7_266, cK7_267, cK7_268, cK7_269, cK7_270, cK7_271, cK7_272, cK7_273, cK7_274, cK7_275, cK7_276, cK7_277]
def cK7_278 : List ℕ := [1342177392, 1342177617]
def h7_278 : cnt 7 ((cK7_278).map (unpkr 8)) = 2 := by decide +kernel
def cK7_279 : List ℕ := [1342177842, 1342178067]
def h7_279 : cnt 7 ((cK7_279).map (unpkr 8)) = 2 := by decide +kernel
def cK7_280 : List ℕ := [1342181442]
def h7_280 : cnt 7 ((cK7_280).map (unpkr 8)) = 1 := by decide +kernel
def cK7_281 : List ℕ := [1342181667, 1342181892, 1342185492]
def h7_281 : cnt 7 ((cK7_281).map (unpkr 8)) = 3 := by decide +kernel
def cK7_282 : List ℕ := [1342242867, 1342243092, 1342246917, 1343225892, 1343226117, 1358954517]
def h7_282 : cnt 7 ((cK7_282).map (unpkr 8)) = 6 := by decide +kernel
def Kseg7_5 : List (List ℕ) := [cK7_278, cK7_279, cK7_280, cK7_281, cK7_282]
def cK7_283 : List ℕ := [1610612742]
def h7_283 : cnt 7 ((cK7_283).map (unpkr 8)) = 1 := by decide +kernel
def Kseg7_6 : List (List ℕ) := [cK7_283]
def Kseg7_7 : List (List ℕ) := []
def Kseg7_8 : List (List ℕ) := []
def Kseg7_9 : List (List ℕ) := []
def Kseg7_10 : List (List ℕ) := []
def Kseg7_11 : List (List ℕ) := []
def Kseg7_12 : List (List ℕ) := []
def Ks7 : List (List ℕ) := [(Kseg7_0).flatten, (Kseg7_1).flatten, (Kseg7_2).flatten, (Kseg7_3).flatten, (Kseg7_4).flatten, (Kseg7_5).flatten, (Kseg7_6).flatten, (Kseg7_7).flatten, (Kseg7_8).flatten, (Kseg7_9).flatten, (Kseg7_10).flatten, (Kseg7_11).flatten, (Kseg7_12).flatten]
def gx7_0 : ((gbody 7 0 12 42 (gen3 7) 0).map pkr == (Ks7)[0]'(by decide)) = true := by decide +kernel
def gx7_1 : ((gbody 7 0 12 42 (gen3 7) 1).map pkr == (Ks7)[1]'(by decide)) = true := by decide +kernel
def gx7_2 : ((gbody 7 0 12 42 (gen3 7) 2).map pkr == (Ks7)[2]'(by decide)) = true := by decide +kernel
def gx7_3 : ((gbody 7 0 12 42 (gen3 7) 3).map pkr == (Ks7)[3]'(by decide)) = true := by decide +kernel
def gx7_4 : ((gbody 7 0 12 42 (gen3 7) 4).map pkr == (Ks7)[4]'(by decide)) = true := by decide +kernel
def gx7_5 : ((gbody 7 0 12 42 (gen3 7) 5).map pkr == (Ks7)[5]'(by decide)) = true := by decide +kernel
def gx7_6 : ((gbody 7 0 12 42 (gen3 7) 6).map pkr == (Ks7)[6]'(by decide)) = true := by decide +kernel
def gx7_7 : ((gbody 7 0 12 42 (gen3 7) 7).map pkr == (Ks7)[7]'(by decide)) = true := by decide +kernel
def gx7_8 : ((gbody 7 0 12 42 (gen3 7) 8).map pkr == (Ks7)[8]'(by decide)) = true := by decide +kernel
def gx7_9 : ((gbody 7 0 12 42 (gen3 7) 9).map pkr == (Ks7)[9]'(by decide)) = true := by decide +kernel
def gx7_10 : ((gbody 7 0 12 42 (gen3 7) 10).map pkr == (Ks7)[10]'(by decide)) = true := by decide +kernel
def gx7_11 : ((gbody 7 0 12 42 (gen3 7) 11).map pkr == (Ks7)[11]'(by decide)) = true := by decide +kernel
def gx7_12 : ((gbody 7 0 12 42 (gen3 7) 12).map pkr == (Ks7)[12]'(by decide)) = true := by decide +kernel
def srt7 : sortedB (Ks7).flatten = true := by decide +kernel

end OMA.Aux512386
namespace OMA.Aux512386
open OMA.S_mo_512386 MvPolynomial

def lap_eq_det {R : Type*} [CommRing R] (B : ℕ → ℕ → R) (m : ℕ) (rows cols : List ℕ)
    (hr : rows.length = m) (hc : cols.length = m) :
    lap B rows cols = (Matrix.of fun i j : Fin m => B (rows[i]'(by lia)) (cols[j]'(by lia))).det := by
  induction rows generalizing m cols with
  | nil =>
    subst hr
    simp [lap]
  | cons r rs ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨rs.length, by simp at hr; lia⟩
    rw [Matrix.det_succ_row_zero, lap]
    refine Finset.sum_equiv (finCongr hc) (by simp) ?_
    intro p _
    have hl : (cols.eraseIdx p).length = k := by
      rw [List.length_eraseIdx]; simp at hr; split <;> lia
    rw [ih k (cols.eraseIdx p) (by simp at hr; lia) hl]
    congr 2
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    congr 1
    simp only [Fin.getElem_fin]
    rw [List.getElem_eraseIdx]
    have hp : ((finCongr hc p : Fin (k+1)) : ℕ) = p := rfl
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, hp]
    split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def] <;> lia

end OMA.Aux512386
namespace OMA.Aux512386
open OMA.S_mo_512386 MvPolynomial

noncomputable def f3_FmN (n : ℕ) : Matrix (Fin (NN n)) (Fin (NN n)) (MvPolynomial ℕ ℤ) := Fm n

def f3_matA (n : ℕ) :
    (Matrix.of fun i j : Fin (NN n) => A n ((List.range (NN n))[i]'(by simp))
      ((List.range (NN n))[j]'(by simp))) =
    (Matrix.transpose (f3_FmN n)).submatrix Fin.revPerm id := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.of_apply, Fin.getElem_fin, List.getElem_range, Matrix.submatrix_apply,
    Matrix.transpose_apply, id, Fin.revPerm_apply, f3_FmN]
  unfold A
  rw [dif_pos ⟨i.2, j.2⟩]
  congr 1 <;> apply Fin.ext <;> simp [Fin.val_rev] <;> lia

def detA_eq (n : ℕ) (hn : 1 ≤ n) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      lap (A n) (List.range (NN n)) (List.range (NN n)) = C ε * (Fm n).det := by
  refine ⟨((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (NN n)))) : ℤ), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (NN n)))) with h | h <;>
      simp [h]
  · rw [lap_eq_det (A n) (NN n) _ _ (by simp) (by simp), f3_matA, Matrix.det_permute,
      Matrix.det_transpose]
    simp only [map_intCast, eq_intCast]
    rfl

end OMA.Aux512386
namespace OMA.Aux512386
open OMA.S_mo_512386 MvPolynomial

def f3_det_wh {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (MvPolynomial ℕ ℤ))
    (w : ℕ → ℤ) (dc dr : ι → ℤ) (h : ∀ r c, IsWeightedHomogeneous w (M r c) (dc c - dr r)) :
    IsWeightedHomogeneous w M.det (∑ c, dc c - ∑ r, dr r) := by
  rw [Matrix.det_apply]
  apply IsWeightedHomogeneous.sum
  intro σ _
  have hp : IsWeightedHomogeneous w (∏ i, M (σ i) i) (∑ i, (dc i - dr (σ i))) :=
    IsWeightedHomogeneous.prod _ _ _ (fun i _ => h _ _)
  rw [Finset.sum_sub_distrib, Equiv.sum_comp σ dr] at hp
  rw [Units.smul_def]
  exact (weightedHomogeneousSubmodule ℤ w _).smul_mem _ hp

def f3_ew_ne (n : ℕ) (r c : Index n) (h : entryWeight n r c ≠ 0) :
    rowShift n r ≤ c.val ∧ (r.val < n - 1 → c.val - rowShift n r ≤ n) ∧
      (¬ r.val < n - 1 → c.val - rowShift n r < n) := by
  unfold entryWeight at h
  simp only at h
  split_ifs at h with h1 h2 h3 <;> simp_all <;> lia

def f3_entry_hom (n : ℕ) (w : ℕ → ℤ) (r c : Index n) (deg : ℤ)
    (h0 : entryWeight n r c ≠ 0 → c.val = 0 → deg = 0)
    (h1 : entryWeight n r c ≠ 0 → c.val ≠ 0 → w (c.val - rowShift n r) = deg) :
    IsWeightedHomogeneous w (Fm n r c) deg := by
  unfold Fm
  by_cases he : entryWeight n r c = 0
  · rw [he, monomial_zero]; exact isWeightedHomogeneous_zero _ _ _
  apply isWeightedHomogeneous_monomial
  split_ifs with hc
  · rw [map_zero]; exact (h0 he hc).symm
  · rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), one_smul]
    exact h1 he hc

def f3_coeff_weight {w : ℕ → ℤ} {P : MvPolynomial ℕ ℤ} {m : ℤ} (hP : IsWeightedHomogeneous w P m)
    (b : ℕ →₀ ℕ) (hb : coeff b P ≠ 0) : (∑ i ∈ b.support, (b i : ℤ) * w i) = m := by
  have := hP hb
  rw [Finsupp.weight_apply, Finsupp.sum] at this
  simpa [nsmul_eq_mul] using this

end OMA.Aux512386
namespace OMA.Aux512386
open OMA.S_mo_512386 MvPolynomial

def f3_sum_ite (m : ℕ) : (∑ x ∈ Finset.range (m + 1), (if x = 0 then (0:ℤ) else 1)) = m := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; simp

def f3_gauss (k : ℕ) : (∑ x ∈ Finset.range k, (x : ℤ)) * 2 = (k : ℤ) * ((k : ℤ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring

def f3_sum_rs (n : ℕ) :
    (∑ x ∈ Finset.range (n - 1 + n), rsN n x) =
      (∑ x ∈ Finset.range (n - 1), x) + ∑ x ∈ Finset.range n, x := by
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl; intro x hx; simp at hx; simp [rsN, hx]
  · apply Finset.sum_congr rfl; intro x _; simp [rsN]

def f3_supp_sub (n : ℕ) (b : ℕ →₀ ℕ) (h : ∀ i, n < i → b i = 0) (f : ℕ → ℤ) :
    (∑ i ∈ b.support, f i) = ∑ i ∈ Finset.range (n + 1), (if b i = 0 then 0 else f i) := by
  calc (∑ i ∈ b.support, f i) = ∑ i ∈ b.support, (if b i = 0 then 0 else f i) := by
        apply Finset.sum_congr rfl; intro i hi; rw [Finsupp.mem_support_iff] at hi; simp [hi]
    _ = _ := by
        apply Finset.sum_subset
        · intro i hi; rw [Finsupp.mem_support_iff] at hi; simp only [Finset.mem_range]
          by_contra hc; exact hi (h i (by lia))
        · intro i _ hi; rw [Finsupp.mem_support_iff, not_not] at hi; simp [hi]

def support_shape (n : ℕ) (hn : 1 ≤ n) (b : ℕ →₀ ℕ) (hb : coeff b (Fm n).det ≠ 0) :
    (∀ i, n < i → b i = 0) ∧ (∑ i ∈ Finset.range (n + 1), b i) = 2 * n - 2 ∧
      (∑ i ∈ Finset.range (n + 1), i * b i) = n * (n - 1) := by
  -- weight 3: no variable beyond n
  have h3 := f3_coeff_weight (f3_det_wh (Fm n) (fun i => if n < i then 1 else 0) (fun _ => 0) (fun _ => 0)
    (fun r c => f3_entry_hom n _ r c _ (fun _ _ => by simp)
      (fun he _ => by
        have := f3_ew_ne n r c he
        have : c.val - rowShift n r ≤ n := by by_cases hr : r.val < n - 1 <;> simp_all <;> lia
        simp; lia))) b hb
  simp only [Finset.sum_const_zero, sub_zero] at h3
  have hz : ∀ i, n < i → b i = 0 := by
    intro i hi
    by_contra hbi
    have hnn : ∀ j ∈ b.support, 0 ≤ (b j : ℤ) * (if n < j then 1 else 0) := by
      intro j _; split_ifs <;> simp
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h3 i (by simpa using hbi)
    simp [hi] at this; exact hbi this
  refine ⟨hz, ?_, ?_⟩
  · have h1 := f3_coeff_weight (f3_det_wh (Fm n) (fun _ => 1) (fun c => if c.val = 0 then 0 else 1)
      (fun _ => 0) (fun r c => f3_entry_hom n _ r c _ (fun _ hc => by simp [hc])
        (fun _ hc => by simp [hc]))) b hb
    simp only [Finset.sum_const_zero, sub_zero, mul_one] at h1
    rw [f3_supp_sub n b hz] at h1
    rw [Fin.sum_univ_eq_sum_range (fun x => if x = 0 then (0:ℤ) else 1)] at h1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
    rw [show m + 1 - 1 + (m + 1) = (2 * m) + 1 by lia, f3_sum_ite] at h1
    have : (∑ i ∈ Finset.range (m + 1 + 1), (b i : ℤ)) = 2 * m := by
      rw [show (2:ℤ) * m = ((2 * m : ℕ) : ℤ) by push_cast; ring, ← h1]; apply Finset.sum_congr rfl; intro i _; split_ifs with h <;> simp [h]
    have h' : ((∑ i ∈ Finset.range (m + 1 + 1), b i : ℕ) : ℤ) = ((2 * m : ℕ) : ℤ) := by
      push_cast; exact this
    have := Nat.cast_injective h'
    rw [this]; lia
  · have h2 := f3_coeff_weight (f3_det_wh (Fm n) (fun i => (i : ℤ)) (fun c => (c.val : ℤ))
      (fun r => (rowShift n r : ℤ)) (fun r c => f3_entry_hom n _ r c _
        (fun he hc => by have := (f3_ew_ne n r c he).1; rw [hc] at this; simp [hc]; lia)
        (fun he _ => by have := (f3_ew_ne n r c he).1; push_cast [this]; ring))) b hb
    rw [f3_supp_sub n b hz] at h2
    have hrs : ∀ r : Index n, rowShift n r = rsN n r.val := fun r => rfl
    simp only [hrs] at h2
    rw [Fin.sum_univ_eq_sum_range (fun x => (x : ℤ)),
      Fin.sum_univ_eq_sum_range (fun x => (rsN n x : ℤ))] at h2
    have hs := f3_sum_rs n
    have e1 := Finset.sum_range_id_mul_two (n - 1 + n)
    have e2 := Finset.sum_range_id_mul_two (n - 1)
    have e3 := Finset.sum_range_id_mul_two n
    have hcast1 : (∑ x ∈ Finset.range (n - 1 + n), (x : ℤ)) = ((∑ x ∈ Finset.range (n - 1 + n), x : ℕ) : ℤ) := by
      push_cast; rfl
    have hcast2 : (∑ x ∈ Finset.range (n - 1 + n), (rsN n x : ℤ)) =
        ((∑ x ∈ Finset.range (n - 1 + n), rsN n x : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast1, hcast2, hs] at h2
    have hL : (∑ i ∈ Finset.range (n + 1), ((i * b i : ℕ) : ℤ)) =
        ∑ i ∈ Finset.range (n + 1), (if b i = 0 then 0 else (b i : ℤ) * (i : ℤ)) := by
      apply Finset.sum_congr rfl; intro i _; split_ifs with h <;> simp [h]; ring
    rw [← hL] at h2
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
    simp only [show m + 1 - 1 = m by lia] at e1 e2 e3 h2 ⊢
    have key : ((∑ i ∈ Finset.range (m + 1 + 1), i * b i : ℕ) : ℤ) = (((m + 1) * m : ℕ) : ℤ) := by
      push_cast at h2 ⊢
      have g1 := f3_gauss (m + (m + 1))
      have g2 := f3_gauss m
      have g3 := f3_gauss (m + 1)
      push_cast at g1 g3
      rw [h2]; nlinarith [g1, g2, g3]
    exact Nat.cast_injective key

end OMA.Aux512386

namespace OMA.Aux512386
open OMA.S_mo_512386 MvPolynomial

def f1_coeff_gp (n k : ℕ) :
    (genericPolynomial n).coeff k = if k ≤ n then (X (n - k) : MvPolynomial ℕ ℤ) else 0 := by
  unfold genericPolynomial
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  split_ifs with hk
  · rw [Finset.sum_eq_single (n - k)]
    · rw [if_pos (by lia)]
    · intro b hb hne
      rw [if_neg]
      simp only [Finset.mem_range] at hb
      lia
    · intro h
      exfalso; apply h; simp only [Finset.mem_range]; lia
  · apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg]
    simp only [Finset.mem_range] at hb
    lia

def natDegree_gp (n : ℕ) (hn : 1 ≤ n) : (genericPolynomial n).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [f1_coeff_gp, if_neg (by lia)]
  · rw [f1_coeff_gp, if_pos le_rfl, Nat.sub_self]
    exact X_ne_zero 0

def f1_det_Fm (n : ℕ) :
    (Fm n).det = ∑ σ : Equiv.Perm (Index n), monomial (exponentVector n σ) (signedWeight n σ) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.transpose_apply, Fm]
  rw [← monomial_sum_prod, Units.smul_def, zsmul_eq_mul,
    show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial ℕ ℤ) = C (Equiv.Perm.sign σ : ℤ) by simp,
    C_mul_monomial]
  rfl

def f1_coeff_det (n : ℕ) (a : ℕ →₀ ℕ) :
    coeff a (Fm n).det = ∑ σ ∈ Finset.univ.filter (fun σ => exponentVector n σ = a), signedWeight n σ := by
  rw [f1_det_Fm, coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [coeff_monomial]

def countFormula_eq (n : ℕ) : countFormula n = (Fm n).det.support.card := by
  unfold countFormula
  apply congrArg Finset.card
  ext a
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, mem_support_iff,
    f1_coeff_det]
  constructor
  · rintro ⟨_, h⟩
    convert h using 2
  · intro h
    refine ⟨?_, by convert h using 2⟩
    by_contra hne
    push Not at hne
    apply h
    apply Finset.sum_eq_zero
    intro σ hσ
    simp only [Finset.mem_filter] at hσ
    exact absurd hσ.2 (hne σ)


def f1_sd_entry {R : Type*} [CommRing R] (f : Polynomial R) (hN : 0 < f.natDegree)
    (i j : Fin (f.natDegree - 1 + f.natDegree)) :
    Polynomial.sylvesterDeriv f i j =
      if i.val = 2 * f.natDegree - 2 then
        (if j.val = f.natDegree - 2 then 1 else if j.val = 2 * f.natDegree - 2 then (f.natDegree : R) else 0)
      else if j.val < f.natDegree - 1 then
        (if j.val ≤ i.val ∧ i.val ≤ j.val + f.natDegree then f.coeff (i.val - j.val) else 0)
      else (if j.val - (f.natDegree - 1) ≤ i.val ∧ i.val ≤ j.val - (f.natDegree - 1) + (f.natDegree - 1) then
        f.derivative.coeff (i.val - (j.val - (f.natDegree - 1))) else 0) := by
  rw [Polynomial.sylvesterDeriv, dif_neg (by lia), Matrix.updateRow_apply]
  by_cases hi : i.val = 2 * f.natDegree - 2
  · rw [if_pos (Fin.ext hi), if_pos hi]
  · rw [if_neg (fun h => hi (by rw [h])), if_neg hi]
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Fin.val_castAdd, Set.mem_Icc]
      rw [if_pos j₁.isLt]
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Fin.val_natAdd, Set.mem_Icc,
        Nat.add_sub_cancel_left]
      rw [if_neg (show ¬ (f.natDegree - 1 + (j₁ : ℕ) < f.natDegree - 1) by lia)]


def f1_rhoF (n : ℕ) (c : Index n) : Index n := ⟨n - 1 + n - 1 - c.val, by have := c.isLt; lia⟩

def f1_gamF (n : ℕ) (r : Index n) : Index n :=
  ⟨if r.val < n - 1 then n - 2 - r.val else 3 * n - 3 - r.val, by have := r.isLt; split_ifs <;> lia⟩

def f1_ent (n : ℕ) (hn : 1 ≤ n)
    (hT : (genericPolynomial n).natDegree - 1 + (genericPolynomial n).natDegree = n - 1 + n)
    (c r : Index n) :
    Fm n r c = Polynomial.sylvesterDeriv (genericPolynomial n)
      (Fin.cast hT.symm (f1_rhoF n c)) (Fin.cast hT.symm (f1_gamF n r)) := by
  have hd := natDegree_gp n hn
  rw [f1_sd_entry _ (by rw [hd]; lia)]
  simp only [Fin.val_cast, f1_rhoF, f1_gamF, hd, f1_coeff_gp, Polynomial.coeff_derivative]
  unfold Fm entryWeight rowShift
  have hc := c.isLt
  have hr := r.isLt
  generalize (c : ℕ) = cv at *
  generalize (r : ℕ) = rv at *
  by_cases hrl : rv < n - 1
  · simp only [if_pos hrl]
    by_cases hc0 : cv = 0
    · subst hc0
      rw [if_pos (show n - 1 + n - 1 - 0 = 2 * n - 2 by lia)]
      by_cases hr0 : rv = 0
      · subst hr0
        simp
      · rw [if_neg (show ¬ (n - 2 - rv = n - 2) by lia), if_neg (show ¬ (n - 2 - rv = 2 * n - 2) by lia)]
        simp [show 0 < rv by lia]
    · rw [if_neg (show ¬ (n - 1 + n - 1 - cv = 2 * n - 2) by lia), if_pos (show n - 2 - rv < n - 1 by lia)]
      simp only [if_neg hc0]
      by_cases hcond : rv ≤ cv ∧ cv ≤ n + rv
      · rw [if_pos (show n - 2 - rv ≤ n - 1 + n - 1 - cv ∧ n - 1 + n - 1 - cv ≤ n - 2 - rv + n by lia),
          if_pos (show n - 1 + n - 1 - cv - (n - 2 - rv) ≤ n by lia),
          show n - (n - 1 + n - 1 - cv - (n - 2 - rv)) = cv - rv by lia,
          if_neg (show ¬ cv < rv by lia), if_pos (show cv - rv ≤ n by lia)]
        rfl
      · rw [if_neg (show ¬ (n - 2 - rv ≤ n - 1 + n - 1 - cv ∧ n - 1 + n - 1 - cv ≤ n - 2 - rv + n) by lia)]
        by_cases hlt : cv < rv
        · simp [hlt]
        · simp [hlt, show ¬ cv - rv ≤ n by lia]
  · simp only [if_neg hrl]
    by_cases hc0 : cv = 0
    · subst hc0
      rw [if_pos (show n - 1 + n - 1 - 0 = 2 * n - 2 by lia)]
      by_cases hr0 : rv = n - 1
      · subst hr0
        by_cases hn1 : n = 1
        · subst hn1
          simp
        · rw [if_neg (show ¬ (3 * n - 3 - (n - 1) = n - 2) by lia), if_pos (show 3 * n - 3 - (n - 1) = 2 * n - 2 by lia)]
          simp
      · rw [if_neg (show ¬ (3 * n - 3 - rv = n - 2) by lia), if_neg (show ¬ (3 * n - 3 - rv = 2 * n - 2) by lia)]
        simp [show 0 < rv - (n - 1) by lia]
    · rw [if_neg (show ¬ (n - 1 + n - 1 - cv = 2 * n - 2) by lia), if_neg (show ¬ (3 * n - 3 - rv < n - 1) by lia)]
      simp only [if_neg hc0]
      by_cases hcond : rv - (n - 1) ≤ cv ∧ cv ≤ n - 1 + (rv - (n - 1))
      · rw [if_pos (show 3 * n - 3 - rv - (n - 1) ≤ n - 1 + n - 1 - cv ∧
            n - 1 + n - 1 - cv ≤ 3 * n - 3 - rv - (n - 1) + (n - 1) by lia),
          if_pos (show n - 1 + n - 1 - cv - (3 * n - 3 - rv - (n - 1)) + 1 ≤ n by lia),
          show n - (n - 1 + n - 1 - cv - (3 * n - 3 - rv - (n - 1)) + 1) = cv - (rv - (n - 1)) by lia,
          if_neg (show ¬ cv < rv - (n - 1) by lia),
          show n - (cv - (rv - (n - 1))) = n - 1 + n - 1 - cv - (3 * n - 3 - rv - (n - 1)) + 1 by lia,
          ← C_mul_X_eq_monomial, mul_comm]
        simp
      · rw [if_neg (show ¬ (3 * n - 3 - rv - (n - 1) ≤ n - 1 + n - 1 - cv ∧
            n - 1 + n - 1 - cv ≤ 3 * n - 3 - rv - (n - 1) + (n - 1)) by lia)]
        by_cases hlt : cv < rv - (n - 1)
        · simp [hlt]
        · simp [hlt, show n - (cv - (rv - (n - 1))) = 0 by lia]

def f1_rho_inv (n : ℕ) : Function.Involutive (f1_rhoF n) := fun c => by
  apply Fin.ext
  have := c.isLt
  simp only [f1_rhoF]
  lia

def f1_gam_inv (n : ℕ) : Function.Involutive (f1_gamF n) := fun r => by
  apply Fin.ext
  have := r.isLt
  simp only [f1_gamF]
  split_ifs <;> lia

def f1_det_sd (n : ℕ) (hn : 1 ≤ n) : ∃ ε : ℤ, ε * ε = 1 ∧
    (Polynomial.sylvesterDeriv (genericPolynomial n)).det = C ε * (Fm n).det := by
  have hd := natDegree_gp n hn
  have hT : (genericPolynomial n).natDegree - 1 + (genericPolynomial n).natDegree = n - 1 + n := by
    rw [hd]
  rw [← Matrix.det_reindex_self (finCongr hT)]
  set M' := Matrix.reindex (finCongr hT) (finCongr hT) (Polynomial.sylvesterDeriv (genericPolynomial n))
    with hM'
  set ρ := (f1_rho_inv n).toPerm _
  set γ := (f1_gam_inv n).toPerm _
  have hFt : (Fm n).transpose = (M'.submatrix ρ id).submatrix id γ := by
    refine Matrix.ext fun c r => ?_
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id, hM', Matrix.reindex_apply,
      finCongr_symm, finCongr_apply, ρ, γ, Function.Involutive.coe_toPerm]
    exact f1_ent n hn hT c r
  have hdet : (Fm n).det = (Equiv.Perm.sign γ : MvPolynomial ℕ ℤ) * ((Equiv.Perm.sign ρ) * M'.det) := by
    rw [← Matrix.det_transpose, hFt, Matrix.det_permute', Matrix.det_permute]
  refine ⟨(Equiv.Perm.sign ρ : ℤ) * (Equiv.Perm.sign γ : ℤ), ?_, ?_⟩
  · rw [show (Equiv.Perm.sign ρ : ℤ) * (Equiv.Perm.sign γ : ℤ) * ((Equiv.Perm.sign ρ : ℤ) * (Equiv.Perm.sign γ : ℤ))
        = ((Equiv.Perm.sign ρ : ℤ) * (Equiv.Perm.sign ρ : ℤ)) * ((Equiv.Perm.sign γ : ℤ) * (Equiv.Perm.sign γ : ℤ)) by ring,
      Int.units_coe_mul_self, Int.units_coe_mul_self, one_mul]
  · rw [hdet]
    have ha : ((Equiv.Perm.sign ρ : ℤ) : MvPolynomial ℕ ℤ) * ((Equiv.Perm.sign ρ : ℤ) : MvPolynomial ℕ ℤ) = 1 := by
      rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
    have hb : ((Equiv.Perm.sign γ : ℤ) : MvPolynomial ℕ ℤ) * ((Equiv.Perm.sign γ : ℤ) : MvPolynomial ℕ ℤ) = 1 := by
      rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
    simp only [Int.cast_mul, show ∀ x : ℤ, C x = (x : MvPolynomial ℕ ℤ) from fun x => by simp]
    linear_combination (-M'.det) * ha + (-((Equiv.Perm.sign ρ : ℤ) * (Equiv.Perm.sign ρ : ℤ) * M'.det : MvPolynomial ℕ ℤ)) * hb

def monomialCount_eq (n : ℕ) (hn : 1 ≤ n) : monomialCount n = (Fm n).det.support.card := by
  obtain ⟨ε, hε, h⟩ := f1_det_sd n hn
  have hε0 : ε ≠ 0 := by rintro rfl; simp at hε
  unfold monomialCount
  rw [h]
  apply congrArg Finset.card
  ext b
  simp only [mem_support_iff, coeff_C_mul, ne_eq, mul_eq_zero, hε0, false_or]

end OMA.Aux512386

namespace OMA.Aux512386
open OMA.S_mo_512386 MvPolynomial

-- F2: digit lemmas

def f2_dig_sub (B x i t : ℕ) (hB : 2 ≤ B) (h : 1 ≤ x / B ^ i % B) :
    (x - B ^ i) / B ^ t % B = x / B ^ t % B - (if t = i then 1 else 0) := by
  have hP : 0 < B ^ i := by positivity
  have hx : B ^ i ≤ x := by
    by_contra hc
    push Not at hc
    rw [Nat.div_eq_of_lt hc] at h
    simp at h
  have hq1 : (x - B ^ i) / B ^ i = x / B ^ i - 1 := by
    have := Nat.sub_mul_div x (B ^ i) 1
    simpa using this
  set q := x / B ^ i with hq
  have hqd := Nat.div_add_mod q B
  have hu : q % B < B := Nat.mod_lt _ (by lia)
  have hqq : q - 1 = B * (q / B) + (q % B - 1) := by lia
  rcases lt_trichotomy t i with hti | rfl | hti
  · rw [if_neg hti.ne]
    have hBt : B ^ i = B ^ t * B ^ (i - t) := by rw [← pow_add]; congr 1; lia
    have h1 : (x - B ^ i) / B ^ t = x / B ^ t - B ^ (i - t) := by
      rw [hBt]
      exact Nat.sub_mul_div x (B ^ t) (B ^ (i - t))
    have hBt2 : B ^ (i - t) = B * B ^ (i - t - 1) := by rw [← pow_succ']; congr 1; lia
    have hy : B ^ (i - t) ≤ x / B ^ t := by
      rw [Nat.le_div_iff_mul_le (by positivity), mul_comm, ← hBt]; exact hx
    rw [h1, hBt2, Nat.sub_mul_mod (by rw [← hBt2]; exact hy)]
    simp
  · rw [if_pos rfl, hq1]
    rw [hqq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by lia)]
  · rw [if_neg hti.ne', Nat.sub_zero]
    have hBt : B ^ t = B ^ i * (B * B ^ (t - i - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; lia
    have L : ∀ y, y / (B ^ i * (B * B ^ (t - i - 1))) = y / B ^ i / B / B ^ (t - i - 1) := by
      intro y; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    have e1 : (q - 1) / B = q / B := by
      rw [hqq, Nat.mul_add_div (by lia : 0 < B), Nat.div_eq_of_lt (show q % B - 1 < B by lia)]
      simp only [add_zero]
    rw [hBt, L, L, hq1, ← hq, e1]

def f2_testBit_sub (S r t : ℕ) (h : S.testBit r = true) :
    (S - 2 ^ r).testBit t = (S.testBit t && decide (t ≠ r)) := by
  rw [Nat.testBit_eq_decide_div_mod_eq] at h
  have h' : 1 ≤ S / 2 ^ r % 2 := by simp at h; lia
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    f2_dig_sub 2 S r t le_rfl h']
  by_cases ht : t = r
  · subst ht; have := Nat.mod_lt (S / 2 ^ t) (show 0 < 2 by norm_num); simp; lia
  · have := Nat.mod_lt (S / 2 ^ t) (show 0 < 2 by norm_num)
    simp [ht]

def f2_testBit_U (N r t : ℕ) (hr : r < N) :
    (2 ^ N - 2 ^ (r + 1)).testBit t = decide (r < t ∧ t < N) := by
  have e : 2 ^ N - 2 ^ (r + 1) = 2 ^ (r + 1) * (2 ^ (N - r - 1) - 1) + 0 := by
    have : 2 ^ N = 2 ^ (r + 1) * 2 ^ (N - r - 1) := by rw [← pow_add]; congr 1; lia
    rw [this, Nat.mul_sub, mul_one, add_zero]
  rw [e, Nat.testBit_two_pow_mul_add _ (by positivity)]
  split_ifs with h1
  · rw [Nat.zero_testBit]; symm; apply decide_eq_false; lia
  · rw [Nat.testBit_two_pow_sub_one]; apply decide_eq_decide.mpr; lia

-- par0

def f2_foldr_add (c : ℕ) (l : List ℕ) :
    l.foldr (fun j s => 2 ^ j + s) c = l.foldr (fun j s => 2 ^ j + s) 0 + c := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.foldr_cons]; rw [ih]; ring

def f2_pp (m : ℕ) : ℕ := ((List.range m).filter (fun j => j % 2 == 1)).foldr (fun j s => 2 ^ j + s) 0

def f2_pp_succ (m : ℕ) : f2_pp (m + 1) = f2_pp m + (if m % 2 = 1 then 2 ^ m else 0) := by
  unfold f2_pp
  rw [List.range_succ, List.filter_append, List.foldr_append]
  by_cases h : m % 2 = 1
  · rw [if_pos h]; simp [h, f2_foldr_add (2 ^ m)]
  · rw [if_neg h]; simp [h]

def f2_pp_lt (m : ℕ) : f2_pp m < 2 ^ m := by
  induction m with
  | zero => simp [f2_pp]
  | succ m ih => rw [f2_pp_succ, pow_succ]; split_ifs <;> lia

def f2_pp_testBit (m t : ℕ) : (f2_pp m).testBit t = decide (t < m ∧ t % 2 = 1) := by
  induction m generalizing t with
  | zero => simp [f2_pp]
  | succ m ih =>
    rw [f2_pp_succ]
    split_ifs with h
    · rw [show f2_pp m + 2 ^ m = 2 ^ m * 1 + f2_pp m by ring,
        Nat.testBit_two_pow_mul_add _ (f2_pp_lt m)]
      split_ifs with h2
      · rw [ih]; apply decide_eq_decide.mpr; lia
      · rw [show (1:ℕ) = 2 ^ 0 by rfl, Nat.testBit_two_pow]; apply decide_eq_decide.mpr; lia
    · rw [add_zero]
      by_cases htm : t < m
      · rw [ih]; apply decide_eq_decide.mpr; lia
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (f2_pp_lt m) (Nat.pow_le_pow_right (by norm_num) (by lia)))]
        symm; apply decide_eq_false; lia

def f2_par0 (n t : ℕ) : (par0 n).testBit t = decide (t < NN n ∧ t % 2 = 1) := by
  have : par0 n = f2_pp (NN n) := rfl
  rw [this, f2_pp_testBit]

-- izero, total

def f2_izero (c : ℤ) : izero c = true ↔ c = 0 := by
  cases c with
  | ofNat k => simp [izero, Nat.beq_eq]
  | negSucc k => simp [izero]

def f2_total (T : Tab) : total T = (T.map (fun x => x.2.2)).sum := by
  induction T with
  | nil => rfl
  | cons x T ih => show Int.add x.2.2 (total T) = _; rw [ih]; simp

end OMA.Aux512386

namespace OMA.Aux512386
open OMA.S_mo_512386 MvPolynomial

-- F2: Laplace on filtered column lists

def f2_lap_cons {R : Type*} [CommRing R] (B : ℕ → ℕ → R) (r : ℕ) (rs cols : List ℕ) :
    lap B (r :: rs) cols = ∑ p ∈ Finset.range cols.length,
      (-1) ^ p * B r (cols.getD p 0) * lap B rs (cols.eraseIdx p) := by
  rw [lap, ← Fin.sum_univ_eq_sum_range (fun p => (-1) ^ p * B r (cols.getD p 0) * lap B rs (cols.eraseIdx p))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [List.getD_eq_getElem _ _ p.isLt]
  rfl

def f2_filt_sum {R : Type*} [AddCommMonoid R] (P : ℕ → Bool) (N : ℕ) (g : ℕ → ℕ → List ℕ → R) :
    ∑ p ∈ Finset.range ((List.range N).filter P).length,
      g p (((List.range N).filter P).getD p 0) (((List.range N).filter P).eraseIdx p)
    = ∑ j ∈ Finset.range N, if P j then
        g ((List.range j).filter P).length j ((List.range N).filter (fun i => P i && i != j)) else 0 := by
  induction N generalizing g with
  | zero => simp
  | succ N ih =>
    have hfj : ∀ j, j < N → (List.range (N + 1)).filter (fun i => P i && i != j)
        = (List.range N).filter (fun i => P i && i != j) ++ (if P N then [N] else []) := by
      intro j hj
      rw [List.range_succ, List.filter_append]
      congr 1
      cases h : P N <;> simp [h] <;> lia
    have hfN : (List.range (N + 1)).filter (fun i => P i && i != N) = (List.range N).filter P := by
      have h0 : [N].filter (fun i => P i && i != N) = [] := by simp
      rw [List.range_succ, List.filter_append, h0, List.append_nil]
      refine List.filter_congr fun i hi => ?_
      have : i ≠ N := by simp at hi; lia
      simp [this]
    have hR : (∑ j ∈ Finset.range (N + 1), if P j then g ((List.range j).filter P).length j
          ((List.range (N + 1)).filter (fun i => P i && i != j)) else 0)
        = (∑ j ∈ Finset.range N, if P j then g ((List.range j).filter P).length j
          ((List.range N).filter (fun i => P i && i != j) ++ (if P N then [N] else [])) else 0)
          + (if P N then g ((List.range N).filter P).length N ((List.range N).filter P) else 0) := by
      rw [Finset.sum_range_succ, hfN]
      congr 1
      exact Finset.sum_congr rfl (fun j hj => by rw [hfj j (Finset.mem_range.mp hj)])
    rw [hR]
    cases hPN : P N
    · have e : (List.range (N + 1)).filter P = (List.range N).filter P := by
        rw [List.range_succ, List.filter_append]; simp [hPN]
      rw [e, ih g]
      simp
    · set l := (List.range N).filter P with hl
      have e : (List.range (N + 1)).filter P = l ++ [N] := by
        rw [List.range_succ, List.filter_append]; simp [hPN, hl]
      rw [e, List.length_append, List.length_singleton, Finset.sum_range_succ]
      have h1 : ∑ p ∈ Finset.range l.length, g p ((l ++ [N]).getD p 0) ((l ++ [N]).eraseIdx p)
          = ∑ p ∈ Finset.range l.length, (fun p j L => g p j (L ++ [N])) p (l.getD p 0) (l.eraseIdx p) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' := Finset.mem_range.mp hp
        simp only
        rw [List.getD_append _ _ _ _ hp', List.eraseIdx_append_of_lt_length hp']
      rw [h1, ih (fun p j L => g p j (L ++ [N]))]
      simp only [if_true]
      congr 1
      have h2 : (l ++ [N]).getD l.length 0 = N := by simp
      have h3 : (l ++ [N]).eraseIdx l.length = l := by
        rw [List.eraseIdx_append_of_length_le le_rfl]; simp
      rw [h2, h3]

end OMA.Aux512386

namespace OMA.Aux512386
open OMA.S_mo_512386 MvPolynomial

-- F2: table sums

noncomputable def f2_W (G : ℕ → MvPolynomial ℕ ℤ) (T : Tab) : MvPolynomial ℕ ℤ :=
  (T.map fun x => C x.2.2 * G x.1).sum

def f2_W_cons (G : ℕ → MvPolynomial ℕ ℤ) (x : ℕ × ℕ × ℤ) (T : Tab) :
    f2_W G (x :: T) = C x.2.2 * G x.1 + f2_W G T := by simp [f2_W]

def f2_W_nil (G : ℕ → MvPolynomial ℕ ℤ) : f2_W G [] = 0 := by simp [f2_W]

def f2_W_append (G : ℕ → MvPolynomial ℕ ℤ) (p q : Tab) :
    f2_W G (p ++ q) = f2_W G p + f2_W G q := by simp [f2_W]

/-- key/par preservation predicate -/
def f2_from (y : ℕ × ℕ × ℤ) (T : Tab) : Prop := ∃ x ∈ T, x.1 = y.1 ∧ x.2.1 = y.2.1

def f2_merge (G : ℕ → MvPolynomial ℕ ℤ) (p : Tab) : ∀ q : Tab,
    f2_W G (merge p q) = f2_W G p + f2_W G q ∧ ∀ y ∈ merge p q, f2_from y (p ++ q) := by
  induction p with
  | nil => intro q; refine ⟨by simp [merge, f2_W_nil], fun y hy => ⟨y, by simpa [merge] using hy, rfl, rfl⟩⟩
  | cons a p' ih =>
    intro q
    show f2_W G (mergeGo a p' (merge p') q) = _ ∧ ∀ y ∈ mergeGo a p' (merge p') q, _
    induction q with
    | nil =>
      refine ⟨by simp [mergeGo, f2_W_nil], fun y hy => ⟨y, by simpa [mergeGo] using hy, rfl, rfl⟩⟩
    | cons b q' ihq =>
      show f2_W G (cond (Nat.blt b.1 a.1) (b :: mergeGo a p' (merge p') q')
        (cond (Nat.beq b.1 a.1)
          (cond (izero (Int.add a.2.2 b.2.2)) (merge p' q') ((a.1, a.2.1, Int.add a.2.2 b.2.2) :: merge p' q'))
          (a :: merge p' (b :: q')))) = _ ∧ ∀ y ∈ (cond (Nat.blt b.1 a.1) (b :: mergeGo a p' (merge p') q')
        (cond (Nat.beq b.1 a.1)
          (cond (izero (Int.add a.2.2 b.2.2)) (merge p' q') ((a.1, a.2.1, Int.add a.2.2 b.2.2) :: merge p' q'))
          (a :: merge p' (b :: q')))), _
      cases h1 : Nat.blt b.1 a.1
      · cases h2 : Nat.beq b.1 a.1
        · simp only [cond_false]
          obtain ⟨hW, hm⟩ := ih (b :: q')
          refine ⟨?_, ?_⟩
          · simp only [f2_W_cons, hW]; ring
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · exact ⟨y, by simp, rfl, rfl⟩
            · obtain ⟨x, hx, e1, e2⟩ := hm y hy
              exact ⟨x, by simp at hx ⊢; tauto, e1, e2⟩
        · have hab : b.1 = a.1 := Nat.beq_eq.mp h2
          obtain ⟨hW, hm⟩ := ih q'
          simp only [cond_true, cond_false]
          have hm' : ∀ y ∈ merge p' q', f2_from y (a :: p' ++ b :: q') := by
            intro y hy
            obtain ⟨x, hx, e1, e2⟩ := hm y hy
            exact ⟨x, by simp at hx ⊢; tauto, e1, e2⟩
          cases h3 : izero (Int.add a.2.2 b.2.2)
          · simp only [cond_false]
            refine ⟨?_, ?_⟩
            · simp only [f2_W_cons, hW, hab]
              show C (a.2.2 + b.2.2) * G a.1 + _ = _
              rw [map_add]; ring
            · intro y hy
              rcases List.mem_cons.mp hy with rfl | hy
              · exact ⟨a, by simp, rfl, rfl⟩
              · exact hm' y hy
          · simp only [cond_true, cond_false]
            have h0 : a.2.2 + b.2.2 = 0 := (f2_izero _).mp h3
            refine ⟨?_, hm'⟩
            simp only [f2_W_cons, hW, hab]
            have : (C b.2.2 : MvPolynomial ℕ ℤ) = - C a.2.2 := by rw [← map_neg]; congr 1; lia
            rw [this]; ring
      · simp only [cond_true]
        obtain ⟨hW, hm⟩ := ihq
        refine ⟨?_, ?_⟩
        · simp only [f2_W_cons, hW]; ring
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨y, by simp, rfl, rfl⟩
          · obtain ⟨x, hx, e1, e2⟩ := hm y hy
            exact ⟨x, by simp at hx ⊢; tauto, e1, e2⟩

def f2_mergeAll (G : ℕ → MvPolynomial ℕ ℤ) (L : List Tab) :
    f2_W G (mergeAll L) = (L.map (f2_W G)).sum ∧ ∀ y ∈ mergeAll L, ∃ t ∈ L, f2_from y t := by
  induction L with
  | nil => exact ⟨by simp [mergeAll, f2_W_nil], fun y hy => by simp [mergeAll] at hy⟩
  | cons t L ih =>
    show f2_W G (merge t (mergeAll L)) = _ ∧ ∀ y ∈ merge t (mergeAll L), _
    obtain ⟨hW, hm⟩ := f2_merge G t (mergeAll L)
    refine ⟨by rw [hW, ih.1]; simp, fun y hy => ?_⟩
    obtain ⟨x, hx, e1, e2⟩ := hm y hy
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨t, by simp, x, hx, e1, e2⟩
    · obtain ⟨t', ht', x', hx', e1', e2'⟩ := ih.2 x hx
      exact ⟨t', by simp [ht'], x', hx', e1'.trans e1, e2'.trans e2⟩

/-- the stream output of one entry on one table element -/
noncomputable def f2_so (e : Ent) (x : ℕ × ℕ × ℤ) : Option (ℕ × ℕ × ℤ) :=
  cond (Nat.beq (Nat.land (Nat.shiftRight x.1 e.1) 1) 0) none
    (cond (e.2.2.1 || !Nat.beq (Nat.land (Nat.shiftRight x.1 e.2.1) 15) 0)
      (some (Nat.sub x.1 e.2.2.2.1, Nat.xor x.2.1 e.2.2.2.2.1,
        cond (Nat.beq (Nat.land (Nat.shiftRight x.2.1 e.1) 1) 0) (Int.mul e.2.2.2.2.2 x.2.2)
          (Int.neg (Int.mul e.2.2.2.2.2 x.2.2)))) none)

def f2_stream (e : Ent) (T : Tab) : stream e T = T.filterMap (f2_so e) := by
  induction T with
  | nil => rfl
  | cons x T ih =>
    show cond _ (stream e T) (cond _ (_ :: stream e T) (stream e T)) = _
    rw [List.filterMap_cons, ih]
    unfold f2_so
    cases Nat.beq (Nat.land (Nat.shiftRight x.1 e.1) 1) 0 <;>
      cases (e.2.2.1 || !Nat.beq (Nat.land (Nat.shiftRight x.1 e.2.1) 15) 0) <;> rfl

def f2_stepRow (es : List Ent) (T : Tab) : stepRow es T = mergeAll (es.map (fun e => stream e T)) := by
  unfold stepRow
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih => rw [List.map_cons, ← ih]

def f2_W_filterMap (G : ℕ → MvPolynomial ℕ ℤ) {α : Type*} (f : α → Option (ℕ × ℕ × ℤ)) (l : List α) :
    f2_W G (l.filterMap f) = (l.map fun x => match f x with
      | none => 0
      | some y => C y.2.2 * G y.1).sum := by
  induction l with
  | nil => simp [f2_W]
  | cons x l ih =>
    rw [List.filterMap_cons, List.map_cons, List.sum_cons]
    cases h : f x with
    | none => simpa using ih
    | some y => rw [f2_W_cons, ih]

def f2_sum_filterMap {α β : Type*} (f : α → Option β) (H : β → MvPolynomial ℕ ℤ) (l : List α) :
    ((l.filterMap f).map H).sum = (l.map fun x => match f x with
      | none => 0
      | some y => H y).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.filterMap_cons, List.map_cons, List.sum_cons]
    cases h : f x with
    | none => simpa using ih
    | some y => simp [ih]

end OMA.Aux512386

namespace OMA.Aux512386
open OMA.S_mo_512386 MvPolynomial

-- F2: semantics

noncomputable def f2_dg (n b : ℕ) : ℕ →₀ ℕ := ∑ i ∈ Finset.range (n + 1), Finsupp.single i (b / 16 ^ i % 16)

def f2_bits (N S : ℕ) : List ℕ := (List.range N).filter (fun j => S.testBit j)

def f2_rk (S t : ℕ) : ℕ := ((List.range t).filter (fun j => S.testBit j)).length

noncomputable def f2_G (n : ℕ) (ta : ℕ →₀ ℕ) (rs : List ℕ) (key : ℕ) : MvPolynomial ℕ ℤ :=
  monomial (ta - f2_dg n (key / 2 ^ NN n)) 1 * lap (A n) rs (f2_bits (NN n) (key % 2 ^ NN n))

def f2_cnc (n : ℕ) (rs : List ℕ) : ℕ := (rs.filter (fun k => decide (NN n - 1 - k ≠ 0))).length

def f2_wf (n : ℕ) (ta : ℕ →₀ ℕ) (rs : List ℕ) (x : ℕ × ℕ × ℤ) : Prop :=
  f2_dg n (x.1 / 2 ^ NN n) ≤ ta ∧
  (∑ i ∈ Finset.range (n + 1), f2_dg n (x.1 / 2 ^ NN n) i) = f2_cnc n rs ∧
  ∀ t < NN n, x.2.1.testBit t = decide (f2_rk (x.1 % 2 ^ NN n) t % 2 = 1)

def f2_fr (n c r : ℕ) : Option Ent :=
  if c < rsN n r then none else
  if ewN n r c = 0 then none else
  some (r, NN n + 4 * (c - rsN n r), decide (c = 0),
    2 ^ r + (if c = 0 then 0 else 16 ^ (c - rsN n r) * 2 ^ NN n), 2 ^ NN n - 2 ^ (r + 1), ewN n r c)

def f2_mkRow (n c : ℕ) : mkRow n c = (List.range (NN n)).filterMap (f2_fr n c) := rfl

def f2_fs_apply (L : ℕ) (g : ℕ → ℕ) (j : ℕ) :
    (∑ i ∈ Finset.range L, Finsupp.single i (g i)) j = if j < L then g j else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  simp

def f2_dg_apply (n b j : ℕ) : f2_dg n b j = if j < n + 1 then b / 16 ^ j % 16 else 0 :=
  f2_fs_apply _ _ _

def f2_A (n k r : ℕ) (hk : k < NN n) (hr : r < NN n) :
    A n k r = monomial (if NN n - 1 - k = 0 then 0 else Finsupp.single (NN n - 1 - k - rsN n r) 1)
      (ewN n r (NN n - 1 - k)) := by
  unfold A
  rw [dif_pos ⟨hk, hr⟩]
  rfl

def f2_shift_bit (key r : ℕ) :
    Nat.beq (Nat.land (Nat.shiftRight key r) 1) 0 = !key.testBit r := by
  have e : Nat.land (Nat.shiftRight key r) 1 = key / 2 ^ r % 2 := by
    show (key >>> r) &&& 1 = _
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rw [e, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (key / 2 ^ r) with h | h <;> rw [h] <;> rfl

def f2_shift_dig (key N i : ℕ) :
    Nat.land (Nat.shiftRight key (N + 4 * i)) 15 = key / 2 ^ N / 16 ^ i % 16 := by
  show (key >>> (N + 4 * i)) &&& (2 ^ 4 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul,
    pow_mul]
  rfl

def f2_key_sub (key N r D : ℕ) (hS : (key % 2 ^ N).testBit r = true) (hr : r < N)
    (hD : D ≤ key / 2 ^ N) :
    (key - (2 ^ r + D * 2 ^ N)) % 2 ^ N = key % 2 ^ N - 2 ^ r ∧
    (key - (2 ^ r + D * 2 ^ N)) / 2 ^ N = key / 2 ^ N - D := by
  have hP : 0 < 2 ^ N := by positivity
  have hSlt : key % 2 ^ N < 2 ^ N := Nat.mod_lt _ hP
  have hSge : 2 ^ r ≤ key % 2 ^ N := by
    by_contra h
    push Not at h
    rw [Nat.testBit_lt_two_pow h] at hS
    exact absurd hS (by simp)
  have hk := Nat.div_add_mod key (2 ^ N)
  have hQ : 2 ^ N * D ≤ 2 ^ N * (key / 2 ^ N) := Nat.mul_le_mul_left _ hD
  have e : key - (2 ^ r + D * 2 ^ N) = 2 ^ N * (key / 2 ^ N - D) + (key % 2 ^ N - 2 ^ r) := by
    have h1 : 2 ^ N * (key / 2 ^ N - D) = 2 ^ N * (key / 2 ^ N) - 2 ^ N * D := Nat.mul_sub _ _ _
    have h2 : D * 2 ^ N = 2 ^ N * D := mul_comm _ _
    lia
  rw [e]
  constructor
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hSlt)]
  · rw [Nat.mul_add_div hP, Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hSlt), add_zero]

def f2_rk_succ (S t : ℕ) : f2_rk S (t + 1) = f2_rk S t + (if S.testBit t then 1 else 0) := by
  unfold f2_rk
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : S.testBit t <;> simp [h]

def f2_rk_sub (S r : ℕ) (hS : S.testBit r = true) (t : ℕ) :
    f2_rk (S - 2 ^ r) t + (if r < t then 1 else 0) = f2_rk S t := by
  induction t with
  | zero => simp [f2_rk]
  | succ t ih =>
    rw [f2_rk_succ, f2_rk_succ, f2_testBit_sub S r t hS]
    by_cases htr : t = r
    · subst htr
      simp [hS] at ih ⊢
      lia
    · by_cases hrt : r < t
      · have : r < t + 1 := by lia
        simp [hrt, this, htr] at ih ⊢
        lia
      · have : ¬ r < t + 1 := by lia
        simp [hrt, this, htr] at ih ⊢
        lia

def f2_bits_sub (N S r : ℕ) (hS : S.testBit r = true) :
    (List.range N).filter (fun i => S.testBit i && i != r) = f2_bits N (S - 2 ^ r) := by
  unfold f2_bits
  refine List.filter_congr fun i _ => ?_
  rw [f2_testBit_sub S r i hS]
  by_cases h : i = r <;> simp [h]

def f2_ew_le (n r c : ℕ) (h1 : ¬ c < rsN n r) (h2 : ewN n r c ≠ 0) : c - rsN n r ≤ n := by
  unfold ewN at h2
  rw [if_neg h1] at h2
  split_ifs at h2 with h3 h4
  · exact h4
  · simp at h2
  · have : n - (c - rsN n r) ≠ 0 := by exact_mod_cast h2
    lia

end OMA.Aux512386

namespace OMA.Aux512386
open OMA.S_mo_512386 MvPolynomial

-- F2: core step

def f2_par_upd (N S r par t : ℕ) (hS : S.testBit r = true) (hr : r < N) (ht : t < N)
    (hpar : par.testBit t = decide (f2_rk S t % 2 = 1)) :
    (Nat.xor par (2 ^ N - 2 ^ (r + 1))).testBit t = decide (f2_rk (S - 2 ^ r) t % 2 = 1) := by
  show (par ^^^ (2 ^ N - 2 ^ (r + 1))).testBit t = _
  rw [Nat.testBit_xor, f2_testBit_U N r t hr, hpar]
  have := f2_rk_sub S r hS t
  by_cases hrt : r < t
  · simp only [hrt, ht, and_self, decide_true, if_true] at this ⊢
    rcases Nat.mod_two_eq_zero_or_one (f2_rk S t) with h | h <;> simp [h] <;> lia
  · simp only [hrt, false_and, decide_false, if_false, add_zero, Bool.xor_false] at this ⊢
    rw [this]

def f2_dg_sub (n b i : ℕ) (hi : i ≤ n) (hz : 1 ≤ b / 16 ^ i % 16) (j : ℕ) :
    f2_dg n (b - 16 ^ i) j = f2_dg n b j - (if j = i then 1 else 0) := by
  rw [f2_dg_apply, f2_dg_apply]
  split_ifs with h1 h2 h2
  · subst h2; rw [f2_dig_sub 16 b j j (by norm_num) hz, if_pos rfl]
  · rw [f2_dig_sub 16 b i j (by norm_num) hz, if_neg h2]
  · lia
  · rfl

def f2_sign (R : ℕ) (w v : ℤ) :
    (C (cond (!decide (R % 2 = 1)) (Int.mul w v) (Int.neg (Int.mul w v))) : MvPolynomial ℕ ℤ)
      = (-1) ^ R * C w * C v := by
  show (C (cond (!decide (R % 2 = 1)) (w * v) (-(w * v))) : MvPolynomial ℕ ℤ) = _
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one R with h | h
  · rw [h]; simp [map_mul]
  · rw [h]; simp [map_mul, map_neg]

def f2_core (n : ℕ) (ta : ℕ →₀ ℕ) (k : ℕ) (hk : k < NN n) (rs : List ℕ) (key par : ℕ) (v : ℤ)
    (hx : f2_wf n ta (k :: rs) (key, par, v)) (r : ℕ) (hr : r < NN n) :
    (∀ m ≤ ta, coeff m (C v * monomial (ta - f2_dg n (key / 2 ^ NN n)) 1 *
      (if (key % 2 ^ NN n).testBit r then (-1) ^ (f2_rk (key % 2 ^ NN n) r) * A n k r *
        lap (A n) rs (f2_bits (NN n) (key % 2 ^ NN n - 2 ^ r)) else 0))
      = coeff m (match f2_fr n (NN n - 1 - k) r with
        | none => 0
        | some e => match f2_so e (key, par, v) with
          | none => 0
          | some y => C y.2.2 * f2_G n ta rs y.1)) ∧
    (∀ e y, f2_fr n (NN n - 1 - k) r = some e → f2_so e (key, par, v) = some y → f2_wf n ta rs y) := by
  obtain ⟨hdle, hdeg, hpar⟩ := hx
  dsimp only at hdle hdeg hpar
  have hkey : key.testBit r = (key % 2 ^ NN n).testBit r := by
    rw [Nat.testBit_mod_two_pow]; simp [hr]
  have hA := f2_A n k r hk hr
  unfold f2_fr
  by_cases h1 : NN n - 1 - k < rsN n r
  · have h0 : ewN n r (NN n - 1 - k) = 0 := by unfold ewN; rw [if_pos h1]
    rw [h0, monomial_zero] at hA
    rw [if_pos h1]
    refine ⟨fun m _ => by simp [hA], fun e y he => by simp at he⟩
  rw [if_neg h1]
  by_cases h2 : ewN n r (NN n - 1 - k) = 0
  · rw [h2, monomial_zero] at hA
    rw [if_pos h2]
    refine ⟨fun m _ => by simp [hA], fun e y he => by simp at he⟩
  rw [if_neg h2]
  have hin := f2_ew_le n r _ h1 h2
  have hpr := hpar r hr
  -- the stream output of this entry
  have hso : f2_so (r, NN n + 4 * (NN n - 1 - k - rsN n r), decide (NN n - 1 - k = 0),
      2 ^ r + (if NN n - 1 - k = 0 then 0 else 16 ^ (NN n - 1 - k - rsN n r) * 2 ^ NN n),
      2 ^ NN n - 2 ^ (r + 1), ewN n r (NN n - 1 - k)) (key, par, v) =
      if (key % 2 ^ NN n).testBit r = true ∧
          (NN n - 1 - k = 0 ∨ key / 2 ^ NN n / 16 ^ (NN n - 1 - k - rsN n r) % 16 ≠ 0) then
        some (key - (2 ^ r + (if NN n - 1 - k = 0 then 0 else 16 ^ (NN n - 1 - k - rsN n r)) * 2 ^ NN n),
          Nat.xor par (2 ^ NN n - 2 ^ (r + 1)),
          cond (!decide (f2_rk (key % 2 ^ NN n) r % 2 = 1))
            (Int.mul (ewN n r (NN n - 1 - k)) v) (Int.neg (Int.mul (ewN n r (NN n - 1 - k)) v)))
      else none := by
    unfold f2_so
    dsimp only
    rw [f2_shift_bit, f2_shift_dig, f2_shift_bit par, hpr, hkey]
    have hD : 2 ^ r + (if NN n - 1 - k = 0 then 0 else 16 ^ (NN n - 1 - k - rsN n r) * 2 ^ NN n)
        = 2 ^ r + (if NN n - 1 - k = 0 then 0 else 16 ^ (NN n - 1 - k - rsN n r)) * 2 ^ NN n := by
      split_ifs <;> simp
    rw [hD]
    by_cases hS : (key % 2 ^ NN n).testBit r = true
    · by_cases hc0 : NN n - 1 - k = 0
      · simp [hS, hc0]
      · by_cases hz : key / 2 ^ NN n / 16 ^ (NN n - 1 - k - rsN n r) % 16 = 0
        · simp [hS, hc0, hz]
        · have hb : Nat.beq (key / 2 ^ NN n / 16 ^ (NN n - 1 - k - rsN n r) % 16) 0 = false := by
            cases h : Nat.beq (key / 2 ^ NN n / 16 ^ (NN n - 1 - k - rsN n r) % 16) 0
            · rfl
            · exact absurd (Nat.beq_eq.mp h) hz
          simp [hS, hc0, hz]
          rw [hb]
          rfl
    · rw [Bool.not_eq_true] at hS
      rw [hS]
      simp
  refine ⟨fun m hm => ?_, fun e y he hy => ?_⟩
  · dsimp only
    rw [hso]
    by_cases hS : (key % 2 ^ NN n).testBit r = true
    swap
    · simp [hS]
    rw [if_pos hS, hA]
    by_cases hc0 : NN n - 1 - k = 0
    · have hcond : (key % 2 ^ NN n).testBit r = true ∧
          (NN n - 1 - k = 0 ∨ key / 2 ^ NN n / 16 ^ (NN n - 1 - k - rsN n r) % 16 ≠ 0) := ⟨hS, Or.inl hc0⟩
      rw [if_pos hcond]
      simp only [if_pos hc0, zero_mul, add_zero]
      obtain ⟨e1, e2⟩ := f2_key_sub key (NN n) r 0 hS hr (Nat.zero_le _)
      rw [zero_mul, add_zero] at e1 e2
      unfold f2_G
      rw [e1, e2, Nat.sub_zero, f2_sign, ← C_apply]
      congr 1
      ring
    · simp only [if_neg hc0] at hA ⊢
      have hz1 : 1 ≤ (key / 2 ^ NN n) / 16 ^ (NN n - 1 - k - rsN n r) % 16 ∨
          (key / 2 ^ NN n) / 16 ^ (NN n - 1 - k - rsN n r) % 16 = 0 := by lia
      have hdi : f2_dg n (key / 2 ^ NN n) (NN n - 1 - k - rsN n r)
          = (key / 2 ^ NN n) / 16 ^ (NN n - 1 - k - rsN n r) % 16 := by
        rw [f2_dg_apply, if_pos (by lia)]
      have hmono : (monomial (ta - f2_dg n (key / 2 ^ NN n)) (1 : ℤ)) *
          monomial (Finsupp.single (NN n - 1 - k - rsN n r) 1) (ewN n r (NN n - 1 - k))
          = monomial (ta - f2_dg n (key / 2 ^ NN n) + Finsupp.single (NN n - 1 - k - rsN n r) 1) 1 *
            C (ewN n r (NN n - 1 - k)) := by
        rw [monomial_mul, one_mul, mul_comm, C_mul_monomial, mul_one]
      rcases hz1 with hz | hz
      · have hcond : (key % 2 ^ NN n).testBit r = true ∧
          (NN n - 1 - k = 0 ∨ key / 2 ^ NN n / 16 ^ (NN n - 1 - k - rsN n r) % 16 ≠ 0) := ⟨hS, Or.inr (by lia)⟩
        rw [if_pos hcond]
        dsimp only
        have hb : 16 ^ (NN n - 1 - k - rsN n r) ≤ key / 2 ^ NN n := by
          by_contra hlt
          push Not at hlt
          rw [Nat.div_eq_of_lt hlt] at hz
          simp at hz
        obtain ⟨e1, e2⟩ := f2_key_sub key (NN n) r (16 ^ (NN n - 1 - k - rsN n r)) hS hr hb
        unfold f2_G
        rw [e1, e2, f2_sign]
        have hfs : ta - f2_dg n (key / 2 ^ NN n - 16 ^ (NN n - 1 - k - rsN n r))
            = ta - f2_dg n (key / 2 ^ NN n) + Finsupp.single (NN n - 1 - k - rsN n r) 1 := by
          ext j
          have hj := (Finsupp.le_def.mp hdle) j
          rw [Finsupp.add_apply, Finsupp.coe_tsub, Finsupp.coe_tsub, Pi.sub_apply, Pi.sub_apply,
            f2_dg_sub n _ _ hin hz j, Finsupp.single_apply]
          by_cases hji : NN n - 1 - k - rsN n r = j
          · subst hji; simp only [if_true]; rw [hdi] at hj ⊢; lia
          · rw [if_neg hji, if_neg (Ne.symm hji)]; lia
        rw [hfs]
        congr 1
        rw [show C v * monomial (ta - f2_dg n (key / 2 ^ NN n)) 1 *
            ((-1) ^ f2_rk (key % 2 ^ NN n) r * monomial (Finsupp.single (NN n - 1 - k - rsN n r) 1)
              (ewN n r (NN n - 1 - k)) * lap (A n) rs (f2_bits (NN n) (key % 2 ^ NN n - 2 ^ r)))
            = C v * (-1) ^ f2_rk (key % 2 ^ NN n) r * lap (A n) rs (f2_bits (NN n) (key % 2 ^ NN n - 2 ^ r)) *
              ((monomial (ta - f2_dg n (key / 2 ^ NN n)) (1 : ℤ)) *
                monomial (Finsupp.single (NN n - 1 - k - rsN n r) 1) (ewN n r (NN n - 1 - k))) by ring,
          hmono]
        ring
      · have hcond : ¬ ((key % 2 ^ NN n).testBit r = true ∧
          (NN n - 1 - k = 0 ∨ key / 2 ^ NN n / 16 ^ (NN n - 1 - k - rsN n r) % 16 ≠ 0)) := by
          rintro ⟨_, h | h⟩ <;> lia
        rw [if_neg hcond]
        dsimp only
        rw [show C v * monomial (ta - f2_dg n (key / 2 ^ NN n)) 1 *
            ((-1) ^ f2_rk (key % 2 ^ NN n) r * monomial (Finsupp.single (NN n - 1 - k - rsN n r) 1)
              (ewN n r (NN n - 1 - k)) * lap (A n) rs (f2_bits (NN n) (key % 2 ^ NN n - 2 ^ r)))
            = ((monomial (ta - f2_dg n (key / 2 ^ NN n)) (1 : ℤ)) *
                monomial (Finsupp.single (NN n - 1 - k - rsN n r) 1) (ewN n r (NN n - 1 - k))) *
              (C v * (-1) ^ f2_rk (key % 2 ^ NN n) r * lap (A n) rs (f2_bits (NN n) (key % 2 ^ NN n - 2 ^ r))) by ring,
          hmono, mul_assoc, coeff_monomial_mul', if_neg]
        · simp
        · intro hle
          have h3 := (Finsupp.le_def.mp hle) (NN n - 1 - k - rsN n r)
          have h4 := (Finsupp.le_def.mp hm) (NN n - 1 - k - rsN n r)
          rw [Finsupp.add_apply, Finsupp.coe_tsub, Pi.sub_apply, hdi, hz, Finsupp.single_eq_same] at h3
          lia
  · have he' := Option.some.inj he
    subst he'
    rw [hso] at hy
    by_cases hcond : (key % 2 ^ NN n).testBit r = true ∧
          (NN n - 1 - k = 0 ∨ key / 2 ^ NN n / 16 ^ (NN n - 1 - k - rsN n r) % 16 ≠ 0)
    swap
    · rw [if_neg hcond] at hy; exact absurd hy (by simp)
    rw [if_pos hcond] at hy
    obtain ⟨hS, hcz⟩ := hcond
    have hy' := (Option.some.inj hy).symm
    subst hy'
    unfold f2_wf
    dsimp only
    by_cases hc0 : NN n - 1 - k = 0
    · simp only [if_pos hc0, zero_mul, add_zero]
      obtain ⟨e1, e2⟩ := f2_key_sub key (NN n) r 0 hS hr (Nat.zero_le _)
      rw [zero_mul, add_zero] at e1 e2
      rw [e1, e2, Nat.sub_zero]
      refine ⟨hdle, ?_, fun t ht => f2_par_upd (NN n) _ r par t hS hr ht (hpar t ht)⟩
      rw [hdeg]
      unfold f2_cnc
      rw [List.filter_cons]
      simp [hc0]
    · simp only [if_neg hc0]
      have hz : 1 ≤ key / 2 ^ NN n / 16 ^ (NN n - 1 - k - rsN n r) % 16 := by
        have := hcz.resolve_left hc0; lia
      have hb : 16 ^ (NN n - 1 - k - rsN n r) ≤ key / 2 ^ NN n := by
        by_contra hlt
        push Not at hlt
        rw [Nat.div_eq_of_lt hlt] at hz
        simp at hz
      obtain ⟨e1, e2⟩ := f2_key_sub key (NN n) r (16 ^ (NN n - 1 - k - rsN n r)) hS hr hb
      rw [e1, e2]
      refine ⟨?_, ?_, fun t ht => f2_par_upd (NN n) _ r par t hS hr ht (hpar t ht)⟩
      · refine Finsupp.le_def.mpr fun j => ?_
        rw [f2_dg_sub n _ _ hin hz j]
        exact le_trans (Nat.sub_le _ _) (Finsupp.le_def.mp hdle j)
      · have hsum : ∀ j ∈ Finset.range (n + 1), f2_dg n (key / 2 ^ NN n) j
            = f2_dg n (key / 2 ^ NN n - 16 ^ (NN n - 1 - k - rsN n r)) j
              + (if NN n - 1 - k - rsN n r = j then 1 else 0) := by
          intro j _
          rw [f2_dg_sub n _ _ hin hz j]
          by_cases hji : NN n - 1 - k - rsN n r = j
          · subst hji
            simp only [if_true]
            have : 1 ≤ f2_dg n (key / 2 ^ NN n) (NN n - 1 - k - rsN n r) := by
              rw [f2_dg_apply, if_pos (by lia)]; exact hz
            lia
          · rw [if_neg (Ne.symm hji), if_neg hji]; simp
        rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib, Finset.sum_ite_eq,
          if_pos (Finset.mem_range.mpr (by lia))] at hdeg
        have hc : f2_cnc n (k :: rs) = f2_cnc n rs + 1 := by
          unfold f2_cnc
          rw [List.filter_cons]
          simp [hc0]
        lia

end OMA.Aux512386

namespace OMA.Aux512386
open OMA.S_mo_512386 MvPolynomial

-- F2: assembly of the DP invariant

def f2_lsum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

def f2_step_x (n : ℕ) (ta : ℕ →₀ ℕ) (k : ℕ) (hk : k < NN n) (rs : List ℕ) (x : ℕ × ℕ × ℤ)
    (hx : f2_wf n ta (k :: rs) x) (m : ℕ →₀ ℕ) (hm : m ≤ ta) :
    coeff m (C x.2.2 * f2_G n ta (k :: rs) x.1) =
    coeff m (∑ r ∈ Finset.range (NN n), match f2_fr n (NN n - 1 - k) r with
        | none => 0
        | some e => match f2_so e x with
          | none => 0
          | some y => C y.2.2 * f2_G n ta rs y.1) := by
  obtain ⟨key, par, v⟩ := x
  dsimp only
  have hL : C v * f2_G n ta (k :: rs) key = ∑ r ∈ Finset.range (NN n),
      C v * monomial (ta - f2_dg n (key / 2 ^ NN n)) 1 *
      (if (key % 2 ^ NN n).testBit r then (-1) ^ (f2_rk (key % 2 ^ NN n) r) * A n k r *
        lap (A n) rs (f2_bits (NN n) (key % 2 ^ NN n - 2 ^ r)) else 0) := by
    rw [← Finset.mul_sum]
    unfold f2_G
    rw [← mul_assoc, f2_lap_cons]
    congr 1
    unfold f2_bits
    rw [f2_filt_sum (fun j => (key % 2 ^ NN n).testBit j) (NN n)
      (fun p j L => (-1) ^ p * A n k j * lap (A n) rs L)]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hS : (key % 2 ^ NN n).testBit r = true
    · have hb := f2_bits_sub (NN n) _ r hS
      unfold f2_bits at hb
      rw [if_pos hS, if_pos hS, hb]
      rfl
    · rw [if_neg hS, if_neg hS]
  rw [hL, coeff_sum, coeff_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  exact (f2_core n ta k hk rs key par v hx r (Finset.mem_range.mp hr)).1 m hm

def f2_swap {α β : Type*} (H : α → β → MvPolynomial ℕ ℤ) (es : List α) (T : List β) :
    (es.map fun e => (T.map fun x => H e x).sum).sum
      = (T.map fun x => (es.map fun e => H e x).sum).sum := by
  induction T with
  | nil => simp
  | cons x T ih => simp only [List.map_cons, List.sum_cons, List.sum_map_add, ih]

def f2_coeff_lsum {β : Type*} (m : ℕ →₀ ℕ) (F H : β → MvPolynomial ℕ ℤ) (T : List β)
    (h : ∀ x ∈ T, coeff m (F x) = coeff m (H x)) :
    coeff m (T.map F).sum = coeff m (T.map H).sum := by
  induction T with
  | nil => simp
  | cons x T ih =>
    simp only [List.map_cons, List.sum_cons, coeff_add]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

def f2_wf_congr (n : ℕ) (ta : ℕ →₀ ℕ) (rs : List ℕ) (x y : ℕ × ℕ × ℤ) (h1 : x.1 = y.1)
    (h2 : x.2.1 = y.2.1) (hx : f2_wf n ta rs x) : f2_wf n ta rs y := by
  unfold f2_wf at *
  rw [← h1, ← h2]
  exact hx

def f2_stepT (n : ℕ) (ta : ℕ →₀ ℕ) (k : ℕ) (hk : k < NN n) (rs : List ℕ) (T : Tab)
    (hT : ∀ x ∈ T, f2_wf n ta (k :: rs) x) :
    (∀ m ≤ ta, coeff m (f2_W (f2_G n ta (k :: rs)) T)
      = coeff m (f2_W (f2_G n ta rs) (stepRow (mkRow n (NN n - 1 - k)) T))) ∧
    ∀ y ∈ stepRow (mkRow n (NN n - 1 - k)) T, f2_wf n ta rs y := by
  rw [f2_stepRow]
  obtain ⟨hW, hmem⟩ := f2_mergeAll (f2_G n ta rs) ((mkRow n (NN n - 1 - k)).map fun e => stream e T)
  refine ⟨fun m hm => ?_, fun y hy => ?_⟩
  · rw [hW, List.map_map]
    have e1 : ((mkRow n (NN n - 1 - k)).map (f2_W (f2_G n ta rs) ∘ fun e => stream e T))
        = (mkRow n (NN n - 1 - k)).map fun e => (T.map fun x => match f2_so e x with
          | none => 0
          | some y => C y.2.2 * f2_G n ta rs y.1).sum := by
      refine List.map_congr_left fun e _ => ?_
      simp only [Function.comp, f2_stream, f2_W_filterMap]
    rw [e1, f2_swap]
    unfold f2_W
    refine f2_coeff_lsum m _ _ T fun x hx => ?_
    rw [f2_step_x n ta k hk rs x (hT x hx) m hm, f2_mkRow, f2_sum_filterMap, f2_lsum_range]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rcases f2_fr n (NN n - 1 - k) r with _ | e
    · rfl
    · rcases f2_so e x with _ | y <;> rfl
  · obtain ⟨t, ht, z, hz, hz1, hz2⟩ := hmem y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    rw [f2_stream] at hz
    obtain ⟨x, hxT, hxz⟩ := List.mem_filterMap.mp hz
    rw [f2_mkRow] at he
    obtain ⟨r, hr, hre⟩ := List.mem_filterMap.mp he
    obtain ⟨key, par, v⟩ := x
    have hz' := (f2_core n ta k hk rs key par v (hT _ hxT) r (List.mem_range.mp hr)).2 e z hre hxz
    exact f2_wf_congr n ta rs z y hz1 hz2 hz'

def f2_main (n : ℕ) (ta : ℕ →₀ ℕ) (rs : List ℕ) : ∀ T : Tab, (∀ k ∈ rs, k < NN n) →
    (∀ x ∈ T, f2_wf n ta rs x) →
    coeff ta (f2_W (f2_G n ta rs) T) = total (runRows (rs.map fun k => mkRow n (NN n - 1 - k)) T) := by
  induction rs with
  | nil =>
    intro T _ hT
    show _ = total T
    rw [f2_total]
    induction T with
    | nil => simp [f2_W_nil]
    | cons x T ih =>
      rw [f2_W_cons, coeff_add, List.map_cons, List.sum_cons,
        ih (fun y hy => hT y (List.mem_cons_of_mem _ hy))]
      congr 1
      obtain ⟨_, hdeg, _⟩ := hT x List.mem_cons_self
      have h0 : f2_dg n (x.1 / 2 ^ NN n) = 0 := by
        ext j
        rw [Finsupp.coe_zero, Pi.zero_apply]
        have hc : f2_cnc n [] = 0 := rfl
        rw [hc, Finset.sum_eq_zero_iff] at hdeg
        by_cases hj : j < n + 1
        · exact hdeg j (Finset.mem_range.mpr hj)
        · rw [f2_dg_apply, if_neg hj]
      unfold f2_G
      rw [h0, tsub_zero]
      simp only [lap, mul_one]
      rw [coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
  | cons k rs ih =>
    intro T hk hT
    obtain ⟨h1, h2⟩ := f2_stepT n ta k (hk k List.mem_cons_self) rs T hT
    rw [h1 ta le_rfl]
    exact ih _ (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) h2

def f2_pk_dig (a : List ℕ) (hdig : ∀ x ∈ a, x < 16) (i : ℕ) : pk a / 16 ^ i % 16 = a.getD i 0 := by
  induction a generalizing i with
  | nil => simp [pk]
  | cons x l ih =>
    have hx := hdig x List.mem_cons_self
    cases i with
    | zero => simp [pk]; lia
    | succ i =>
      rw [pk, pow_succ', ← Nat.div_div_eq_div_mul, show (x + 16 * pk l) / 16 = pk l by lia]
      simp only [List.getD_cons_succ]
      exact ih (fun y hy => hdig y (List.mem_cons_of_mem _ hy)) i

def f2_dg_pk (n : ℕ) (a : List ℕ) (hlen : a.length = n + 1) (hdig : ∀ x ∈ a, x < 16) :
    f2_dg n (pk a) = toF a := by
  ext j
  rw [f2_dg_apply, toF, f2_fs_apply a.length (fun i => a.getD i 0) j, hlen, f2_pk_dig a hdig]

def f2_getD_sum (a : List ℕ) : ∑ i ∈ Finset.range a.length, a.getD i 0 = a.sum := by
  induction a with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, ← ih]
    simp [add_comm]

def f2_cnc_range (n : ℕ) (hn : 1 ≤ n) : f2_cnc n (List.range (NN n)) = NN n - 1 := by
  unfold f2_cnc
  obtain ⟨M, hM⟩ : ∃ M, NN n = M + 1 := ⟨NN n - 1, by unfold NN; lia⟩
  rw [hM, List.range_succ, List.filter_append, List.length_append, List.filter_eq_self.mpr]
  · simp
  · intro k hk
    simp at hk ⊢
    lia

def f2_rk_full (N t : ℕ) (ht : t ≤ N) : f2_rk (2 ^ N - 1) t = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [f2_rk_succ, ih (by lia), Nat.testBit_two_pow_sub_one]
    simp
    lia

def f2_cf_correct (n : ℕ) (hn : 1 ≤ n) (a : List ℕ) (hlen : a.length = n + 1)
    (hdig : ∀ x ∈ a, x < 16) (hsum : a.sum = 2 * n - 2) :
    coeff (toF a) (lap (A n) (List.range (NN n)) (List.range (NN n))) = cf n (key0 n a) := by
  have hP : 0 < 2 ^ NN n := by positivity
  have hq : key0 n a / 2 ^ NN n = pk a := by
    unfold key0
    rw [mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt (by lia), add_zero]
  have hr : key0 n a % 2 ^ NN n = 2 ^ NN n - 1 := by
    unfold key0
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by lia)]
  have hdg := f2_dg_pk n a hlen hdig
  have hb : f2_bits (NN n) (2 ^ NN n - 1) = List.range (NN n) := by
    unfold f2_bits
    rw [List.filter_eq_self]
    intro j hj
    rw [Nat.testBit_two_pow_sub_one]
    simpa using hj
  have hm := f2_main n (toF a) (List.range (NN n)) [(key0 n a, par0 n, 1)]
    (fun k hk => List.mem_range.mp hk) ?_
  · unfold cf
    rw [show mkRows n = (List.range (NN n)).map fun k => mkRow n (NN n - 1 - k) from rfl, ← hm,
      f2_W_cons, f2_W_nil, add_zero]
    unfold f2_G
    dsimp only
    rw [hq, hr, hdg, hb, tsub_self]
    simp
  · intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      rw [hq, hdg]
    · dsimp only
      have hT : ∀ i ∈ Finset.range (n + 1), (toF a) i = a.getD i 0 := fun i hi => by
        rw [toF, f2_fs_apply a.length (fun i => a.getD i 0) i, hlen, if_pos (Finset.mem_range.mp hi)]
      rw [hq, hdg, Finset.sum_congr rfl hT, ← hlen, f2_getD_sum, hsum, f2_cnc_range n hn]
      unfold NN
      lia
    · intro t ht
      dsimp only
      rw [hr, f2_par0, f2_rk_full _ _ ht.le]
      simp [ht]

end OMA.Aux512386
namespace OMA.Aux512386
def gen2 : ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, d, w => cond (Nat.beq d 0 && Nat.beq w 0) [[]] []
  | len + 1, pos, d, w => (List.range (d + 1)).flatMap
      (fun x => cond (Nat.ble (pos * x) w && Nat.ble ((pos + 1) * (d - x)) (w - pos * x)
          && Nat.ble (w - pos * x + (d - x)) ((pos + 1 + len) * (d - x)))
        ((gen2 len (pos + 1) (d - x) (w - pos * x)).map (x :: ·)) [])

def gen_sound : ∀ len pos d w a, a ∈ gen len pos d w → a.length = len ∧ a.sum = d ∧ wsum pos a = w := by
  intro len; induction len with
  | zero =>
    intro pos d w a h
    simp only [gen] at h
    split_ifs at h with hdw
    · simp at h; subst h; simp [wsum, hdw.1, hdw.2]
    · simp at h
  | succ len ih =>
    intro pos d w a h
    simp only [gen, List.mem_flatMap, List.mem_range] at h
    obtain ⟨x, hx, hm⟩ := h
    split_ifs at hm with hpw
    · simp only [List.mem_map] at hm
      obtain ⟨b, hb, rfl⟩ := hm
      obtain ⟨h1, h2, h3⟩ := ih _ _ _ _ hb
      refine ⟨by simp [h1], by simp [h2]; lia, ?_⟩
      simp only [wsum, h3]; lia
    · simp at hm

def wsum_bounds : ∀ (a : List ℕ) pos, pos * a.sum ≤ wsum pos a ∧ wsum pos a + a.sum ≤ (pos + a.length) * a.sum := by
  intro a; induction a with
  | nil => intro pos; simp [wsum]
  | cons x l ih =>
    intro pos
    obtain ⟨h1, h2⟩ := ih (pos + 1)
    simp only [wsum, List.sum_cons, List.length_cons]
    constructor
    · nlinarith
    · nlinarith

def gen2_eq : ∀ len pos d w, gen2 len pos d w = gen len pos d w := by
  intro len; induction len with
  | zero => intro pos d w; simp only [gen2, gen]; by_cases h : d = 0 ∧ w = 0 <;> simp_all
  | succ len ih =>
    intro pos d w; simp only [gen2, gen, ih]; congr 1; funext x
    by_cases h : pos * x ≤ w
    · rw [if_pos h]
      have e1 : (pos * x).ble w = true := by simpa [Nat.ble_eq] using h
      by_cases hg : (pos + 1) * (d - x) ≤ w - pos * x ∧ w - pos * x + (d - x) ≤ (pos + 1 + len) * (d - x)
      · have e2 : ((pos + 1) * (d - x)).ble (w - pos * x) = true := by simpa [Nat.ble_eq] using hg.1
        have e3 : (w - pos * x + (d - x)).ble ((pos + 1 + len) * (d - x)) = true := by
          simpa [Nat.ble_eq] using hg.2
        simp [e1, e2, e3]
      · have hnil : gen len (pos + 1) (d - x) (w - pos * x) = [] := by
          rw [List.eq_nil_iff_forall_not_mem]
          intro a ha
          obtain ⟨h1, h2, h3⟩ := gen_sound _ _ _ _ _ ha
          have := wsum_bounds a (pos + 1)
          rw [h1, h2, h3] at this
          exact hg this
        simp [hnil]
    · rw [if_neg h]
      have e1 : (pos * x).ble w = false := by
        rw [Bool.eq_false_iff]; intro h'; exact h (by simpa [Nat.ble_eq] using h')
      simp [e1]
end OMA.Aux512386
namespace OMA.Aux512386
open OMA.S_mo_512386 MvPolynomial
def f4_izero (c : ℤ) : izero c = true ↔ c = 0 := by
  cases c with
  | ofNat k => simp [izero]
  | negSucc k => simp [izero]

def f4_toF_apply (a : List ℕ) (i : ℕ) : toF a i = a.getD i 0 := by
  classical
  unfold toF
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [List.getD_eq_default _ _ h]

def f4_toF_inj (a b : List ℕ) (hl : a.length = b.length) (h : toF a = toF b) : a = b := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := congrArg (fun f => f i) h
  simp only [f4_toF_apply] at this
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

def f4_sorted_pairwise : ∀ l : List ℕ, sortedB l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [sortedB, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := f4_sorted_pairwise (b :: l) h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hx)

def f4_sum_range (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

def f4_wsum_append (pos : ℕ) (l : List ℕ) (x : ℕ) :
    wsum pos (l ++ [x]) = wsum pos l + (pos + l.length) * x := by
  induction l generalizing pos with
  | nil => simp [wsum]
  | cons y l ih => simp only [List.cons_append, wsum, ih, List.length_cons]; ring

def f4_wsum_range (f : ℕ → ℕ) (m : ℕ) :
    wsum 0 ((List.range m).map f) = ∑ i ∈ Finset.range m, i * f i := by
  induction m with
  | zero => simp [wsum]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, f4_wsum_append, ih,
      Finset.sum_range_succ]
    simp

-- Enumeration
def gen_complete (len pos d w : ℕ) (a : List ℕ) (hl : a.length = len) (hs : a.sum = d)
    (hw : wsum pos a = w) : a ∈ gen len pos d w := by
  induction a generalizing len pos d w with
  | nil =>
    subst hl; simp only [List.sum_nil] at hs; simp only [wsum] at hw
    subst hs hw; simp [gen]
  | cons x l ih =>
    subst hl
    simp only [List.sum_cons] at hs
    simp only [wsum] at hw
    simp only [List.length_cons, gen, List.mem_flatMap, List.mem_range]
    refine ⟨x, by lia, ?_⟩
    rw [if_pos (by lia)]
    exact List.mem_map.mpr ⟨l, ih _ _ _ _ rfl (by lia) (by lia), rfl⟩

-- Assembly
def card_of_list (n : ℕ) (hn : 1 ≤ n) (El : List (List ℕ))
    (hgen : gen (n + 1) 0 (2 * n - 2) (n * (n - 1)) = El)
    (hsorted : sortedB (El.map pkr) = true)
    (hok : El.all (fun a => a.length == n + 1 && a.all (fun x => decide (x < 16))) = true) :
    (Fm n).det.support.card = cnt n El := by
  classical
  obtain ⟨ε, hε, hdet⟩ := detA_eq n hn
  have hok' : ∀ a ∈ El, a.length = n + 1 ∧ ∀ x ∈ a, x < 16 := by
    intro a ha
    have := List.all_eq_true.mp hok a ha
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at this
    exact this
  have hcf : ∀ a ∈ El, cf n (key0 n a) = ε * coeff (toF a) (Fm n).det := by
    intro a ha
    have hsum : a.sum = 2 * n - 2 := by
      rw [← hgen] at ha; exact (gen_sound _ _ _ _ _ ha).2.1
    rw [← f2_cf_correct n hn a (hok' a ha).1 (hok' a ha).2 hsum, hdet, coeff_C_mul]
  have hiff : ∀ a ∈ El, ((!izero (cf n (key0 n a))) = true ↔ coeff (toF a) (Fm n).det ≠ 0) := by
    intro a ha
    rw [Bool.not_eq_true', ← Bool.not_eq_true, f4_izero, hcf a ha]
    rcases hε with rfl | rfl <;> simp
  have hnd : El.Nodup :=
    List.Nodup.of_map pkr ((f4_sorted_pairwise _ hsorted).imp (fun h => ne_of_lt h))
  set L := El.filter (fun a => !izero (cf n (key0 n a))) with hL
  have hsupp : (Fm n).det.support = (L.map toF).toFinset := by
    ext b
    rw [MvPolynomial.mem_support_iff, List.mem_toFinset, List.mem_map]
    constructor
    · intro hb
      obtain ⟨h0, hs, hw⟩ := support_shape n hn b hb
      set a := (List.range (n + 1)).map b with ha
      have hab : toF a = b := by
        ext i
        rw [f4_toF_apply]
        by_cases hi : i < n + 1
        · rw [List.getD_eq_getElem _ _ (by simpa [ha] using hi)]; simp [ha]
        · rw [List.getD_eq_default _ _ (by simp [ha]; lia), h0 i (by lia)]
      have haE : a ∈ El := by
        rw [← hgen]
        apply gen_complete
        · simp [ha]
        · rw [ha, f4_sum_range, hs]
        · rw [ha, f4_wsum_range, hw]
      refine ⟨a, ?_, hab⟩
      rw [hL, List.mem_filter]
      exact ⟨haE, (hiff a haE).mpr (by rw [hab]; exact hb)⟩
    · rintro ⟨a, haL, rfl⟩
      rw [hL, List.mem_filter] at haL
      exact (hiff a haL.1).mp haL.2
  rw [hsupp, List.toFinset_card_of_nodup]
  · rw [List.length_map]; rfl
  · apply List.Nodup.map_on _ (hnd.filter _)
    intro x hx y hy hxy
    have hx' := (hok' x (List.mem_filter.mp hx).1).1
    have hy' := (hok' y (List.mem_filter.mp hy).1).1
    exact f4_toF_inj x y (by lia) hxy

def cnt_flatten (n : ℕ) (L : List (List (List ℕ))) :
    cnt n L.flatten = (L.map (cnt n)).sum := by
  induction L with
  | nil => simp [cnt]
  | cons l L ih =>
    simp only [List.flatten_cons, List.map_cons, List.sum_cons, ← ih]
    simp [cnt, List.filter_append]

end OMA.Aux512386
namespace OMA.Aux512386



def f5_lapp (a b : List (List ℕ)) : lapp a b = a ++ b := by
  induction a with
  | nil => rfl
  | cons x l ih => show x :: lapp l b = _; rw [ih]; rfl

def f5_mapc (x : ℕ) (l : List (List ℕ)) : mapc x l = l.map (x :: ·) := by
  induction l with
  | nil => rfl
  | cons t l ih => show (x :: t) :: mapc x l = _; rw [ih]; rfl

def f5_xloop (g : ℕ → List (List ℕ)) (m : ℕ) : ∀ x, xloop g m x = (List.range' x m).flatMap g := by
  induction m with
  | zero => intro x; rfl
  | succ m ih =>
    intro x
    show lapp (g x) (xloop g m (Nat.add x 1)) = _
    rw [f5_lapp, ih, List.range'_succ, List.flatMap_cons]

def f5_gen3_gen2 (len : ℕ) : ∀ pos d w, gen3 len pos d w = gen2 len pos d w := by
  induction len with
  | zero => intro pos d w; simp only [gen2]; rfl
  | succ len ih =>
    intro pos d w
    show xloop (gbody len pos d w (gen3 len)) (Nat.add d 1) 0 = _
    rw [f5_xloop]
    simp only [gen2, List.range_eq_range']
    congr 1
    funext x
    simp only [gbody, f5_mapc, ih]
    rfl

def gen3_eq (len pos d w : ℕ) : gen3 len pos d w = gen len pos d w := by
  rw [f5_gen3_gen2, gen2_eq]

def f5_segs (l : List (List ℕ)) : ((List.range' 0 l.length).map (fun x => l.getD x [])) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

def gen_keys (len d w : ℕ) (segs : List (List ℕ)) (hlen : segs.length = d + 1)
    (h : ∀ x (hx : x < d + 1), ((gbody len 0 d w (gen3 len) x).map pkr == segs[x]'(by lia)) = true) :
    (gen (len + 1) 0 d w).map pkr = segs.flatten := by
  rw [← gen3_eq]
  show (xloop (gbody len 0 d w (gen3 len)) (Nat.add d 1) 0).map pkr = _
  rw [f5_xloop, List.map_flatMap]
  have e : ∀ x ∈ List.range' 0 (Nat.add d 1),
      (gbody len 0 d w (gen3 len) x).map pkr = segs.getD x [] := by
    intro x hx
    have hx' : x < d + 1 := by simp [List.mem_range'] at hx; lia
    rw [eq_of_beq (h x hx')]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show x < segs.length by lia)]
  rw [List.flatMap_congr e]
  conv_rhs => rw [← f5_segs segs]
  rw [← List.flatMap_def, hlen]

def f5_pkr_snoc (l : List ℕ) (x : ℕ) : pkr (l ++ [x]) = 16 * pkr l + x := by
  unfold pkr; rw [List.foldl_append]; rfl

def unpkr_pkr (a : List ℕ) (h : ∀ x ∈ a, x < 16) : unpkr a.length (pkr a) = a := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    have hx : x < 16 := h x (by simp)
    have hl : ∀ y ∈ l, y < 16 := fun y hy => h y (by simp [hy])
    rw [List.length_append, List.length_singleton, f5_pkr_snoc]
    show unpkr l.length ((16 * pkr l + x) / 16) ++ [(16 * pkr l + x) % 16] = l ++ [x]
    have h1 : (16 * pkr l + x) / 16 = pkr l := by lia
    have h2 : (16 * pkr l + x) % 16 = x := by lia
    rw [h1, h2, ih hl]

def gen_ok (n : ℕ) (hd : 2 * n - 2 < 16) :
    (gen (n + 1) 0 (2 * n - 2) (n * (n - 1))).all
      (fun a => a.length == n + 1 && a.all (fun x => decide (x < 16))) = true := by
  rw [List.all_eq_true]
  intro a ha
  obtain ⟨h1, h2, _⟩ := gen_sound _ _ _ _ _ ha
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
  refine ⟨h1, fun x hx => ?_⟩
  have := List.le_sum_of_mem hx
  lia

def card_keys (n : ℕ) (hn : 1 ≤ n) (hd : 2 * n - 2 < 16) (K : List ℕ)
    (hK : (gen (n + 1) 0 (2 * n - 2) (n * (n - 1))).map pkr = K) (hs : sortedB K = true) :
    (Fm n).det.support.card = cnt n (K.map (unpkr (n + 1))) := by
  rw [card_of_list n hn (gen (n + 1) 0 (2 * n - 2) (n * (n - 1))) rfl (by rw [hK]; exact hs)
    (gen_ok n hd)]
  congr 1
  rw [← hK, List.map_map]
  symm
  conv_rhs => rw [← List.map_id (gen (n + 1) 0 (2 * n - 2) (n * (n - 1)))]
  apply List.map_congr_left
  intro a ha
  obtain ⟨h1, h2, _⟩ := gen_sound _ _ _ _ _ ha
  have hb : ∀ x ∈ a, x < 16 := fun x hx => by have := List.le_sum_of_mem hx; lia
  simp only [Function.comp, id]
  rw [← h1]
  exact unpkr_pkr a hb

end OMA.Aux512386
namespace OMA.Aux512386
open OMA.S_mo_512386

def cnt_segs (n m : ℕ) (Ks : List (List ℕ)) :
    cnt n ((Ks.flatten).map (unpkr m)) = (Ks.map (fun s => cnt n (s.map (unpkr m)))).sum := by
  rw [List.map_flatten, cnt_flatten, List.map_map]; rfl

def hK1 : (gen 2 0 0 0).map pkr = (Ks1).flatten :=
  gen_keys 1 0 0 Ks1 rfl (by intro x hx; interval_cases x; exacts [gx1_0])
def sc1_0 : cnt 1 (((Kseg1_0).flatten).map (unpkr 2)) = 1 := by
  rw [cnt_segs]
  simp only [Kseg1_0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1_0]
  all_goals norm_num
def cntK1 : cnt 1 (((Ks1).flatten).map (unpkr 2)) = 1 := by
  rw [cnt_segs]
  simp only [Ks1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sc1_0]
  all_goals norm_num
def card1 : (Fm 1).det.support.card = 1 := by
  rw [card_keys 1 (by norm_num) (by norm_num) _ hK1 srt1, cntK1]
def hK2 : (gen 3 0 2 2).map pkr = (Ks2).flatten :=
  gen_keys 2 2 2 Ks2 rfl (by intro x hx; interval_cases x; exacts [gx2_0, gx2_1, gx2_2])
def sc2_0 : cnt 2 (((Kseg2_0).flatten).map (unpkr 3)) = 1 := by
  rw [cnt_segs]
  simp only [Kseg2_0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2_0]
  all_goals norm_num
def sc2_1 : cnt 2 (((Kseg2_1).flatten).map (unpkr 3)) = 1 := by
  rw [cnt_segs]
  simp only [Kseg2_1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2_1]
  all_goals norm_num
def sc2_2 : cnt 2 (((Kseg2_2).flatten).map (unpkr 3)) = 0 := by
  rw [cnt_segs]
  simp only [Kseg2_2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  all_goals norm_num
def cntK2 : cnt 2 (((Ks2).flatten).map (unpkr 3)) = 2 := by
  rw [cnt_segs]
  simp only [Ks2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sc2_0, sc2_1, sc2_2]
  all_goals norm_num
def card2 : (Fm 2).det.support.card = 2 := by
  rw [card_keys 2 (by norm_num) (by norm_num) _ hK2 srt2, cntK2]
def hK3 : (gen 4 0 4 6).map pkr = (Ks3).flatten :=
  gen_keys 3 4 6 Ks3 rfl (by intro x hx; interval_cases x; exacts [gx3_0, gx3_1, gx3_2, gx3_3, gx3_4])
def sc3_0 : cnt 3 (((Kseg3_0).flatten).map (unpkr 4)) = 2 := by
  rw [cnt_segs]
  simp only [Kseg3_0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h3_0]
  all_goals norm_num
def sc3_1 : cnt 3 (((Kseg3_1).flatten).map (unpkr 4)) = 2 := by
  rw [cnt_segs]
  simp only [Kseg3_1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h3_1]
  all_goals norm_num
def sc3_2 : cnt 3 (((Kseg3_2).flatten).map (unpkr 4)) = 1 := by
  rw [cnt_segs]
  simp only [Kseg3_2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h3_2]
  all_goals norm_num
def sc3_3 : cnt 3 (((Kseg3_3).flatten).map (unpkr 4)) = 0 := by
  rw [cnt_segs]
  simp only [Kseg3_3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  all_goals norm_num
def sc3_4 : cnt 3 (((Kseg3_4).flatten).map (unpkr 4)) = 0 := by
  rw [cnt_segs]
  simp only [Kseg3_4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  all_goals norm_num
def cntK3 : cnt 3 (((Ks3).flatten).map (unpkr 4)) = 5 := by
  rw [cnt_segs]
  simp only [Ks3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sc3_0, sc3_1, sc3_2, sc3_3, sc3_4]
  all_goals norm_num
def card3 : (Fm 3).det.support.card = 5 := by
  rw [card_keys 3 (by norm_num) (by norm_num) _ hK3 srt3, cntK3]
def hK4 : (gen 5 0 6 12).map pkr = (Ks4).flatten :=
  gen_keys 4 6 12 Ks4 rfl (by intro x hx; interval_cases x; exacts [gx4_0, gx4_1, gx4_2, gx4_3, gx4_4, gx4_5, gx4_6])
def sc4_0 : cnt 4 (((Kseg4_0).flatten).map (unpkr 5)) = 5 := by
  rw [cnt_segs]
  simp only [Kseg4_0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h4_0]
  all_goals norm_num
def sc4_1 : cnt 4 (((Kseg4_1).flatten).map (unpkr 5)) = 6 := by
  rw [cnt_segs]
  simp only [Kseg4_1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h4_1]
  all_goals norm_num
def sc4_2 : cnt 4 (((Kseg4_2).flatten).map (unpkr 5)) = 4 := by
  rw [cnt_segs]
  simp only [Kseg4_2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h4_2]
  all_goals norm_num
def sc4_3 : cnt 4 (((Kseg4_3).flatten).map (unpkr 5)) = 1 := by
  rw [cnt_segs]
  simp only [Kseg4_3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h4_3]
  all_goals norm_num
def sc4_4 : cnt 4 (((Kseg4_4).flatten).map (unpkr 5)) = 0 := by
  rw [cnt_segs]
  simp only [Kseg4_4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  all_goals norm_num
def sc4_5 : cnt 4 (((Kseg4_5).flatten).map (unpkr 5)) = 0 := by
  rw [cnt_segs]
  simp only [Kseg4_5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  all_goals norm_num
def sc4_6 : cnt 4 (((Kseg4_6).flatten).map (unpkr 5)) = 0 := by
  rw [cnt_segs]
  simp only [Kseg4_6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  all_goals norm_num
def cntK4 : cnt 4 (((Ks4).flatten).map (unpkr 5)) = 16 := by
  rw [cnt_segs]
  simp only [Ks4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sc4_0, sc4_1, sc4_2, sc4_3, sc4_4, sc4_5, sc4_6]
  all_goals norm_num
def card4 : (Fm 4).det.support.card = 16 := by
  rw [card_keys 4 (by norm_num) (by norm_num) _ hK4 srt4, cntK4]
def hK5 : (gen 6 0 8 20).map pkr = (Ks5).flatten :=
  gen_keys 5 8 20 Ks5 rfl (by intro x hx; interval_cases x; exacts [gx5_0, gx5_1, gx5_2, gx5_3, gx5_4, gx5_5, gx5_6, gx5_7, gx5_8])
def sc5_0 : cnt 5 (((Kseg5_0).flatten).map (unpkr 6)) = 16 := by
  rw [cnt_segs]
  simp only [Kseg5_0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h5_0]
  all_goals norm_num
def sc5_1 : cnt 5 (((Kseg5_1).flatten).map (unpkr 6)) = 20 := by
  rw [cnt_segs]
  simp only [Kseg5_1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h5_1]
  all_goals norm_num
def sc5_2 : cnt 5 (((Kseg5_2).flatten).map (unpkr 6)) = 16 := by
  rw [cnt_segs]
  simp only [Kseg5_2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h5_2]
  all_goals norm_num
def sc5_3 : cnt 5 (((Kseg5_3).flatten).map (unpkr 6)) = 6 := by
  rw [cnt_segs]
  simp only [Kseg5_3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h5_3]
  all_goals norm_num
def sc5_4 : cnt 5 (((Kseg5_4).flatten).map (unpkr 6)) = 1 := by
  rw [cnt_segs]
  simp only [Kseg5_4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h5_4]
  all_goals norm_num
def sc5_5 : cnt 5 (((Kseg5_5).flatten).map (unpkr 6)) = 0 := by
  rw [cnt_segs]
  simp only [Kseg5_5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  all_goals norm_num
def sc5_6 : cnt 5 (((Kseg5_6).flatten).map (unpkr 6)) = 0 := by
  rw [cnt_segs]
  simp only [Kseg5_6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  all_goals norm_num
def sc5_7 : cnt 5 (((Kseg5_7).flatten).map (unpkr 6)) = 0 := by
  rw [cnt_segs]
  simp only [Kseg5_7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  all_goals norm_num
def sc5_8 : cnt 5 (((Kseg5_8).flatten).map (unpkr 6)) = 0 := by
  rw [cnt_segs]
  simp only [Kseg5_8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  all_goals norm_num
def cntK5 : cnt 5 (((Ks5).flatten).map (unpkr 6)) = 59 := by
  rw [cnt_segs]
  simp only [Ks5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sc5_0, sc5_1, sc5_2, sc5_3, sc5_4, sc5_5, sc5_6, sc5_7, sc5_8]
  all_goals norm_num
def card5 : (Fm 5).det.support.card = 59 := by
  rw [card_keys 5 (by norm_num) (by norm_num) _ hK5 srt5, cntK5]
def hK6 : (gen 7 0 10 30).map pkr = (Ks6).flatten :=
  gen_keys 6 10 30 Ks6 rfl (by intro x hx; interval_cases x; exacts [gx6_0, gx6_1, gx6_2, gx6_3, gx6_4, gx6_5, gx6_6, gx6_7, gx6_8, gx6_9, gx6_10])
def sc6_0 : cnt 6 (((Kseg6_0).flatten).map (unpkr 7)) = 59 := by
  rw [cnt_segs]
  simp only [Kseg6_0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h6_0, h6_1, h6_2, h6_3, h6_4]
  all_goals norm_num
def sc6_1 : cnt 6 (((Kseg6_1).flatten).map (unpkr 7)) = 76 := by
  rw [cnt_segs]
  simp only [Kseg6_1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h6_5, h6_6, h6_7, h6_8, h6_9, h6_10, h6_11]
  all_goals norm_num
def sc6_2 : cnt 6 (((Kseg6_2).flatten).map (unpkr 7)) = 65 := by
  rw [cnt_segs]
  simp only [Kseg6_2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h6_12, h6_13, h6_14, h6_15, h6_16, h6_17, h6_18, h6_19, h6_20]
  all_goals norm_num
def sc6_3 : cnt 6 (((Kseg6_3).flatten).map (unpkr 7)) = 35 := by
  rw [cnt_segs]
  simp only [Kseg6_3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h6_21, h6_22, h6_23, h6_24, h6_25, h6_26]
  all_goals norm_num
def sc6_4 : cnt 6 (((Kseg6_4).flatten).map (unpkr 7)) = 10 := by
  rw [cnt_segs]
  simp only [Kseg6_4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h6_27, h6_28]
  all_goals norm_num
def sc6_5 : cnt 6 (((Kseg6_5).flatten).map (unpkr 7)) = 1 := by
  rw [cnt_segs]
  simp only [Kseg6_5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h6_29]
  all_goals norm_num
def sc6_6 : cnt 6 (((Kseg6_6).flatten).map (unpkr 7)) = 0 := by
  rw [cnt_segs]
  simp only [Kseg6_6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  all_goals norm_num
def sc6_7 : cnt 6 (((Kseg6_7).flatten).map (unpkr 7)) = 0 := by
  rw [cnt_segs]
  simp only [Kseg6_7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  all_goals norm_num
def sc6_8 : cnt 6 (((Kseg6_8).flatten).map (unpkr 7)) = 0 := by
  rw [cnt_segs]
  simp only [Kseg6_8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  all_goals norm_num
def sc6_9 : cnt 6 (((Kseg6_9).flatten).map (unpkr 7)) = 0 := by
  rw [cnt_segs]
  simp only [Kseg6_9, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  all_goals norm_num
def sc6_10 : cnt 6 (((Kseg6_10).flatten).map (unpkr 7)) = 0 := by
  rw [cnt_segs]
  simp only [Kseg6_10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  all_goals norm_num
def cntK6 : cnt 6 (((Ks6).flatten).map (unpkr 7)) = 246 := by
  rw [cnt_segs]
  simp only [Ks6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sc6_0, sc6_1, sc6_2, sc6_3, sc6_4, sc6_5, sc6_6, sc6_7, sc6_8, sc6_9, sc6_10]
  all_goals norm_num
def card6 : (Fm 6).det.support.card = 246 := by
  rw [card_keys 6 (by norm_num) (by norm_num) _ hK6 srt6, cntK6]
def hK7 : (gen 8 0 12 42).map pkr = (Ks7).flatten :=
  gen_keys 7 12 42 Ks7 rfl (by intro x hx; interval_cases x; exacts [gx7_0, gx7_1, gx7_2, gx7_3, gx7_4, gx7_5, gx7_6, gx7_7, gx7_8, gx7_9, gx7_10, gx7_11, gx7_12])
def sc7_0 : cnt 7 (((Kseg7_0).flatten).map (unpkr 8)) = 246 := by
  rw [cnt_segs]
  simp only [Kseg7_0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h7_0, h7_1, h7_2, h7_3, h7_4, h7_5, h7_6, h7_7, h7_8, h7_9, h7_10, h7_11, h7_12, h7_13, h7_14, h7_15, h7_16, h7_17, h7_18, h7_19, h7_20, h7_21, h7_22, h7_23, h7_24, h7_25, h7_26, h7_27, h7_28, h7_29, h7_30, h7_31, h7_32]
  all_goals norm_num
def sc7_1 : cnt 7 (((Kseg7_1).flatten).map (unpkr 8)) = 315 := by
  rw [cnt_segs]
  simp only [Kseg7_1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h7_33, h7_34, h7_35, h7_36, h7_37, h7_38, h7_39, h7_40, h7_41, h7_42, h7_43, h7_44, h7_45, h7_46, h7_47, h7_48, h7_49, h7_50, h7_51, h7_52, h7_53, h7_54, h7_55, h7_56, h7_57, h7_58, h7_59, h7_60, h7_61, h7_62, h7_63, h7_64, h7_65, h7_66, h7_67, h7_68, h7_69, h7_70, h7_71, h7_72, h7_73, h7_74, h7_75, h7_76, h7_77, h7_78, h7_79, h7_80, h7_81, h7_82, h7_83]
  all_goals norm_num
def sc7_2 : cnt 7 (((Kseg7_2).flatten).map (unpkr 8)) = 282 := by
  rw [cnt_segs]
  simp only [Kseg7_2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h7_84, h7_85, h7_86, h7_87, h7_88, h7_89, h7_90, h7_91, h7_92, h7_93, h7_94, h7_95, h7_96, h7_97, h7_98, h7_99, h7_100, h7_101, h7_102, h7_103, h7_104, h7_105, h7_106, h7_107, h7_108, h7_109, h7_110, h7_111, h7_112, h7_113, h7_114, h7_115, h7_116, h7_117, h7_118, h7_119, h7_120, h7_121, h7_122, h7_123, h7_124, h7_125, h7_126, h7_127, h7_128, h7_129, h7_130, h7_131, h7_132, h7_133, h7_134, h7_135, h7_136, h7_137, h7_138, h7_139, h7_140, h7_141, h7_142, h7_143, h7_144, h7_145, h7_146, h7_147, h7_148, h7_149, h7_150, h7_151, h7_152, h7_153, h7_154, h7_155, h7_156, h7_157, h7_158, h7_159]
  all_goals norm_num
def sc7_3 : cnt 7 (((Kseg7_3).flatten).map (unpkr 8)) = 174 := by
  rw [cnt_segs]
  simp only [Kseg7_3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h7_160, h7_161, h7_162, h7_163, h7_164, h7_165, h7_166, h7_167, h7_168, h7_169, h7_170, h7_171, h7_172, h7_173, h7_174, h7_175, h7_176, h7_177, h7_178, h7_179, h7_180, h7_181, h7_182, h7_183, h7_184, h7_185, h7_186, h7_187, h7_188, h7_189, h7_190, h7_191, h7_192, h7_193, h7_194, h7_195, h7_196, h7_197, h7_198, h7_199, h7_200, h7_201, h7_202, h7_203, h7_204, h7_205, h7_206, h7_207, h7_208, h7_209, h7_210, h7_211, h7_212, h7_213, h7_214, h7_215, h7_216, h7_217, h7_218, h7_219, h7_220, h7_221, h7_222, h7_223, h7_224, h7_225, h7_226, h7_227, h7_228, h7_229, h7_230, h7_231, h7_232, h7_233, h7_234, h7_235, h7_236, h7_237]
  all_goals norm_num
def sc7_4 : cnt 7 (((Kseg7_4).flatten).map (unpkr 8)) = 71 := by
  rw [cnt_segs]
  simp only [Kseg7_4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h7_238, h7_239, h7_240, h7_241, h7_242, h7_243, h7_244, h7_245, h7_246, h7_247, h7_248, h7_249, h7_250, h7_251, h7_252, h7_253, h7_254, h7_255, h7_256, h7_257, h7_258, h7_259, h7_260, h7_261, h7_262, h7_263, h7_264, h7_265, h7_266, h7_267, h7_268, h7_269, h7_270, h7_271, h7_272, h7_273, h7_274, h7_275, h7_276, h7_277]
  all_goals norm_num
def sc7_5 : cnt 7 (((Kseg7_5).flatten).map (unpkr 8)) = 14 := by
  rw [cnt_segs]
  simp only [Kseg7_5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h7_278, h7_279, h7_280, h7_281, h7_282]
  all_goals norm_num
def sc7_6 : cnt 7 (((Kseg7_6).flatten).map (unpkr 8)) = 1 := by
  rw [cnt_segs]
  simp only [Kseg7_6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h7_283]
  all_goals norm_num
def sc7_7 : cnt 7 (((Kseg7_7).flatten).map (unpkr 8)) = 0 := by
  rw [cnt_segs]
  simp only [Kseg7_7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  all_goals norm_num
def sc7_8 : cnt 7 (((Kseg7_8).flatten).map (unpkr 8)) = 0 := by
  rw [cnt_segs]
  simp only [Kseg7_8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  all_goals norm_num
def sc7_9 : cnt 7 (((Kseg7_9).flatten).map (unpkr 8)) = 0 := by
  rw [cnt_segs]
  simp only [Kseg7_9, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  all_goals norm_num
def sc7_10 : cnt 7 (((Kseg7_10).flatten).map (unpkr 8)) = 0 := by
  rw [cnt_segs]
  simp only [Kseg7_10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  all_goals norm_num
def sc7_11 : cnt 7 (((Kseg7_11).flatten).map (unpkr 8)) = 0 := by
  rw [cnt_segs]
  simp only [Kseg7_11, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  all_goals norm_num
def sc7_12 : cnt 7 (((Kseg7_12).flatten).map (unpkr 8)) = 0 := by
  rw [cnt_segs]
  simp only [Kseg7_12, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  all_goals norm_num
def cntK7 : cnt 7 (((Ks7).flatten).map (unpkr 8)) = 1103 := by
  rw [cnt_segs]
  simp only [Ks7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sc7_0, sc7_1, sc7_2, sc7_3, sc7_4, sc7_5, sc7_6, sc7_7, sc7_8, sc7_9, sc7_10, sc7_11, sc7_12]
  all_goals norm_num
def card7 : (Fm 7).det.support.card = 1103 := by
  rw [card_keys 7 (by norm_num) (by norm_num) _ hK7 srt7, cntK7]
end OMA.Aux512386
theorem OMA.solution : type_of% @OMA.S_mo_512386.main := by
  refine ⟨fun n hn => (OMA.Aux512386.monomialCount_eq n hn).trans (OMA.Aux512386.countFormula_eq n).symm, ?_⟩
  simp only [List.map_cons, List.map_nil,
    OMA.Aux512386.monomialCount_eq 1 (by norm_num), OMA.Aux512386.monomialCount_eq 2 (by norm_num),
    OMA.Aux512386.monomialCount_eq 3 (by norm_num), OMA.Aux512386.monomialCount_eq 4 (by norm_num),
    OMA.Aux512386.monomialCount_eq 5 (by norm_num), OMA.Aux512386.monomialCount_eq 6 (by norm_num),
    OMA.Aux512386.monomialCount_eq 7 (by norm_num),
    OMA.Aux512386.card1, OMA.Aux512386.card2, OMA.Aux512386.card3, OMA.Aux512386.card4,
    OMA.Aux512386.card5, OMA.Aux512386.card6, OMA.Aux512386.card7]
