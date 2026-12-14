import OMAStatements.S_mo_310829
import Mathlib

open OMA.S_mo_310829

namespace OMA.P_mo_310829

def hit (p : Partition) (i : Nat) : Int := (p.partAt i : Int) - i - 1

lemma hit_iff (p : Partition) (m : Int) (k : Nat) :
    mayaHitPrefix p m k = true ↔ ∃ i < k, hit p i = m := by
  induction k with
  | zero => simp [mayaHitPrefix]
  | succ k ih =>
    simp only [mayaHitPrefix, Bool.or_eq_true, decide_eq_true_eq, ih, hit]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨k, by omega, h⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases he : i = k
      · exact Or.inl (he ▸ h)
      · exact Or.inr ⟨i, by omega, h⟩

lemma part_le (p : Partition) (i j : Nat) (hi : i ≤ j) (hj : j < p.parts.length) :
    p.partAt j ≤ p.partAt i := by
  have h : i < p.parts.length := by omega
  simp only [Partition.partAt, List.getElem?_eq_getElem h, List.getElem?_eq_getElem hj, Option.getD_some]
  exact p.sorted.rel_get_of_le (show (⟨i,h⟩ : Fin p.parts.length) ≤ ⟨j,hj⟩ from hi)

lemma hit_bounds (p : Partition) (i : Nat) (hi : i < p.parts.length) :
    -(p.parts.length : Int) ≤ hit p i ∧ hit p i < p.headBound := by
  have h := part_le p 0 i (Nat.zero_le _) hi
  unfold hit Partition.headBound
  omega

lemma support (p : Partition) (m : Int) (h : m < -(p.parts.length : Int) ∨ (p.headBound : Int) ≤ m) :
    eDiag m p = 0 := by
  rcases h with h | h
  · have : m < 0 := by omega
    simp [eDiag, mayaMem, h, this.not_ge]
  · have hn : 0 ≤ m := by omega
    have hl : ¬ m < -(p.parts.length : Int) := by omega
    have hh : mayaHitPrefix p m p.parts.length = false := by
      cases he : mayaHitPrefix p m p.parts.length with
      | false => rfl
      | true =>
        obtain ⟨i,hi,hm⟩ := (hit_iff _ _ _).mp he
        have := hit_bounds p i hi
        omega
    simp [eDiag, mayaMem, hn, hl, hh]

lemma range_fin (lo : Int) (n : Nat) (f : Int → Int) :
    sumRange lo n f = ∑ i ∈ Finset.range n, f (lo + (i : Int)) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp [sumRange, ih, Finset.sum_range_succ]

lemma range_shift (lo : Int) (n : Nat) (f : Int → Int) :
    sumRange lo (n+1) f = f lo + sumRange (lo+1) n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [show n+1+1 = (n+1)+1 by omega, sumRange, ih, sumRange]
    push_cast
    rw [show lo + ((n : Int)+1) = lo+1+n by omega]
    ring

lemma range_trim (f : Int → Int) (lo : Int) (n a b : Nat)
    (hl : ∀ m < lo + (a : Int), f m = 0)
    (hr : ∀ m ≥ lo + (a : Int) + (n : Int), f m = 0) :
    sumRange lo (a+n+b) f = sumRange (lo+a) n f := by
  induction b with
  | succ b ih =>
    rw [show a+n+(b+1) = (a+n+b)+1 by omega, sumRange, ih, hr]
    · simp
    · omega
  | zero =>
    simp only [Nat.add_zero]
    induction a generalizing lo with
    | zero => simp
    | succ a ih =>
      rw [show a+1+n = (a+n)+1 by omega, range_shift, hl lo (by omega)]
      simp only [zero_add]
      rw [ih (lo+1)]
      · congr 1; omega
      · intro m hm; apply hl; omega
      · intro m hm; apply hr; omega

lemma invariant (w : Int → Int) (p : Partition) (lo : Int) (n : Nat)
    (hl : lo ≤ -(p.parts.length : Int)) (hr : (p.headBound : Int) ≤ lo + n) :
    sumRange lo n (fun m => w m * eDiag m p) = linearDiagOp w p := by
  let a := (-(p.parts.length : Int) - lo).toNat
  let b := (lo+n-p.headBound : Int).toNat
  have ha : (a : Int) = -(p.parts.length : Int)-lo := Int.toNat_of_nonneg (by omega)
  have hb : (b : Int) = lo+n-p.headBound := Int.toNat_of_nonneg (by omega)
  have he : n = a+(p.parts.length+p.headBound)+b := by omega
  conv_lhs => rw [he]
  rw [range_trim]
  · unfold linearDiagOp; congr 1; omega
  · intro m hm; rw [support p m (Or.inl (by omega)), mul_zero]
  · intro m hm; rw [support p m (Or.inr (by omega)), mul_zero]

def consP (r : Nat) (p : Partition) (hr : 0 < r) (hs : ∀ x ∈ p.parts, x ≤ r) : Partition :=
  ⟨r :: p.parts, by simp; exact ⟨hr,p.pos⟩, List.pairwise_cons.mpr ⟨hs,p.sorted⟩⟩

lemma cons_hit (r : Nat) (p : Partition) (hr hs) (m : Int) (k : Nat) :
    mayaHitPrefix (consP r p hr hs) m (k+1) =
      (decide ((r : Int)-1=m) || mayaHitPrefix p (m+1) k) := by
  induction k with
  | zero => simp [mayaHitPrefix, Partition.partAt, consP]
  | succ k ih =>
    rw [mayaHitPrefix, ih, mayaHitPrefix]
    have he : ((consP r p hr hs).partAt (k+1) : Int) - ((k+1 : Nat) : Int) - 1 = m ↔
      (p.partAt k : Int) - (k : Int) - 1 = m+1 := by
      simp [Partition.partAt, consP]; omega
    simp only [he]
    ac_rfl

lemma cons_bound (r : Nat) (p : Partition) (hr hs) :
    p.headBound ≤ (consP r p hr hs).headBound := by
  cases h : p.parts with
  | nil => simp [Partition.headBound, Partition.partAt, consP, h]
  | cons x xs =>
    have hx := hs x (by simp [h])
    simpa [Partition.headBound, Partition.partAt, consP, h] using hx

lemma cons_e (r : Nat) (p : Partition) (hr hs) (m : Int) :
    eDiag m (consP r p hr hs) =
      eDiag (m+1) p + (if (r : Int)-1=m then 1 else 0) - (if m = -1 then 1 else 0) := by
  have hb := cons_bound r p hr hs
  change p.headBound ≤ r at hb
  have he : mayaMem (consP r p hr hs) m =
      (decide ((r : Int)-1=m) || mayaMem p (m+1)) := by
    unfold mayaMem
    change (if m < -((p.parts.length+1 : Nat) : Int) then true else
        mayaHitPrefix (consP r p hr hs) m (p.parts.length+1)) = _
    rw [cons_hit]
    by_cases h : m+1 < -(p.parts.length : Int)
    · rw [if_pos h, if_pos (by omega : m < -((p.parts.length+1 : Nat) : Int))]
      simp
    · rw [if_neg h, if_neg (by omega : ¬ m < -((p.parts.length+1 : Nat) : Int))]
  by_cases hm : (r : Int)-1=m
  · have h2 := support p (m+1) (Or.inr (by omega))
    have h3 : 0 ≤ m := by omega
    rw [h2]
    simp [eDiag, he, hm, h3, show m ≠ -1 by omega]
  · unfold eDiag
    rw [he]
    simp only [hm, decide_false, Bool.false_or, if_false]
    split_ifs <;> omega

lemma range_delta (lo : Int) (n : Nat) (w : Int → Int) (x : Int)
    (h1 : lo ≤ x) (h2 : x < lo+n) :
    sumRange lo n (fun m => if x=m then w m else 0) = w x := by
  rw [range_fin, Finset.sum_eq_single (x-lo).toNat]
  · simp [Int.toNat_of_nonneg (show 0 ≤ x-lo by omega)]
  · intro i hi hne
    simp only [Finset.mem_range] at hi
    have : x ≠ lo+(i : Int) := by
      intro h; apply hne; omega
    simp [this]
  · simp only [Finset.mem_range]
    omega

lemma rows_shift (g : Int → Int) (i : Nat) (l : List Nat) :
    rowsContentSum g (i+1) l = rowsContentSum (fun m => g (m-1)) i l := by
  have hr (r : Nat) (i : Nat) :
    rowContentSum g (i+1) r = rowContentSum (fun m => g (m-1)) i r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      simp [rowContentSum, ih]; congr 1; omega
  induction l generalizing i with
  | nil => rfl
  | cons r rs ih => simp [rowsContentSum, hr, ih]

lemma row_tel (g w : Int → Int) (h : ∀ m, w m - w (m-1) = g m)
    (n : Nat) : rowContentSum g 0 n = w ((n : Int)-1) - w (-1) := by
  induction n with
  | zero => simp [rowContentSum]
  | succ n ih =>
    simp only [rowContentSum, ih, Nat.cast_zero, sub_zero, Nat.cast_succ]
    rw [show (n : Int)+1-1 = n by omega]
    have hh := h n
    omega

lemma content_formula (p : Partition) (w g : Int → Int) (h : ∀ m, w m - w (m-1) = g m) :
    contentSum g p = linearDiagOp w p := by
  obtain ⟨l,hp,hs⟩ := p
  induction l generalizing w g with
  | nil => simp [contentSum, linearDiagOp, Partition.headBound, Partition.partAt, rowsContentSum, sumRange]
  | cons r rs ih =>
    let p : Partition := ⟨rs, fun x hx => hp x (by simp [hx]), (List.pairwise_cons.mp hs).2⟩
    have hr := hp r (by simp)
    have hsr := (List.pairwise_cons.mp hs).1
    let q := consP r p hr hsr
    change contentSum g q = linearDiagOp w q
    have hb := cons_bound r p hr hsr
    change p.headBound ≤ r at hb
    have hi := ih (fun m => w (m-1)) (fun m => g (m-1)) (by
      intro m; exact h (m-1)) p.pos p.sorted
    have inv := invariant (fun m => w (m-1)) p (-(p.parts.length : Int)) (p.parts.length+1+r)
      (by omega) (by omega)
    change rowContentSum g 0 r + rowsContentSum g 1 p.parts =
      sumRange (-(p.parts.length+1 : Int)) (p.parts.length+1+r) (fun m => w m * eDiag m q)
    rw [row_tel g w h, rows_shift]
    change w ((r : Int)-1) - w (-1) + contentSum (fun m => g (m-1)) p = _
    rw [hi, ← inv]
    dsimp only [q]
    simp only [range_fin, cons_e, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 := range_delta (-(p.parts.length+1 : Int)) (p.parts.length+1+r) w ((r : Int)-1) (by omega) (by omega)
    have h2 := range_delta (-(p.parts.length+1 : Int)) (p.parts.length+1+r) w (-1) (by omega) (by omega)
    simp only [range_fin] at h1 h2
    simp only [mul_ite, mul_one, mul_zero]
    rw [h1]
    simp_rw [eq_comm (a := -1)] at h2
    rw [h2]
    have eq1 : ∀ i : Nat, -(p.parts.length+1 : Int)+(i : Int)+1 = -(p.parts.length : Int)+(i : Int) := by intro; omega
    have eq2 : ∀ i : Nat, -(p.parts.length : Int)+(i : Int)-1 = -(p.parts.length+1 : Int)+(i : Int) := by intro; omega
    simp_rw [eq1, eq2]
    ring

lemma content_const (c : Int) (p : Partition) :
    contentSum (fun _ => c) p = c * (p.size : Int) := by
  have hr (i n : Nat) : rowContentSum (fun _ => c) i n = c * (n : Int) := by
    induction n with
    | zero => simp [rowContentSum]
    | succ n ih => simp [rowContentSum, ih, Nat.cast_succ, mul_add]
  have hs (l : List Nat) (i : Nat) : rowsContentSum (fun _ => c) i l = c * (listSum l : Int) := by
    induction l generalizing i with
    | nil => simp [rowsContentSum, listSum]
    | cons r rs ih => simp [rowsContentSum, hr, ih, listSum, Nat.cast_add, mul_add]
  exact hs p.parts 0

lemma frob_diff (m : Int) : wFrob m - wFrob (m-1) = m := by
  unfold wFrob
  rw [show m*(m+1) = (m-1)*(m-1+1) + m*2 by ring, Int.add_mul_ediv_right _ _ (by decide)]
  omega

lemma sq_diff (m : Int) : wSq m - wSq (m-1) = m*m := by
  unfold wSq
  rw [show m*(m+1)*(2*m+1) = (m-1)*(m-1+1)*(2*(m-1)+1) + (m*m)*6 by ring,
    Int.add_mul_ediv_right _ _ (by decide)]
  omega

lemma sq_mod (m : Int) : m*m % 2 = m % 2 := by
  rw [Int.mul_emod]
  have h : 0 ≤ m%2 := Int.emod_nonneg _ (by decide)
  have h' : m%2 < 2 := Int.emod_lt_of_pos _ (by decide)
  interval_cases (m%2) <;> decide

lemma even_product (m : Int) : m*(m-1) % 2 = 0 := by
  rw [Int.mul_emod]
  by_cases h : m%2=0
  · simp [h]
  · have h' : (m-1)%2=0 := by omega
    simp [h']

lemma content_mod (p : Partition) : s2Op p % 2 = f2Op p % 2 := by
  have hr (i n : Nat) : rowContentSum (fun m => m*m) i n % 2 =
      rowContentSum id i n % 2 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [rowContentSum, id_eq]
      have hh := sq_mod ((n : Int)-i)
      omega
  have hs (l : List Nat) (i : Nat) : rowsContentSum (fun m => m*m) i l % 2 =
      rowsContentSum id i l % 2 := by
    induction l generalizing i with
    | nil => rfl
    | cons r rs ih =>
      simp only [rowsContentSum]
      have h1 := hr i r
      have h2 := ih (i+1)
      omega
  exact hs p.parts 0

lemma identities (p : Partition) :
    2 * f3Op p = 2 * s2Op p - (p.size : Int) * ((p.size : Int) - 1) ∧
    2 * f22Op p = f2Op p * f2Op p - 3 * s2Op p + (p.size : Int) * ((p.size : Int) - 1) ∧
    f2Op p * f2Op p = (p.size : Int) * ((p.size : Int) - 1) / 2 + 3 * f3Op p + 2 * f22Op p := by
  have h1 := sq_mod (f2Op p)
  have h2 := content_mod p
  have h3 := even_product (p.size : Int)
  unfold f3Op f22Op
  omega

def primitive (g : Int → Int) : Int → Int
  | .ofNat n => sumRange 0 (n+1) g
  | .negSucc n => -sumRange 0 n (fun m => g (-m-1))

lemma primitive_diff (g : Int → Int) (m : Int) :
    primitive g m - primitive g (m-1) = g m := by
  cases m with
  | ofNat n =>
    cases n with
    | zero =>
      change primitive g (Int.ofNat 0) - primitive g (Int.negSucc 0) = g 0
      simp [primitive, sumRange]
    | succ n =>
      change primitive g (↑(n+1 : Nat)) - primitive g ((↑(n+1 : Nat) : Int)-1) = g ↑(n+1 : Nat)
      rw [show ((↑(n+1 : Nat) : Int)-1) = (n : Int) by omega]
      simp [primitive, sumRange]
  | negSucc n =>
    rw [show Int.negSucc n - 1 = Int.negSucc (n+1) by omega]
    simp [primitive, sumRange, Int.negSucc_eq]
    congr 1; omega

lemma content_alg (g : Int → Int) : InDiagAlgebra (fun p => contentSum g p) := by
  rw [show (fun p => contentSum g p) = linearDiagOp (primitive g) from
    funext (fun p => content_formula p _ _ (primitive_diff g))]
  exact InDiagAlgebra.linear _

lemma size_alg : InDiagAlgebra (fun p => (p.size : Int)) := by
  simpa only [content_const, one_mul] using content_alg (fun _ => 1)

lemma f2_alg : InDiagAlgebra f2Op := content_alg _
lemma s2_alg : InDiagAlgebra s2Op := content_alg _

lemma product_alg : InDiagAlgebra (fun p => (p.size : Int)*((p.size : Int)-1)) := by
  simpa only [sub_eq_add_neg] using InDiagAlgebra.mul size_alg (InDiagAlgebra.add size_alg (InDiagAlgebra.const (-1)))

lemma f3_alg : InDiagAlgebra (fun p => 2 * f3Op p) := by
  simp_rw [(identities _).1]
  exact InDiagAlgebra.add (InDiagAlgebra.mul (InDiagAlgebra.const 2) s2_alg) (InDiagAlgebra.neg product_alg)

lemma f22_alg : InDiagAlgebra (fun p => 2 * f22Op p) := by
  simp_rw [(identities _).2.1]
  exact InDiagAlgebra.add (InDiagAlgebra.add (InDiagAlgebra.mul f2_alg f2_alg)
    (InDiagAlgebra.neg (InDiagAlgebra.mul (InDiagAlgebra.const 3) s2_alg))) product_alg

def mkP (l : List Nat) (h : ∀ p ∈ l, 0 < p) (h' : l.Pairwise (· ≥ ·)) : Partition :=
  ⟨l,h,h'⟩

def a : Partition := mkP [3,2,2,1] (by decide) (by decide)
def b : Partition := mkP [4,3,1] (by decide) (by decide)
def c : Partition := mkP [2,2,2,2] (by decide) (by decide)
def d : Partition := mkP [4,4] (by decide) (by decide)

lemma rel8 (m : Int) : eDiag m a + eDiag m b = eDiag m c + eDiag m d := by
  by_cases h : -4 ≤ m ∧ m < 4
  · obtain ⟨hl,hu⟩ := h
    interval_cases m <;> decide
  · have h' (p : Partition) (h1 : p.parts.length ≤ 4) (h2 : p.headBound ≤ 4) :
        eDiag m p = 0 := support p m (by omega)
    rw [h' a (by decide) (by decide), h' b (by decide) (by decide),
      h' c (by decide) (by decide), h' d (by decide) (by decide)]

lemma lin8 (w : Int → Int) :
    linearDiagOp w a + linearDiagOp w b = linearDiagOp w c + linearDiagOp w d := by
  have h (p : Partition) (hl : p.parts.length ≤ 4) (hr : p.headBound ≤ 4) :=
    invariant w p (-4) 8 (by omega) (by omega)
  rw [← h a (by decide) (by decide), ← h b (by decide) (by decide),
    ← h c (by decide) (by decide), ← h d (by decide) (by decide)]
  simp only [range_fin, ← Finset.sum_add_distrib, ← mul_add, rel8]

def u : Partition := mkP [2] (by decide) (by decide)
def v : Partition := mkP [1,1] (by decide) (by decide)
def z : Partition := mkP [2,2] (by decide) (by decide)

lemma rel4 (m : Int) : eDiag m z = eDiag m u + eDiag m v := by
  by_cases h : -2 ≤ m ∧ m < 2
  · obtain ⟨hl,hu⟩ := h
    interval_cases m <;> decide
  · have h' (p : Partition) (h1 : p.parts.length ≤ 2) (h2 : p.headBound ≤ 2) :
        eDiag m p = 0 := support p m (by omega)
    rw [h' u (by decide) (by decide), h' v (by decide) (by decide), h' z (by decide) (by decide)]
    decide

end OMA.P_mo_310829

open OMA.P_mo_310829

theorem OMA.solution : type_of% @OMA.S_mo_310829.main := by
  refine ⟨⟨invariant, ?_, fun g w h p => content_formula p w g h, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨identities, f3_alg, f22_alg, ?_⟩, ?_⟩
  · intro p
    constructor
    · rw [← content_formula p wCharge (fun _ => 0) (by simp [wCharge]), content_const, zero_mul]
    · rw [← content_formula p wEnergy2 (fun _ => 2) (by intro m; unfold wEnergy2; ring), content_const]
  · intro p
    exact ⟨content_formula p _ _ frob_diff, content_formula p _ _ sq_diff⟩
  · refine ⟨a,b,c,d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rel8, ?_⟩ <;>
      first | decide | (intro h; have := congrArg OMA.S_mo_310829.Partition.parts h; exact (by decide : _ ≠ _) this)
  · intro w c0
    have h := lin8 w
    have ha : f22Op a = 6 := by decide
    have hb : f22Op b = 6 := by decide
    have hc : f22Op c = 30 := by decide
    have hd : f22Op d = 30 := by decide
    constructor <;> intro h'
    all_goals
      have h1 := h' a (by decide)
      have h2 := h' b (by decide)
      have h3 := h' c (by decide)
      have h4 := h' d (by decide)
      omega
  · refine ⟨u,v,z, ?_, ?_, ?_, ?_, rel4, ?_, ?_, ?_⟩ <;>
      first | decide | (intro h; have := congrArg OMA.S_mo_310829.Partition.parts h; exact (by decide : _ ≠ _) this)
  · intro r
    exact ⟨primitive _, fun p => content_formula p _ _ (primitive_diff _), content_alg _⟩
  · refine ⟨mkP [4] (by decide) (by decide), mkP [3,1] (by decide) (by decide), z,
      mkP [2,1,1] (by decide) (by decide), mkP [1,1,1,1] (by decide) (by decide), ?_⟩
    repeat' apply And.intro
    all_goals first | decide | (intro h; have := congrArg OMA.S_mo_310829.Partition.parts h; exact (by decide : _ ≠ _) this)
