import OMAStatements.S_oeis_a324480

open OMA.S_oeis_a324480 Filter
open Finset hiding val
namespace OMA.AxisProof

lemma tab_len (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

lemma val_now (k : ℕ) : val k = next (tab k) := by
  simp [val, tab, List.getD, tab_len]

lemma val_old (j n : ℕ) (h : j < n) : (tab n).getD j 0 = val j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : j = n
    · subst j; rfl
    · have hj : j < n := by omega
      have hj' : j < (tab n).length := by simpa [tab_len] using hj
      rw [tab, ← ih hj]
      simp [List.getD, List.getElem?_append, hj']

lemma allowed (L : List ℕ) : {m : ℕ | ∀ j < L.length, SameLine (pos j) (pos L.length) → L.getD j 0 ≠ m}.Nonempty := by
  refine ⟨L.sum + 1, fun j hj _ he => ?_⟩
  have hm : L.getD j 0 ∈ L := by simp [List.getD, List.getElem?_eq_getElem hj]
  have hh := List.le_sum_of_mem hm
  omega

lemma excludes {i j : ℕ} (h : j < i) (ha : SameLine (pos j) (pos i)) : val j ≠ val i := by
  have hh := Nat.sInf_mem (allowed (tab i))
  change ∀ j < (tab i).length, SameLine (pos j) (pos (tab i).length) → (tab i).getD j 0 ≠ next (tab i) at hh
  simpa only [tab_len, val_old j i h, ← val_now i] using hh j (by simpa [tab_len] using h) (by simpa [tab_len] using ha)

lemma blocks {i m : ℕ} (h : m < val i) : ∃ j < i, val j = m ∧ SameLine (pos j) (pos i) := by
  classical
  rw [val_now] at h
  have hn := Nat.notMem_of_lt_sInf h
  simp only [Set.mem_ofPred_eq, tab_len, not_forall, not_not] at hn
  obtain ⟨j,hj,ha,he⟩ := hn
  exact ⟨j,hj,(val_old j i hj).symm.trans he,ha⟩

lemma same {i j : ℕ} (hi : val i = val j) (ha : SameLine (pos i) (pos j)) : i = j := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact excludes h ha hi
  · apply excludes h _ hi.symm
    rcases ha with e | e | e | e
    · exact Or.inl e.symm
    · exact Or.inr (Or.inl e.symm)
    · exact Or.inr (Or.inr (Or.inl e.symm))
    · exact Or.inr (Or.inr (Or.inr e.symm))

lemma moves_succ (r : ℕ) : moves (r+1) = moves r ++ List.replicate (r/2+1) (dir r) := by
  simp [moves, List.range_succ]

abbrev ml (r : ℕ) := (moves r).length
abbrev ms (r : ℕ) := (moves r).sum

lemma len_succ (r : ℕ) : ml (r+1) = ml r + (r/2+1) := by
  unfold ml
  simp [moves_succ]

lemma sum_succ (r : ℕ) : ms (r+1) = ms r + (r/2+1) • dir r := by
  unfold ms
  rw [moves_succ, List.sum_append, List.sum_replicate]

lemma len_ge (r : ℕ) : r ≤ ml r := by
  induction r with
  | zero => omega
  | succ r ih => rw [len_succ]; omega

lemma take_stable {r s k : ℕ} (hrs : r ≤ s) (hk : k ≤ ml r) : (moves s).take k = (moves r).take k := by
  induction s, hrs using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    have he := congrArg List.length ih
    simp only [List.length_take, min_eq_left hk] at he
    have hh : k ≤ (moves s).length := by omega
    rw [moves_succ, List.take_append_of_le_length hh, ih]

lemma run_pos {r k : ℕ} (h₁ : ml r ≤ k) (h₂ : k ≤ ml (r+1)) :
    pos k = ms r + (k - ml r) • dir r := by
  have h := len_ge r
  have hd : k - ml r ≤ r/2+1 := by rw [len_succ] at h₂; omega
  unfold pos
  rw [take_stable (r := r+1) (by omega) h₂, moves_succ, List.take_append,
    List.take_of_length_le h₁, List.take_replicate, min_eq_left hd,
    List.sum_append, List.sum_replicate]

lemma dir_cycle (r : ℕ) : dir (4*r) = (1,0) ∧ dir (4*r+1) = (0,1) ∧ dir (4*r+2) = (-1,0) ∧ dir (4*r+3) = (0,-1) := by
  unfold dir
  have h₀ : (4*r)%4 = 0 := by omega
  have h₁ : (4*r+1)%4 = 1 := by omega
  have h₂ : (4*r+2)%4 = 2 := by omega
  have h₃ : (4*r+3)%4 = 3 := by omega
  simp [h₀,h₁,h₂,h₃]

lemma cycle_succ (r : ℕ) :
    ml (4*r+1) = ml (4*r) + (2*r+1) ∧
    ml (4*r+2) = ml (4*r+1) + (2*r+1) ∧
    ml (4*r+3) = ml (4*r+2) + (2*r+2) ∧
    ml (4*r+4) = ml (4*r+3) + (2*r+2) := by
  have h₁ := len_succ (4*r)
  have h₂ := len_succ (4*r+1)
  have h₃ := len_succ (4*r+2)
  have h₄ := len_succ (4*r+3)
  change ml (4*r+2) = _ at h₂
  change ml (4*r+3) = _ at h₃
  change ml (4*r+4) = _ at h₄
  exact ⟨by omega, by omega, by omega, by omega⟩

lemma cycle_sum (r : ℕ) :
    ms (4*r+1) = ms (4*r) + (2*r+1) • (1,0) ∧
    ms (4*r+2) = ms (4*r+1) + (2*r+1) • (0,1) ∧
    ms (4*r+3) = ms (4*r+2) + (2*r+2) • (-1,0) ∧
    ms (4*r+4) = ms (4*r+3) + (2*r+2) • (0,-1) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := dir_cycle r
  have e₀ : 4*r/2+1 = 2*r+1 := by omega
  have e₁ : (4*r+1)/2+1 = 2*r+1 := by omega
  have e₂ : (4*r+2)/2+1 = 2*r+2 := by omega
  have e₃ : (4*r+3)/2+1 = 2*r+2 := by omega
  exact ⟨by simpa only [h₀,e₀] using sum_succ (4*r), by simpa only [h₁,e₁] using sum_succ (4*r+1),
    by simpa only [h₂,e₂] using sum_succ (4*r+2), by simpa only [h₃,e₃] using sum_succ (4*r+3)⟩

lemma cycle_start (r : ℕ) : ml (4*r) = 4*r^2+2*r ∧ ms (4*r) = (-(r:ℤ),-(r:ℤ)) := by
  induction r with
  | zero => exact ⟨rfl,rfl⟩
  | succ r ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := cycle_succ r
    obtain ⟨e₁,e₂,e₃,e₄⟩ := cycle_sum r
    rw [show 4*(r+1) = 4*r+4 by omega, h₄,h₃,h₂,h₁,ih.1,e₄,e₃,e₂,e₁,ih.2]
    constructor
    · ring
    · simp [Prod.ext_iff]; ring

lemma shell (p k : ℕ) (hk : (2*p+1)^2 ≤ k) (hk' : k < (2*p+1)^2+8*(p+1)) :
    let r : ℤ := (p : ℤ)+1
    let t : ℤ := (k : ℤ)- (2*(p:ℤ)+1)^2
    pos k = if t < 2*r then (r,1-r+t) else if t < 4*r then (3*r-1-t,r)
      else if t < 6*r then (-r,5*r-1-t) else (t-7*r+1,-r) := by
  dsimp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cycle_succ p
  obtain ⟨e₁,e₂,e₃,_⟩ := cycle_sum p
  obtain ⟨-,d₁,d₂,d₃⟩ := dir_cycle p
  have d₄ := (dir_cycle (p+1)).1
  obtain ⟨a,b⟩ := cycle_start p
  have a₁ : ml (4*p+1) = (2*p+1)^2 := by rw [h₁,a]; ring
  have h₅ := (cycle_succ (p+1)).1
  rw [show 4*p+4 = 4*(p+1) by omega] at h₄
  have he : (((2*p+1)^2 : ℕ) : ℤ) = (2*(p:ℤ)+1)^2 := by push_cast; rfl
  split_ifs with t₁ t₂ t₃
  · have l : ml (4*p+1) ≤ k := by omega
    have u : k ≤ ml (4*p+1+1) := by change k ≤ ml (4*p+2); omega
    rw [run_pos l u,d₁,e₁,b]
    simp [Prod.ext_iff, Nat.cast_sub l]
    omega
  · have l : ml (4*p+2) ≤ k := by omega
    have u : k ≤ ml (4*p+2+1) := by change k ≤ ml (4*p+3); omega
    rw [run_pos l u,d₂,e₂,e₁,b]
    simp [Prod.ext_iff, Nat.cast_sub l]
    omega
  · have l : ml (4*p+3) ≤ k := by omega
    have u : k ≤ ml (4*p+3+1) := by rw [show 4*p+3+1 = 4*(p+1) by omega]; omega
    rw [run_pos l u,d₃,e₃,e₂,e₁,b]
    simp [Prod.ext_iff, Nat.cast_sub l]
    omega
  · have l : ml (4*(p+1)) ≤ k := by omega
    have u : k ≤ ml (4*(p+1)+1) := by omega
    rw [run_pos l u,d₄,(cycle_start (p+1)).2]
    simp [Prod.ext_iff, Nat.cast_sub l]
    omega

def rad (i : ℕ) : ℤ := ((i.sqrt + 1) / 2 : ℕ)
def off (i : ℕ) : ℤ := (i : ℤ) - (2 * rad i - 1)^2

lemma rad_pos {i : ℕ} (hi : i ≠ 0) : 0 < rad i := by
  have h : 1 ≤ i.sqrt := Nat.le_sqrt'.mpr (by norm_num; omega)
  unfold rad
  omega

lemma off_range {i : ℕ} (hi : i ≠ 0) : 0 ≤ off i ∧ off i < 8 * rad i := by
  have h₁ := Nat.sqrt_le' i
  have h₂ := Nat.lt_succ_sqrt' i
  have h₃ := rad_pos hi
  let s : ℤ := i.sqrt
  have hs : 0 ≤ s := by positivity
  have hlo : 2 * rad i - 1 ≤ s := by unfold rad s; omega
  have hhi : s + 1 ≤ 2 * rad i + 1 := by unfold rad s; omega
  have hlop : (2 * rad i - 1)^2 ≤ s^2 := by gcongr; omega
  have hhip : (s + 1)^2 ≤ (2 * rad i + 1)^2 := by gcongr
  have h₁' : s^2 ≤ (i : ℤ) := by dsimp [s]; exact_mod_cast h₁
  have h₂' : (i : ℤ) < (s + 1)^2 := by dsimp [s]; exact_mod_cast h₂
  unfold off
  constructor <;> nlinarith

lemma piece {i : ℕ} (hi : i ≠ 0) : pos i =
    if off i < 2 * rad i then (rad i, 1 - rad i + off i)
    else if off i < 4 * rad i then (3 * rad i - 1 - off i, rad i)
    else if off i < 6 * rad i then (-rad i, 5 * rad i - 1 - off i)
    else (off i - 7 * rad i + 1, -rad i) := by
  let p := (i.sqrt+1)/2-1
  have hr : rad i = (p : ℤ)+1 := by
    have h := rad_pos hi
    unfold rad at h ⊢
    dsimp [p]
    omega
  have ht : off i = (i : ℤ)-(2*(p:ℤ)+1)^2 := by
    rw [off,hr,show 2*((p:ℤ)+1)-1 = 2*(p:ℤ)+1 by ring]
  obtain ⟨lo,up⟩ := off_range hi
  rw [ht] at lo
  rw [ht,hr] at up
  have hlo : (2*(p:ℤ)+1)^2 ≤ i := by omega
  have hhi : (i:ℤ) < (2*(p:ℤ)+1)^2+8*((p:ℤ)+1) := by omega
  rw [hr,ht]
  exact shell p i (by exact_mod_cast hlo) (by exact_mod_cast hhi)

abbrev px (j : ℕ) := (pos j).1
abbrev py (j : ℕ) := (pos j).2
abbrev ds (j : ℕ) := px j + py j

lemma pos_zero : pos 0 = (0,0) := rfl

lemma point_box (i : ℕ) : |px i| ≤ rad i ∧ |py i| ≤ rad i := by
  change |(pos i).1| ≤ rad i ∧ |(pos i).2| ≤ rad i
  by_cases hi : i = 0
  · subst i; simp [pos_zero, rad]
  have hh := off_range hi
  have hp := rad_pos hi
  rw [piece hi]
  split_ifs <;> simp only [abs_le, and_assoc] <;> omega

def axisIndex (x : ℤ) : ℕ :=
  if x = 0 then 0 else (2*x.natAbs-1)^2 + (if 0 < x then x.natAbs-1 else 5*x.natAbs-1)

lemma axis_geo (x : ℤ) : pos (axisIndex x) = (x,0) ∧ rad (axisIndex x) = |x| ∧
    (0 < x → off (axisIndex x) = |x| - 1) ∧ (x < 0 → off (axisIndex x) = 5 * |x| - 1) := by
  by_cases hx : x = 0
  · subst x; simp [axisIndex, pos_zero, rad]
  let r := x.natAbs
  let t := if 0 < x then r - 1 else 5 * r - 1
  have hr : 0 < r := by unfold r; omega
  have hax : (r : ℤ) = |x| := Int.natCast_natAbs x
  have ht : t < 8 * r := by unfold t; split <;> omega
  have hindex : axisIndex x = (2*r-1)^2+t := by simp [axisIndex,hx,r,t]
  have hb : 0 < 2*r-1 := by omega
  have ee : ((2*r-1 : ℕ) : ℤ) = 2*(r:ℤ)-1 := by omega
  have hd : (2*r-1)^2 + 8*r = (2*r+1)^2 := by
    zify
    rw [ee]
    ring
  have hslo : 2*r-1 ≤ (axisIndex x).sqrt := Nat.le_sqrt'.mpr (by rw [hindex]; omega)
  have hshi : (axisIndex x).sqrt < 2*r+1 := Nat.sqrt_lt'.mpr (by rw [hindex,← hd]; omega)
  have hrad : rad (axisIndex x) = r := by unfold rad; omega
  have hi : axisIndex x ≠ 0 := by
    have hbb : 0 < (2*r-1)^2 := pow_pos hb 2
    omega
  have hoff : off (axisIndex x) = t := by
    unfold off
    rw [hrad,hindex]
    simp only [Nat.cast_add,Nat.cast_pow,ee]
    ring
  rw [piece hi,hrad,hoff,← hax]
  by_cases hs : 0 < x
  · have he : (t : ℤ) = (r : ℤ)-1 := by simp [t,hs]; omega
    rw [he, if_pos (by omega)]
    rw [abs_of_pos hs] at hax
    simp only [Prod.mk.injEq]
    exact ⟨⟨hax, by ring⟩, trivial, fun _ => trivial, fun hc => (not_lt_of_gt hs hc).elim⟩
  · have he : (t : ℤ) = 5*(r : ℤ)-1 := by simp [t,hs]; omega
    rw [he, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [abs_of_neg (show x < 0 by omega)] at hax
    simp only [Prod.mk.injEq]
    exact ⟨⟨by linarith only [hax], sub_self _⟩, trivial, fun hc => (hs hc).elim, fun _ => trivial⟩

lemma rad_mono {j k : ℕ} (h : j ≤ k) : rad j ≤ rad k := by
  unfold rad
  have := Nat.sqrt_le_sqrt h
  omega

lemma rad_lt_square {R j : ℕ} : rad j ≤ (R:ℤ) ↔ j < (2*R+1)^2 := by
  rw [← Nat.sqrt_lt']
  unfold rad
  omega

lemma inject_axis : Function.Injective (fun x : ℤ => val (axisIndex x)) := by
  intro x y h
  have e := same h (Or.inr (Or.inl (by rw [(axis_geo x).1,(axis_geo y).1])))
  have := congrArg px e
  simpa only [px,(axis_geo x).1,(axis_geo y).1] using this

def far (a b : ℤ) : ℤ := if 0 < a then |a|+|b| else -(|a|+|b|)
def col (a b : ℤ) : Prop := |b| < |a| ∧ |a+b| = |a|-|b|
instance (a b : ℤ) : Decidable (col a b) := inferInstanceAs (Decidable (_ ∧ _))
def reach (a b : ℤ) : Finset ℤ := insert (far a b) (if col a b then {a} else ∅)

lemma col_early {j : ℕ} {x : ℤ} (h : j < axisIndex x) (hx₀ : x ≠ 0) (hx : px j = x) :
    (0 < x ∧ py j < 0) ∨ (x < 0 ∧ 0 < py j) := by
  have hr := (axis_geo x).2.1
  have hrj := (rad_mono h.le).trans_eq hr
  have hb : |px j| ≤ rad j := (point_box j).1
  have he : rad j = |x| := le_antisymm hrj (hx ▸ hb)
  have ho : off j < off (axisIndex x) := by unfold off; rw [he,hr]; omega
  have hj : j ≠ 0 := by intro h0; subst j; exact hx₀ hx.symm
  unfold px at hx
  unfold py
  rcases lt_or_gt_of_ne hx₀ with hneg | hpos
  · have hoo := (axis_geo x).2.2.2 hneg
    rw [abs_of_neg hneg] at he hoo
    rw [piece hj] at hx ⊢
    split_ifs at hx ⊢ <;> simp only at hx ⊢ <;> omega
  · have hoo := (axis_geo x).2.2.1 hpos
    rw [abs_of_pos hpos] at he hoo
    rw [piece hj] at hx ⊢
    split_ifs at hx ⊢ <;> simp only at hx ⊢ <;> omega

lemma col_of_box {a b : ℤ} (h : |b| ≤ |a|) (hs : a+b ≠ 0)
    (hsg : (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)) : col a b := by
  unfold col
  rcases hsg with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [abs_of_neg hb, abs_of_pos ha] at h
    have he : 0 < a+b := by omega
    rw [abs_of_pos ha,abs_of_neg hb,abs_of_pos he]
    omega
  · rw [abs_of_pos hb, abs_of_neg ha] at h
    have he : a+b < 0 := by omega
    rw [abs_of_neg ha,abs_of_pos hb,abs_of_neg he]
    omega

lemma diag_far {a b x : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (h₁ : |a| ≤ |x|) (h₂ : |b| ≤ |x|)
    (h : a-b=x ∨ a+b=x) : x = far a b := by
  by_cases hpa : 0 < a <;> by_cases hpb : 0 < b <;> by_cases hpx : 0 ≤ x <;>
    simp only [far,hpa,if_true,if_false] <;>
    (first | rw [abs_of_pos hpa] at h₁ ⊢ | rw [abs_of_neg (show a < 0 by omega)] at h₁ ⊢) <;>
    (first | rw [abs_of_pos hpb] at h₂ ⊢ | rw [abs_of_neg (show b < 0 by omega)] at h₂ ⊢) <;>
    (first | rw [abs_of_nonneg hpx] at h₁ h₂ | rw [abs_of_neg (show x < 0 by omega)] at h₁ h₂) <;>
    omega

lemma geometry {j : ℕ} {x : ℤ} (h : j < axisIndex x)
    (ha : SameLine (pos j) (pos (axisIndex x)))
    (hn : px j ≠ 0) (hy : py j ≠ 0) (hs : ds j ≠ 0) : x ∈ reach (px j) (py j) := by
  have hrj := (rad_mono h.le).trans_eq (axis_geo x).2.1
  have hbox := point_box j
  have hb₁ : |px j| ≤ |x| := hbox.1.trans hrj
  have hb₂ : |py j| ≤ |x| := hbox.2.trans hrj
  rw [(axis_geo x).1] at ha
  simp only [SameLine, sub_zero, add_zero] at ha
  rcases ha with hx | hx | hx
  · change px j = x at hx
    have hb : |py j| ≤ |px j| := by rw [hx]; exact hb₂
    have hx₀ : x ≠ 0 := by rw [← hx]; exact hn
    have hh := col_early h hx₀ hx
    rw [← hx] at hh
    have hc := col_of_box hb hs hh
    exact mem_insert_of_mem (by rw [if_pos hc]; simpa using hx.symm : x ∈ if col (px j) (py j) then {px j} else ∅)
  · exact (hy hx).elim
  · have hf := diag_far hn hy hb₁ hb₂ hx
    unfold reach
    rw [hf]
    exact mem_insert_self _ _

lemma small_axis (m : ℕ) : ∃ K : ℕ, ∀ x : ℤ, (K : ℤ) < |x| → m ≤ val (axisIndex x) := by
  induction m with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨K,hK⟩ := ih
    by_cases h : ∃ a : ℤ, val (axisIndex a) = m
    · obtain ⟨a,ha⟩ := h
      refine ⟨max K a.natAbs, fun x hx => ?_⟩
      have hk : (K : ℤ) < |x| := by omega
      have hm := hK x hk
      have hn : val (axisIndex x) ≠ m := by
        intro h'
        have hh := inject_axis (h'.trans ha.symm)
        subst x
        have hh' : (a.natAbs : ℤ) ≤ (max K a.natAbs : ℕ) := by exact_mod_cast le_max_right K a.natAbs
        rw [Int.natCast_natAbs] at hh'
        exact (not_lt_of_ge hh') hx
      omega
    · exact ⟨K, fun x hx => Nat.lt_of_le_of_ne (hK x hx) (fun e => h ⟨x,e.symm⟩)⟩

lemma exceptional (m : ℕ) (v : ℕ → ℤ)
    (hv : ∀ i j, v i = v j → SameLine (pos i) (pos j)) :
    ∃ K : ℕ, ∀ (j : ℕ) (x : ℤ), (K : ℤ) < |x| → val j = m →
      py j ≠ 0 → SameLine (pos j) (x,0) → v j ≠ 0 := by
  by_cases he : ∃ j, val j = m ∧ v j = 0
  · obtain ⟨i,hi,hi'⟩ := he
    refine ⟨(px i).natAbs+(py i).natAbs, fun j x hx hj hy ha hz => ?_⟩
    have e := same (hj.trans hi.symm) (hv j i (hz.trans hi'.symm))
    subst j
    simp only [SameLine, sub_zero, add_zero] at ha
    have hh : |x| ≤ |px i|+|py i| := by
      rcases ha with e | e | e | e
      · rw [← e]; exact le_add_of_nonneg_right (abs_nonneg _)
      · exact (hy e).elim
      · rw [← e]; exact abs_sub _ _
      · rw [← e]; exact abs_add_le _ _
    rw [Nat.cast_add,Int.natCast_natAbs,Int.natCast_natAbs] at hx
    exact (not_lt_of_ge hh) hx
  · exact ⟨0, fun j _ _ hj _ _ hz => he ⟨j,hj,hz⟩⟩

lemma near_ineq {a b : ℝ} (hb : 0 < b) (h : b < a) :
    12 * (a⁻¹ + (a+b)⁻¹) ≤ a⁻¹ + 5 * b⁻¹ + 5 * (a-b)⁻¹ := by
  have ha : 0 < a := hb.trans h
  have hd : 0 < a-b := sub_pos.mpr h
  have hp : 0 < a+b := add_pos ha hb
  have id₁ : 5 * b⁻¹ + 5 * (a-b)⁻¹ = 20 * a⁻¹ + 5 * (a-2*b)^2 / (a*b*(a-b)) := by
    field_simp [ha.ne',hb.ne',hd.ne']
    ring
  have id₂ : 12 * (a⁻¹ + (a+b)⁻¹) = 20 * a⁻¹ + 4 * (a-2*b) / (a*(a+b)) := by
    field_simp [ha.ne',hp.ne']
    ring
  rw [id₂, add_assoc, id₁]
  suffices 4 * (a-2*b) / (a*(a+b)) ≤ a⁻¹ + 5 * (a-2*b)^2 / (a*b*(a-b)) by linarith
  by_cases hh : 0 ≤ a-2*b
  · have h₁ : 4 * (a-2*b) / (a*(a+b)) ≤ 4 * (a-2*b) / a^2 := by
      gcongr
      nlinarith
    have h₂ : (4*a*(a-2*b) - a^2) / a^3 ≤ 5*(a-2*b)^2 / a^3 := by
      gcongr
      nlinarith [sq_nonneg (a-2*(a-2*b)), sq_nonneg (a-2*b)]
    have h₃ : 5*(a-2*b)^2 / a^3 ≤ 5*(a-2*b)^2 / (a*b*(a-b)) := by
      have he : b*(a-b) ≤ a^2 := by nlinarith [sq_nonneg (a-2*b), sq_nonneg a]
      gcongr
      nlinarith [mul_le_mul_of_nonneg_left he ha.le]
    have he : 4 * (a-2*b) / a^2 - a⁻¹ = (4*a*(a-2*b) - a^2) / a^3 := by
      field_simp [ha.ne']
    linarith [h₁, h₂.trans h₃]
  · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans (by positivity)

lemma far_ineq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : c ≤ a+b) :
    12 * (a+b)⁻¹ ≤ a⁻¹ + 5 * b⁻¹ + 5 * c⁻¹ := by
  have hp := add_pos ha hb
  have h₁ : 5 * (a+b)⁻¹ ≤ 5*c⁻¹ := by gcongr
  have h₂ : 7 * (a+b)⁻¹ ≤ a⁻¹ + 5*b⁻¹ := by
    field_simp [ha.ne',hb.ne',hp.ne']
    nlinarith [sq_nonneg (a-b), sq_nonneg a, mul_nonneg ha.le hb.le]
  linarith

noncomputable def w (x : ℤ) : ℝ := |(x : ℝ)|⁻¹
lemma w_nonneg (x : ℤ) : 0 ≤ w x := by unfold w; positivity

lemma far_abs (a b : ℤ) : |far a b| = |a|+|b| := by
  unfold far
  split_ifs <;> simp only [abs_neg, abs_of_nonneg (add_nonneg (abs_nonneg a) (abs_nonneg b))]

lemma reach_bound (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : a+b ≠ 0) :
    12 * (∑ x ∈ reach a b, w x) ≤ w a + 5 * w b + 5 * w (a+b) := by
  have hw : w (far a b) = (|(a : ℝ)| + |(b : ℝ)|)⁻¹ := by
    unfold w
    rw [← Int.cast_abs, far_abs]
    push_cast
    rfl
  have ha' : 0 < |(a : ℝ)| := by exact abs_pos.mpr (by exact_mod_cast ha)
  have hb' : 0 < |(b : ℝ)| := by exact abs_pos.mpr (by exact_mod_cast hb)
  have hc' : 0 < |(a : ℝ) + (b : ℝ)| := by exact abs_pos.mpr (by exact_mod_cast hc)
  by_cases h : col a b
  · have hne : far a b ≠ a := by
      intro he
      have hh := far_abs a b
      rw [he] at hh
      exact hb (abs_eq_zero.mp (by omega))
    have hi : |(b : ℝ)| < |(a : ℝ)| := by exact_mod_cast h.1
    have he : |(a : ℝ)+(b : ℝ)| = |(a : ℝ)|-|(b : ℝ)| := by exact_mod_cast h.2
    have ht : reach a b = insert (far a b) {a} := by simp [reach,h]
    rw [ht,sum_insert (by simpa using hne),sum_singleton,hw,add_comm _ (w a)]
    simpa only [w,Int.cast_add,he] using near_ineq hb' hi
  · have ht : reach a b = {far a b} := by simp [reach,h]
    rw [ht,sum_singleton,hw]
    simpa only [w,Int.cast_add] using far_ineq ha' hb' hc' (abs_add_le ..)

noncomputable def interval (r : ℕ) : Finset ℤ := Icc (-(r : ℤ)) r
noncomputable def total (r : ℕ) : ℝ := ∑ x ∈ interval r, w x

lemma mem_interval {r : ℕ} {x : ℤ} : x ∈ interval r ↔ |x| ≤ (r : ℤ) := by
  rw [interval, mem_Icc, abs_le]

lemma resource (v : ℕ → ℤ) {R : ℕ} {s : Finset ℕ}
    (hv : ∀ j ∈ s, |v j| ≤ (R : ℤ)) (hi : Set.InjOn v ↑s) :
    ∑ j ∈ s, w (v j) ≤ total R := by
  classical
  rw [← sum_image hi]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => w_nonneg x)
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact mem_interval.mpr (hv j hj)

lemma unions_sum (s : Finset ℕ) (t : ℕ → Finset ℤ) :
    ∑ x ∈ s.biUnion t, w x ≤ ∑ j ∈ s, ∑ x ∈ t j, w x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [biUnion_insert, sum_insert hj]
    have e := sum_union_inter (s₁ := t j) (s₂ := s.biUnion t) (f := w)
    have h : 0 ≤ ∑ x ∈ t j ∩ s.biUnion t, w x := sum_nonneg (fun x _ => w_nonneg x)
    linarith

lemma interval_mono {r R : ℕ} (h : r ≤ R) : interval r ⊆ interval R := by
  intro x hx
  have := mem_interval.mp hx
  exact mem_interval.mpr (by omega)

lemma total_diff {r R : ℕ} (h : r ≤ R) :
    ∑ x ∈ interval R \ interval r, w x = total R - total r := by
  classical
  have he := sum_sdiff (f := w) (interval_mono h)
  unfold total
  linarith

lemma total_double {R : ℕ} (hR : 0 < R) : total (2*R) ≤ total R + 5 := by
  classical
  let t := interval (2*R) \ interval R
  have hc : (t.card : ℝ) ≤ 5 * (R : ℝ) := by
    have h₁ : t.card ≤ (interval (2*R)).card := card_le_card sdiff_subset
    have h₂ : (interval (2*R)).card = 4*R+1 := by
      simp [interval, Int.card_Icc]
      omega
    rw [h₂] at h₁
    exact_mod_cast (show t.card ≤ 5*R by omega)
  have hw : ∑ x ∈ t, w x ≤ (t.card : ℝ) * (R : ℝ)⁻¹ := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x hx
    have ha : (R : ℤ) < |x| := lt_of_not_ge (fun hh => (mem_sdiff.mp hx).2 (mem_interval.mpr hh))
    unfold w
    gcongr
    exact_mod_cast ha.le
  have h := total_diff (show R ≤ 2*R by omega)
  change ∑ x ∈ t, w x = _ at h
  have hh : (t.card : ℝ) * (R : ℝ)⁻¹ ≤ 5 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact hc
  linarith

lemma totals_large (C : ℝ) (K : ℕ) : ∃ R : ℕ, K ≤ R ∧ C < total R := by
  have he := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop C).and (eventually_ge_atTop K)
  obtain ⟨R,hr,hK⟩ := he.exists
  refine ⟨R,hK,hr.trans_le ?_⟩
  let e : ℕ ↪ ℤ := ⟨fun n => (n : ℤ)+1, by intro x y h; dsimp at h; omega⟩
  have hw : ∑ i ∈ range R, (1 / ((i : ℝ)+1)) = ∑ i ∈ (range R).map e, w i := by
    rw [sum_map]
    apply sum_congr rfl
    intro n _
    change 1 / ((n : ℝ)+1) = w ((n : ℤ)+1)
    simp [w,one_div,abs_of_nonneg (show (0 : ℝ) ≤ n+1 by positivity)]
  rw [hw]
  apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => w_nonneg x)
  intro x hx
  obtain ⟨n,hn,rfl⟩ := mem_map.mp hx
  have hi := mem_range.mp hn
  apply mem_interval.mpr
  change |(n : ℤ)+1| ≤ _
  rw [abs_of_nonneg (by positivity)]
  omega

lemma label_cover (m : ℕ) (hm : ¬ ∃ x : ℤ, ∃ k : ℕ, pos k = (x,0) ∧ val k = m) :
    ∃ K : ℕ, ∀ R : ℕ, ∀ x : ℤ, x ∈ interval R \ interval K →
      ∃ j < (2*R+1)^2, val j = m ∧ px j ≠ 0 ∧ py j ≠ 0 ∧ ds j ≠ 0 ∧ x ∈ reach (px j) (py j) := by
  have hpx : ∀ i j, px i = px j → SameLine (pos i) (pos j) := fun _ _ h => Or.inl h
  have hds : ∀ i j, ds i = ds j → SameLine (pos i) (pos j) := fun _ _ h => Or.inr (Or.inr (Or.inr h))
  obtain ⟨A,hA⟩ := small_axis m
  obtain ⟨B,hB⟩ := exceptional m px hpx
  obtain ⟨C,hC⟩ := exceptional m ds hds
  refine ⟨max A (max B C), fun R x hx => ?_⟩
  have hr := mem_interval.mp (mem_sdiff.mp hx).1
  have hk : ((max A (max B C) : ℕ) : ℤ) < |x| := lt_of_not_ge (fun hh => (mem_sdiff.mp hx).2 (mem_interval.mpr hh))
  have hml := hA x (by omega)
  obtain ⟨j,hj,hv,ha⟩ := blocks (lt_of_le_of_ne hml (fun e => hm ⟨x,axisIndex x,(axis_geo x).1,e.symm⟩))
  have hy : py j ≠ 0 := fun hy => hm ⟨px j,j,Prod.ext rfl hy,hv⟩
  have hax : SameLine (pos j) (x,0) := by simpa only [(axis_geo x).1] using ha
  have hn := hB j x (by omega) hv hy hax
  have hs := hC j x (by omega) hv hy hax
  have hjR : rad j ≤ (R : ℤ) := (rad_mono hj.le).trans ((axis_geo x).2.1.symm ▸ hr)
  exact ⟨j,rad_lt_square.mp hjR,hv,hn,hy,hs,geometry hj ha hn hy hs⟩

lemma bounded_total (m K R : ℕ) (hR : 0 < R) (hKR : K ≤ R)
    (hcov : ∀ x : ℤ, x ∈ interval R \ interval K →
      ∃ j < (2*R+1)^2, val j = m ∧ px j ≠ 0 ∧ py j ≠ 0 ∧ ds j ≠ 0 ∧ x ∈ reach (px j) (py j)) :
    total R ≤ 12 * total K + 25 := by
  classical
  let s := (range ((2*R+1)^2)).filter (fun j => val j = m ∧ px j ≠ 0 ∧ py j ≠ 0 ∧ ds j ≠ 0)
  let t := fun j => reach (px j) (py j)
  have sub : interval R \ interval K ⊆ s.biUnion t := by
    intro x hx
    obtain ⟨j,hj,hv,ha,hb,hc,ht⟩ := hcov x hx
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hv,ha,hb,hc⟩,ht⟩
  have hl := (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => w_nonneg x)).trans (unions_sum s t)
  rw [total_diff hKR] at hl
  have hc : 12 * (∑ j ∈ s, ∑ x ∈ t j, w x) ≤ ∑ j ∈ s, (w (px j) + 5*w (py j) + 5*w (ds j)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have h := (mem_filter.mp hj).2
    exact reach_bound _ _ h.2.1 h.2.2.1 h.2.2.2
  have hlab {j} (hj : j ∈ s) : val j = m := (mem_filter.mp hj).2.1
  have hbox {j} (hj : j ∈ s) : |px j| ≤ (R : ℤ) ∧ |py j| ≤ (R : ℤ) := by
    have h := rad_lt_square.mpr (mem_range.mp (mem_filter.mp hj).1)
    exact ⟨(point_box j).1.trans h,(point_box j).2.trans h⟩
  have hx := resource px (fun _ hj => (hbox hj).1) (fun _ hi _ hj e => same ((hlab hi).trans (hlab hj).symm) (Or.inl e))
  have hy := resource py (fun _ hj => (hbox hj).2) (fun _ hi _ hj e => same ((hlab hi).trans (hlab hj).symm) (Or.inr (Or.inl e)))
  have hz : ∑ j ∈ s, w (ds j) ≤ total (2*R) := by
    apply resource ds (fun j hj => ?_) (fun _ hi _ hj e => same ((hlab hi).trans (hlab hj).symm) (Or.inr (Or.inr (Or.inr e))))
    have h := abs_add_le (px j) (py j)
    have hb := hbox hj
    change |px j+py j| ≤ _
    omega
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hc
  have h2 := total_double hR
  linarith

lemma axis_exists (m : ℕ) : ∃ x : ℤ, ∃ k : ℕ, pos k = (x,0) ∧ val k = m := by
  by_contra hm
  obtain ⟨K,hK⟩ := label_cover m hm
  obtain ⟨R,hKR,hR⟩ := totals_large (12 * total K + 25) (K+1)
  have hh := bounded_total m K R (by omega) (by omega) (hK R)
  exact (not_lt_of_ge hh) hR

end OMA.AxisProof

theorem OMA.solution : type_of% @OMA.S_oeis_a324480.main := by
  intro m
  obtain ⟨x,k,hk,hv⟩ := OMA.AxisProof.axis_exists m
  refine ⟨x,⟨k,hk,hv⟩,?_⟩
  rintro y ⟨j,hj,hw⟩
  have e := OMA.AxisProof.same (hw.trans hv.symm) (Or.inr (Or.inl (by rw [hj,hk])))
  simpa only [hj,hk] using congrArg (fun n => (pos n).1) e
