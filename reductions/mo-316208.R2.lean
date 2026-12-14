import OMAStatements.S_mo_316208
import Mathlib

/-!
# Integer paths for Sun's reciprocal-square-difference conjecture

Choose a positive integer D and join a and b when the absolute difference of
their squares divides D. Give the directed edge from a to b the integer cost
D divided by that signed difference. A spanning path of cost zero gives a
solution. We found such paths for each size from 8 through 256 by changing
the order of segments in Hamilton paths. Direct rational arithmetic and a
separate kernel replay check the witnesses. The previous project reduction
by marbin2050 gave the finite cases through 27 and a desk example at 28.

For larger sizes, divide the labels into two complementary sets of sizes
floor(n/2) and ceil(n/2). Store the integer costs of paths on each side by
their endpoint adjacent to the cut. Two table entries form a solution when
their sum cancels the connecting edge. Paths on each side can be enumerated
independently. Conversely, every solution gives such a table match at its
midpoint. The factorial of n squared is always an admissible denominator.

Source: https://mathoverflow.net/questions/316208
-/

namespace OMA.R_mo_316208_R2
open OMA.S_mo_316208

/-- A finite set of integer certificates. Each allowed edge has an integral weight after scaling. -/
def H1 : Prop := ∀ n : ℕ, 29 ≤ n → n ≤ 256 →
  ∃ (D : ℕ) (l : List ℕ), 0 < D ∧ l.Perm (List.range' 1 n) ∧
    let gs := List.zipWith (fun a b : ℕ => (a:ℤ)^2-b^2) l l.tail
    (∀ g ∈ gs, g=0 ∨ g ∣ (D:ℤ)) ∧ (gs.map (fun g => (D:ℤ)/g)).sum = 0

/-- Match the endpoint costs of orderings on two complementary, half-sized sets. -/
def H2 : Prop := ∀ n : ℕ, 256 < n → ∃ (D : ℕ) (s : Finset ℕ) (a b : ℕ) (z : ℤ),
  let gap := fun x y : ℕ => (x:ℤ)^2 - (y:ℤ)^2
  let gaps := fun l : List ℕ => List.zipWith gap l l.tail
  let cost := fun l : List ℕ => ((gaps l).map (fun g => (D:ℤ)/g)).sum
  let weights := fun (first : Bool) (x : ℕ) (labels : List ℕ) =>
    (labels.permutations.filter (fun l =>
      decide ((if first then l.head? else l.getLast?) = some x) &&
        (gaps l).all (fun g => decide (g=0 ∨ g ∣ (D:ℤ))))).map cost
  let base := List.range' 1 n
  let side := fun x : ℕ => decide (x ∈ s)
  0 < D ∧ (base.filter side).length = n/2 ∧
    (gap a b = 0 ∨ gap a b ∣ (D:ℤ)) ∧ z ∈ weights false a (base.filter side) ∧
      -z - (D:ℤ)/(gap a b) ∈ weights true b (base.filter (fun x => !side x))


/-- All arithmetic here also agrees with total division when the gap is zero. -/
lemma scaled_one (D g : ℤ) (h : g=0 ∨ g ∣ D) :
    ((D/g : ℤ) : ℚ) = (D:ℚ)/g := by
  rcases h with rfl|h
  · simp
  · exact Rat.intCast_div D g h

lemma scaled_edges (D : ℤ) (gs : List ℤ) (hd : ∀ g ∈ gs, g=0 ∨ g ∣ D) :
    (((gs.map (fun g => D / g)).sum : ℤ) : ℚ) =
      (D : ℚ) * (gs.map (fun g : ℤ => 1 / (g : ℚ))).sum := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have h := hd g (by simp)
    have t : ∀ z ∈ gs, z=0 ∨ z ∣ D := fun z hz => hd z (List.mem_cons_of_mem _ hz)
    simp only [List.map_cons,List.sum_cons,Int.cast_add,ih t,scaled_one D g h,mul_add]
    ring

lemma adj_gaps (l : List ℕ) :
    adjSum l = ((List.zipWith (fun a b : ℕ => (a:ℤ)^2-b^2) l l.tail).map
      (fun g : ℤ => 1 / (g : ℚ))).sum := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b t =>
      change 1/((a:ℚ)^2-b^2) + adjSum (b::t) =
        1/((((a:ℤ)^2-b^2:ℤ):ℚ)) + _
      rw [ih]
      push_cast
      rfl

lemma scaled_path (D : ℕ) (l : List ℕ)
    (h : ∀ g ∈ List.zipWith (fun a b : ℕ => (a:ℤ)^2-b^2) l l.tail, g=0 ∨ g ∣ (D:ℤ)) :
    ((((List.zipWith (fun a b : ℕ => (a:ℤ)^2-b^2) l l.tail).map
      (fun g => (D:ℤ)/g)).sum : ℤ) : ℚ) = (D:ℚ)*adjSum l := by
  rw [adj_gaps]
  exact scaled_edges _ _ h

lemma cut_edge (l r : List ℕ) (a b : ℕ) :
    adjSum ((l ++ [a]) ++ (b::r)) =
      adjSum (l++[a]) + 1/((a:ℚ)^2-(b:ℚ)^2) + adjSum (b::r) := by
  induction l with
  | nil =>
    change 1/((a:ℚ)^2-b^2) + adjSum (b::r) =
      0 + 1/((a:ℚ)^2-b^2) + adjSum (b::r)
    rw [zero_add]
  | cons x xs ih =>
    cases xs with
    | nil =>
      change _ + (_ + adjSum (b::r)) = (_ + 0) + _ + adjSum (b::r)
      ring
    | cons y ys =>
      change 1/((x:ℚ)^2-y^2) + adjSum (((y::ys)++[a])++(b::r)) =
        (1/((x:ℚ)^2-y^2) + adjSum ((y::ys)++[a])) + _ + _
      rw [ih]
      ring

lemma of_weight (D : ℕ) (atHead : Bool) (x : ℕ) (labels : List ℕ) (z : ℤ)
    (h : z ∈ (labels.permutations.filter (fun l =>
        decide ((if atHead then l.head? else l.getLast?) = some x) &&
          (List.zipWith (fun a b : ℕ => (a:ℤ)^2-b^2) l l.tail).all
            (fun g => decide (g=0 ∨ g ∣ (D:ℤ))))).map (fun l =>
              ((List.zipWith (fun a b : ℕ => (a:ℤ)^2-b^2) l l.tail).map (fun g => (D:ℤ)/g)).sum)) :
    ∃ l, l.Perm labels ∧ (if atHead then l.head? else l.getLast?) = some x ∧
      (z:ℚ) = (D:ℚ)*adjSum l := by
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp h
  obtain ⟨hp,hc⟩ := List.mem_filter.mp hl
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  refine ⟨l,List.mem_permutations.mp hp,hc.1,?_⟩
  rw [← eq]
  exact scaled_path _ _ hc.2

lemma join_matched (n D : ℕ) (s : Finset ℕ) (a b : ℕ) (z : ℤ)
    (matchCost :
    let gap := fun x y : ℕ => (x:ℤ)^2 - (y:ℤ)^2
    let gaps := fun l : List ℕ => List.zipWith gap l l.tail
    let cost := fun l : List ℕ => ((gaps l).map (fun g => (D:ℤ)/g)).sum
    let weights := fun (first : Bool) (x : ℕ) (labels : List ℕ) =>
      (labels.permutations.filter (fun l =>
        decide ((if first then l.head? else l.getLast?) = some x) &&
          (gaps l).all (fun g => decide (g=0 ∨ g ∣ (D:ℤ))))).map cost
    let base := List.range' 1 n
    let side := fun x : ℕ => decide (x ∈ s)
    0 < D ∧ (base.filter side).length = n/2 ∧
      (gap a b = 0 ∨ gap a b ∣ (D:ℤ)) ∧ z ∈ weights false a (base.filter side) ∧
        -z - (D:ℤ)/(gap a b) ∈ weights true b (base.filter (fun x => !side x))) :
    ∃ l : List ℕ, l.Perm (List.range' 1 n) ∧ adjSum l = 0 := by
  obtain ⟨pos,_,bridge,left,right⟩ := matchCost
  let base := List.range' 1 n
  let side := fun x : ℕ => decide (x ∈ s)
  obtain ⟨u,pu,eu,wu⟩ := of_weight D false a (base.filter side) z left
  obtain ⟨v,pv,ev,wv⟩ := of_weight D true b (base.filter fun x => !side x) _ right
  obtain ⟨pre,hpre⟩ := List.getLast?_eq_some_iff.mp eu
  obtain ⟨post,hpost⟩ := List.head?_eq_some_iff.mp ev
  have pc := (pu.append pv).trans (List.filter_append_perm side base)
  refine ⟨u++v,pc,?_⟩
  have glue : adjSum (u++v) = adjSum u + 1/((a:ℚ)^2-b^2) + adjSum v := by
    rw [hpre,hpost,cut_edge]
  have edge := scaled_one (D:ℤ) ((a:ℤ)^2-b^2) bridge
  push_cast at edge wv
  rw [glue]
  have Dne : (D:ℚ) ≠ 0 := by exact_mod_cast pos.ne'
  apply (mul_eq_zero.mp (show (D:ℚ)*(adjSum u + 1/((a:ℚ)^2-b^2) + adjSum v) = 0 by
    rw [mul_add,mul_add,← wu,← wv]
    rw [mul_one_div]
    linarith)).resolve_left Dne


lemma to_weight (D : ℕ) (atHead : Bool) (x : ℕ) (labels l : List ℕ)
    (hp : l.Perm labels) (he : (if atHead then l.head? else l.getLast?) = some x)
    (hd : ∀ g ∈ List.zipWith (fun a b : ℕ => (a:ℤ)^2-b^2) l l.tail, g=0 ∨ g ∣ (D:ℤ)) :
    ((List.zipWith (fun a b : ℕ => (a:ℤ)^2-b^2) l l.tail).map (fun g => (D:ℤ)/g)).sum ∈
      (labels.permutations.filter (fun k =>
        decide ((if atHead then k.head? else k.getLast?) = some x) &&
          (List.zipWith (fun a b : ℕ => (a:ℤ)^2-b^2) k k.tail).all
            (fun g => decide (g=0 ∨ g ∣ (D:ℤ))))).map (fun k =>
              ((List.zipWith (fun a b : ℕ => (a:ℤ)^2-b^2) k k.tail).map (fun g => (D:ℤ)/g)).sum) := by
  apply List.mem_map.mpr
  refine ⟨l,List.mem_filter.mpr ⟨List.mem_permutations.mpr hp,?_⟩,rfl⟩
  simpa only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using And.intro he hd

lemma factorial_gap {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    (a:ℤ)^2-b^2=0 ∨ (a:ℤ)^2-b^2 ∣ ((n^2).factorial:ℤ) := by
  by_cases hz : (a:ℤ)^2-b^2=0
  · exact Or.inl hz
  right
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  apply Nat.dvd_factorial (Int.natAbs_pos.mpr hz)
  simpa only [Nat.cast_pow] using Int.natAbs_coe_sub_coe_le_of_le
    (Nat.pow_le_pow_left ha 2) (Nat.pow_le_pow_left hb 2)

lemma factorial_gaps (n : ℕ) (l : List ℕ) (bound : ∀ x ∈ l, x ≤ n) :
    ∀ g ∈ List.zipWith (fun a b : ℕ => (a:ℤ)^2-b^2) l l.tail,
      g=0 ∨ g ∣ ((n^2).factorial:ℤ) := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b t =>
      intro g hg
      change g ∈ ((a:ℤ)^2-b^2)::(List.zipWith (fun x y : ℕ => (x:ℤ)^2-y^2) (b::t) t) at hg
      rcases List.mem_cons.mp hg with rfl|hg
      · exact factorial_gap (bound a (by simp)) (bound b (by simp))
      · exact ih (fun x hx => bound x (List.mem_cons_of_mem _ hx)) g hg

lemma bound_of_perm {n : ℕ} {l : List ℕ} (hp : l.Perm (List.range' 1 n)) :
    ∀ x ∈ l, x ≤ n := by
  intro x hx
  obtain ⟨i,hi,eq⟩ := List.mem_range'.mp (hp.mem_iff.mp hx)
  simp only [Nat.one_mul] at eq
  omega

/-- Any solution gives an exact match of integer costs across a cut at its midpoint. -/
theorem split_needed (n : ℕ) (hn : 2 ≤ n) (l : List ℕ) (hp : l.Perm (List.range' 1 n))
    (hz : adjSum l = 0) : ∃ (D : ℕ) (s : Finset ℕ) (a b : ℕ) (z : ℤ),
  let gap := fun x y : ℕ => (x:ℤ)^2 - (y:ℤ)^2
  let gaps := fun l : List ℕ => List.zipWith gap l l.tail
  let cost := fun l : List ℕ => ((gaps l).map (fun g => (D:ℤ)/g)).sum
  let weights := fun (first : Bool) (x : ℕ) (labels : List ℕ) =>
    (labels.permutations.filter (fun l =>
      decide ((if first then l.head? else l.getLast?) = some x) &&
        (gaps l).all (fun g => decide (g=0 ∨ g ∣ (D:ℤ))))).map cost
  let base := List.range' 1 n
  let side := fun x : ℕ => decide (x ∈ s)
  0 < D ∧ (base.filter side).length = n/2 ∧
    (gap a b = 0 ∨ gap a b ∣ (D:ℤ)) ∧ z ∈ weights false a (base.filter side) ∧
      -z - (D:ℤ)/(gap a b) ∈ weights true b (base.filter (fun x => !side x)) := by
  let u := l.take (n/2)
  let v := l.drop (n/2)
  let base := List.range' 1 n
  let s := u.toFinset
  let side := fun x : ℕ => decide (x ∈ s)
  have split : u++v=l := List.take_append_drop ..
  have perm : (u++v).Perm base := split ▸ hp
  have len : l.length=n := by simpa using hp.length_eq
  have ul : u.length=n/2 := by simp only [u,List.length_take,len]; omega
  have vl : v.length=n-n/2 := by simp [v,len]
  have un : u ≠ [] := by intro h; rw [h] at ul; simp at ul; omega
  have vn : v ≠ [] := by intro h; rw [h] at vl; simp at vl; omega
  have nd : (u++v).Nodup := perm.nodup_iff.mpr (by simp [base,List.nodup_range'])
  have disj := (List.nodup_append.mp nd).2.2
  have yes (x : ℕ) (h : x ∈ u) : side x = true := by simp [side,s,h]
  have no (x : ℕ) (h : x ∈ v) : side x = false := by
    have hn : x ∉ u := fun hu => disj x hu x h rfl
    simp [side,s,hn]
  have pu : u.Perm (base.filter side) := by
    have h := perm.filter side
    rwa [List.filter_append,List.filter_eq_self.mpr yes,
      List.filter_eq_nil_iff.mpr (fun x hx => by simp [no x hx]),List.append_nil] at h
  have pv : v.Perm (base.filter fun x => !side x) := by
    have h := perm.filter (fun x => !side x)
    rwa [List.filter_append,List.filter_eq_nil_iff.mpr (fun x hx => by simp [yes x hx]),
      List.filter_eq_self.mpr (fun x hx => by simp [no x hx]),List.nil_append] at h
  let a := u.getLast un
  let b := v.head vn
  have ha : u.getLast?=some a := List.getLast?_eq_some_getLast un
  have hb : v.head?=some b := List.head?_eq_some_head vn
  obtain ⟨pre,hpre⟩ := List.getLast?_eq_some_iff.mp ha
  obtain ⟨post,hpost⟩ := List.head?_eq_some_iff.mp hb
  have eq : adjSum u + 1/((a:ℚ)^2-b^2) + adjSum v = 0 := by
    rw [← split,hpre,hpost,cut_edge] at hz
    simpa only [hpre,hpost] using hz
  have limit := bound_of_perm hp
  have bu : ∀ x ∈ u, x ≤ n := fun x hx => limit x (List.mem_of_mem_take hx)
  have bv : ∀ x ∈ v, x ≤ n := fun x hx => limit x (List.mem_of_mem_drop hx)
  let D := (n^2).factorial
  let z : ℤ := ((List.zipWith (fun x y : ℕ => (x:ℤ)^2-y^2) u u.tail).map (fun g => (D:ℤ)/g)).sum
  let w : ℤ := ((List.zipWith (fun x y : ℕ => (x:ℤ)^2-y^2) v v.tail).map (fun g => (D:ℤ)/g)).sum
  have gu := factorial_gaps n u bu
  have gv := factorial_gaps n v bv
  have br := factorial_gap (bu a (List.getLast_mem un)) (bv b (List.head_mem vn))
  have zq : (z:ℚ)=(D:ℚ)*adjSum u := scaled_path D u gu
  have wq : (w:ℚ)=(D:ℚ)*adjSum v := scaled_path D v gv
  have edge := scaled_one (D:ℤ) ((a:ℤ)^2-b^2) br
  push_cast at edge
  have eq' := congrArg (fun q : ℚ => (D:ℚ)*q) eq
  simp only [mul_add,mul_zero,mul_one_div] at eq'
  have acc : -z-(D:ℤ)/((a:ℤ)^2-b^2)=w := by
    have claim : ((-z-(D:ℤ)/((a:ℤ)^2-b^2):ℤ):ℚ)=(w:ℚ) := by
      push_cast
      rw [zq,wq,edge]
      linarith
    exact_mod_cast claim
  refine ⟨D,s,a,b,z,Nat.factorial_pos _,pu.length_eq.symm.trans ul,br,
    to_weight D false a _ u pu ha gu,?_⟩
  change -z-(D:ℤ)/((a:ℤ)^2-b^2) ∈ _
  rw [acc]
  exact to_weight D true b _ v pv hb gv

lemma table_of_solution {n : ℕ} (l : List ℕ) (hp : l.Perm (List.range' 1 n)) (hz : adjSum l = 0) :
    ∃ (D : ℕ) (l : List ℕ), 0 < D ∧ l.Perm (List.range' 1 n) ∧
      let gs := List.zipWith (fun a b : ℕ => (a:ℤ)^2-b^2) l l.tail
      (∀ g ∈ gs, g=0 ∨ g ∣ (D:ℤ)) ∧ (gs.map (fun g => (D:ℤ)/g)).sum = 0 := by
  let D := (n^2).factorial
  have divs := factorial_gaps n l (bound_of_perm hp)
  have scale := scaled_path D l divs
  rw [hz,mul_zero] at scale
  refine ⟨D,l,Nat.factorial_pos _,hp,divs,?_⟩
  exact_mod_cast scale

theorem necessary (solution : type_of% @OMA.S_mo_316208.main) : H1 ∧ H2 := by
  constructor
  · intro n lower _
    obtain ⟨l,hp,hz⟩ := solution n (by omega)
    exact table_of_solution l hp hz
  · intro n lower
    obtain ⟨l,hp,hz⟩ := solution n (by omega)
    exact split_needed n (by omega) l hp hz

lemma first_cases (n : ℕ) (lo : 8 ≤ n) (hi : n ≤ 28) :
    ∃ l : List ℕ, l.Perm (List.range' 1 n) ∧ adjSum l = 0 := by
  interval_cases n
  · exact ⟨[4,5,2,7,3,1,6,8],by decide +kernel,by decide +kernel⟩
  · exact ⟨[8,6,9,3,1,4,5,2,7],by decide +kernel,by decide +kernel⟩
  · exact ⟨[10,8,7,2,3,9,6,4,1,5],by decide +kernel,by decide +kernel⟩
  · exact ⟨[1,3,5,4,6,2,10,8,7,11,9],by decide +kernel,by decide +kernel⟩
  · exact ⟨[5,7,8,6,9,12,2,1,3,4,11,10],by decide +kernel,by decide +kernel⟩
  · exact ⟨[12,8,10,2,7,13,5,11,9,6,4,1,3],by decide +kernel,by decide +kernel⟩
  · exact ⟨[12,8,2,10,14,6,4,5,3,13,7,11,1,9],by decide +kernel,by decide +kernel⟩
  · exact ⟨[15,9,1,11,13,3,2,10,14,6,4,5,7,8,12],by decide +kernel,by decide +kernel⟩
  · exact ⟨[15,13,3,5,2,8,6,14,10,11,9,7,1,4,16,12],by decide +kernel,by decide +kernel⟩
  · exact ⟨[12,8,4,16,14,10,6,2,3,13,11,5,1,9,7,17,15],by decide +kernel,by decide +kernel⟩
  · exact ⟨[15,9,3,2,6,18,12,8,10,14,16,4,5,7,11,1,17,13],by decide +kernel,by decide +kernel⟩
  · exact ⟨[15,9,11,19,17,13,3,7,5,1,4,16,14,10,2,8,12,18,6],by decide +kernel,by decide +kernel⟩
  · exact ⟨[20,16,14,6,18,12,8,10,2,4,5,3,1,11,19,17,13,7,9,15],by decide +kernel,by decide +kernel⟩
  · exact ⟨[15,9,21,19,17,13,3,1,2,10,14,6,18,12,8,7,11,5,4,16,20],by decide +kernel,by decide +kernel⟩
  · exact ⟨[20,16,4,6,14,22,18,12,8,10,2,7,5,3,13,17,1,11,19,21,9,15],by decide +kernel,by decide +kernel⟩
  · exact ⟨[20,16,14,4,6,18,12,8,10,2,22,23,17,13,3,7,5,1,11,19,21,9,15],by decide +kernel,by decide +kernel⟩
  · exact ⟨[24,4,2,12,16,14,10,11,9,5,7,3,13,15,1,6,8,20,22,18,17,23,19,21],by decide +kernel,by decide +kernel⟩
  · exact ⟨[24,4,16,12,2,6,14,10,18,22,20,8,7,23,25,17,3,13,15,1,11,5,9,19,21],by decide +kernel,by decide +kernel⟩
  · exact ⟨[24,4,6,14,26,16,12,8,20,22,2,10,18,17,25,23,7,9,5,1,15,13,3,11,19,21],by decide +kernel,by decide +kernel⟩
  · exact ⟨[21,27,15,13,5,19,17,1,3,11,7,25,23,9,12,16,20,8,4,2,14,22,26,10,6,18,24],by decide +kernel,by decide +kernel⟩
  · exact ⟨[20,16,4,6,18,12,24,21,27,3,15,9,11,13,5,1,19,17,7,2,10,8,28,26,14,22,23,25],by decide +kernel,by decide +kernel⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_316208.main := by
  intro finite tail n hn
  by_cases small : n ≤ 28
  · exact first_cases n (by omega) small
  by_cases recorded : n ≤ 256
  · obtain ⟨D,l,pos,hp,allowed,zero⟩ := finite n (by omega) recorded
    have eq := scaled_path D l allowed
    rw [zero,Int.cast_zero] at eq
    have nz : (D:ℚ) ≠ 0 := by exact_mod_cast pos.ne'
    exact ⟨l,hp,(mul_eq_zero.mp eq.symm).resolve_left nz⟩
  · obtain ⟨D,s,a,b,z,matchCost⟩ := tail n (by omega)
    exact join_matched n D s a b z matchCost

end OMA.R_mo_316208_R2

