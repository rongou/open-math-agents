import OMAReductions.R_oeis_a393831_R1



-- Credit: @manolosake
-- uses note #462170
/-!
The OEIS question is due to Liam Courtright. IntelligentRebel independently obtained the
coefficient of the first inverse power. After our original table was posted, minimumnz
reported the same coefficients in board note 525527 and extended the calculation. The proof below
counts joint vertex and edge events, bounds the discarded profiles to every order,
and computes the first three corrections by finite differences.
-/

section

section


section

open Filter Finset
open scoped Topology

namespace SeatingTruncation

/-- The probability-space truncation will be applied once to edges and once to vertices. -/
theorem bonferroni (b L : ℕ) :
    |(if b = 0 then 1 else 0 : ℤ) -
      ∑ k ∈ range (L+1), (-1:ℤ)^k * (b.choose k : ℤ)| ≤ b.choose (L+1) := by
  cases b with
  | zero => simp [Finset.sum_range_succ']
  | succ b =>
    rw [Int.alternating_sum_range_choose_eq_choose]
    simp only [Nat.succ_ne_zero, if_false, zero_sub, abs_neg, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, Nat.abs_cast]
    exact_mod_cast (show b.choose L ≤ (b+1).choose (L+1) by rw [Nat.choose_succ_succ]; omega)

noncomputable def cutoff := Nat.nthRoot 8

theorem cutoff_atTop : Tendsto cutoff atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (k^8)] with n h
  exact (Nat.le_nthRoot_iff (by decide : 8 ≠ 0)).mpr h

private theorem geometric_majorant (d l : ℕ) (A : ℝ) (ha : 0 ≤ A) :
    ((l:ℝ)+1)^d * A^l ≤ ((2:ℝ)^d * A)^l := by
  have le : (l:ℝ)+1 ≤ (2:ℝ)^l := by exact_mod_cast l.lt_two_pow_self
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  gcongr

/-- A factorial truncation beyond the eighth root decays faster than every inverse power,
including polynomial moment weights. -/
theorem negligible (J d : ℕ) {A : ℝ} (ha : 0 ≤ A) :
    Tendsto (fun n : ℕ => (n:ℝ)^J * ((cutoff n:ℝ)+1)^d * A^(cutoff n) /
      (cutoff n).factorial) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => by positivity) _ ((FloorSemiring.tendsto_pow_div_factorial_atTop
    ((2:ℝ)^(8*J+d)*A)).comp cutoff_atTop)
  intro n
  change _ ≤ ((2:ℝ)^(8*J+d)*A)^(cutoff n) / (cutoff n).factorial
  have bound : (n:ℝ) ≤ ((cutoff n:ℝ)+1)^8 := by
    exact_mod_cast (Nat.lt_pow_nthRoot_add_one (by decide : 8 ≠ 0) n).le
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (((cutoff n:ℝ)+1)^8)^J * ((cutoff n:ℝ)+1)^d * A^(cutoff n) := by gcongr
    _ = ((cutoff n:ℝ)+1)^(8*J+d)*A^(cutoff n) := by rw [pow_add, pow_mul]
    _ ≤ _ := geometric_majorant _ _ _ ha

private theorem shift_weight (A : ℝ) (ha : 0 ≤ A) (L r : ℕ) :
    A^(L+r)/(L+r).factorial ≤ (A^L/L.factorial)*(A^r/r.factorial) := by
  rw [← mul_div_mul_comm, pow_add]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add L r)

theorem tail (d L : ℕ) (A : ℝ) (ha : 0 ≤ A) :
    (∑' r : ℕ, (((L+r:ℕ):ℝ)+1)^d * A^(L+r)/(L+r).factorial) ≤
      (((2:ℝ)^d*A)^L/L.factorial) * ∑' r : ℕ, ((2:ℝ)^d*A)^r/r.factorial := by
  let C := (2:ℝ)^d*A
  let f := fun r : ℕ => (((L+r:ℕ):ℝ)+1)^d * A^(L+r)/(L+r).factorial
  let g := fun r : ℕ => (C^L/L.factorial)*(C^r/r.factorial)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have upper : ∀ r, f r ≤ g r := fun r =>
    (div_le_div_of_nonneg_right (geometric_majorant _ _ _ ha) (by positivity)).trans
      (shift_weight C hC L r)
  have sg : Summable g := (Real.summable_pow_div_factorial C).mul_left _
  have sf : Summable f := sg.of_nonneg_of_le (fun r => by dsimp [f]; positivity) upper
  simpa [f,g,tsum_mul_left] using sf.tsum_le_tsum upper sg

theorem negligible_tail (J d : ℕ) (A : ℝ) (ha : 0 ≤ A) :
    Tendsto (fun n : ℕ => (n:ℝ)^J * ∑' r : ℕ,
      (((cutoff n+r:ℕ):ℝ)+1)^d * A^(cutoff n+r)/(cutoff n+r).factorial) atTop (𝓝 0) := by
  let C := (2:ℝ)^d*A
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have lim := (negligible J 0 hC).mul_const (∑' r : ℕ, C^r/r.factorial)
  simp only [pow_zero,mul_one,zero_mul] at lim
  apply squeeze_zero (fun n => by exact mul_nonneg (by positivity) (tsum_nonneg (fun r => by positivity))) _ lim
  intro n
  calc
    _ ≤ (n:ℝ)^J * ((C^(cutoff n)/(cutoff n).factorial) * ∑' r : ℕ, C^r/r.factorial) :=
      mul_le_mul_of_nonneg_left (tail d (cutoff n) A ha) (by positivity)
    _ = _ := by ring

end SeatingTruncation
end

section

open Finset OMA.S_oeis_a393831
namespace SeatingEdgeEvents

def next {n : ℕ} [NeZero n] (x : Fin n) : Fin n :=
  ⟨(x.val+1)%n, Nat.mod_lt _ (NeZero.pos n)⟩

private lemma next_ne {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x : Fin n) : next x ≠ x := by
  intro e
  have ne := congrArg Fin.val e
  change (x.val+1)%n = x.val at ne
  by_cases h : x.val+1<n
  · rw [Nat.mod_eq_of_lt h] at ne; omega
  · have xl := x.isLt
    rw [show x.val+1=n by omega,Nat.mod_self] at ne
    omega

private lemma adjacent_symm {n : ℕ} {x y : Fin n} (h : Adjacent x y) : Adjacent y x :=
  ⟨h.1.symm,h.2.symm⟩

/-- Each original undirected edge is inspected in the positive circular direction. -/
noncomputable def bad {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) : ℕ := by
  classical exact (univ.filter fun x => Adjacent (p x) (p (next x))).card

theorem avoid_iff {n : ℕ} [NeZero n] (hn : 2≤n) (p : Equiv.Perm (Fin n)) :
    IsAdmissible p ↔ (∀ x, p x ≠ x) ∧ bad p=0 := by
  classical
  have zero : bad p=0 ↔ ∀ x, ¬Adjacent (p x) (p (next x)) := by
    simp [bad,filter_eq_empty_iff]
  rw [zero]
  constructor
  · intro h
    exact ⟨h.1,fun x => h.2 x _ ⟨(next_ne hn x).symm,Or.inl rfl⟩⟩
  · rintro ⟨hf,he⟩
    refine ⟨hf, fun x y hxy hadj => ?_⟩
    rcases hxy.2 with h|h
    · have eq : next x=y := Fin.ext h
      exact he x (eq.symm ▸ hadj)
    · have eq : next y=x := Fin.ext h
      exact he y (eq.symm ▸ adjacent_symm hadj)

noncomputable def trunc (b L : ℕ) : ℝ :=
  ∑ k ∈ range (L+1), (-1:ℝ)^k * (b.choose k : ℝ)

theorem real_bound (b L : ℕ) : |(if b=0 then 1 else 0 : ℝ)-trunc b L| ≤ b.choose (L+1) := by
  unfold trunc
  exact_mod_cast SeatingTruncation.bonferroni b L

/-- The first truncation bound holds for the exact count in the catalogue. -/
theorem approximation {n : ℕ} [NeZero n] (hn : 2≤n) (L : ℕ) :
    |(count n : ℝ)/n.factorial -
      (∑ p : Equiv.Perm (Fin n), if ∀ x, p x ≠ x then trunc (bad p) L else 0)/n.factorial| ≤
      (∑ p : Equiv.Perm (Fin n), ((bad p).choose (L+1):ℝ))/n.factorial := by
  classical
  let exactTerm (p : Equiv.Perm (Fin n)) : ℝ := if IsAdmissible p then 1 else 0
  have cnt : (count n : ℝ) = ∑ p, exactTerm p := by
    simp [count,exactTerm,Finset.sum_boole]
  rw [cnt,←sub_div,abs_div,abs_of_nonneg (show 0≤(n.factorial:ℝ) by positivity),
    ←Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  by_cases hf : ∀ x, p x ≠ x
  · simpa [exactTerm,avoid_iff hn p,hf] using real_bound (bad p) L
  · simp [exactTerm,avoid_iff hn p,hf]

end SeatingEdgeEvents
end

section

namespace SeatingFixedMoments
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

def fixedIn (D : Finset α) (p : Equiv.Perm α) : Finset α := D.filter fun x => p x=x

theorem fixed_on (t : Finset α) :
    (univ.filter (fun p : Equiv.Perm α => ∀ x∈t, p x=x)).card =
      (Fintype.card α-t.card).factorial := by
  classical
  have eq : univ.filter (fun p : Equiv.Perm α => ∀ x∈t, p x=x) = permsOfFinset tᶜ := by
    ext p
    simp only [mem_filter,mem_univ,true_and,mem_perms_of_finset_iff,mem_compl]
    constructor
    · intro h x moves inside
      exact moves (h x inside)
    · intro h x inside
      exact by_contra fun moves => h moves inside
  rw [eq,card_perms_of_finset,Finset.card_compl]

private theorem selections (D : Finset α) (r : ℕ) (p : Equiv.Perm α) :
    (fixedIn D p).powersetCard r = (D.powersetCard r).filter fun t => ∀ x∈t, p x=x := by
  ext t
  simp only [mem_powersetCard,mem_filter,fixedIn]
  constructor
  · rintro ⟨sub,sz⟩
    exact ⟨⟨fun x hx => (mem_filter.mp (sub hx)).1,sz⟩,fun x hx => (mem_filter.mp (sub hx)).2⟩
  · rintro ⟨⟨sub,sz⟩,fixes⟩
    exact ⟨fun x hx => mem_filter.mpr ⟨sub hx,fixes x hx⟩,sz⟩

/-- Exact factorial moments for the number of available diagonal coincidences in a uniform
permutation of the free locations. -/
theorem count_moment (D : Finset α) (r : ℕ) :
    (∑ p : Equiv.Perm α,(fixedIn D p).card.choose r) =
      D.card.choose r * (Fintype.card α-r).factorial := by
  classical
  calc
    _ = ∑ p : Equiv.Perm α, ∑ t ∈ D.powersetCard r, if ∀ x∈t, p x=x then 1 else 0 := by
      refine sum_congr rfl fun p _ => ?_
      rw [←card_powersetCard,selections]
      simp
    _ = ∑ t ∈ D.powersetCard r, (Fintype.card α-r).factorial := by
      rw [sum_comm]
      refine sum_congr rfl fun t ht => ?_
      have e := fixed_on t
      rw [(mem_powersetCard.mp ht).2] at e
      simpa using e
    _ = _ := by simp [card_powersetCard]

theorem normalized_bound (D : Finset α) (r : ℕ) :
    (∑ p : Equiv.Perm α, ((fixedIn D p).card.choose r:ℝ))/(Fintype.card α).factorial ≤
      1/r.factorial := by
  classical
  have e : (∑ p : Equiv.Perm α, ((fixedIn D p).card.choose r:ℝ)) =
      (D.card.choose r : ℝ)*(Fintype.card α-r).factorial := by exact_mod_cast count_moment D r
  rw [e,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (show D.card.choose r*(Fintype.card α-r).factorial*r.factorial ≤ (Fintype.card α).factorial by
    by_cases hr : r ≤ Fintype.card α
    · calc
        _ ≤ (Fintype.card α).choose r * r.factorial * (Fintype.card α-r).factorial := by
          rw [Nat.mul_right_comm]; gcongr; exact card_le_univ D
        _ = _ := Nat.choose_mul_factorial_mul_factorial hr
    · rw [Nat.choose_eq_zero_of_lt ((card_le_univ D).trans_lt (Nat.lt_of_not_ge hr))]
      simp)

end SeatingFixedMoments
end

section

namespace SeatingObservationFibers
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A prescribed restriction on a set of vertices has exactly a factorial number of extensions. -/
theorem agreement (V : Finset α) (q : Equiv.Perm α) :
    (univ.filter fun p : Equiv.Perm α => ∀ x∈V, p x=q x).card =
      (Fintype.card α-V.card).factorial := by
  classical
  rw [←SeatingFixedMoments.fixed_on V]
  let e := Equiv.mulLeft q
  have eq : univ.filter (fun p : Equiv.Perm α => ∀ x∈V,p x=q x) =
       (univ.filter (fun p : Equiv.Perm α => ∀ x∈V,p x=x)).map e.toEmbedding := by
    ext p
    rw [mem_map,mem_filter]
    simp only [mem_univ,true_and,mem_filter,Equiv.toEmbedding_apply]
    constructor
    · intro h
      refine ⟨q⁻¹*p,fun x hx => ?_,?_⟩
      · simp [Equiv.Perm.mul_apply,h x hx]
      · change q*(q⁻¹*p)=p
        simp
    · rintro ⟨r,hr,rfl⟩ x hx
      change q (r x)=q x
      rw [hr x hx]
  rw [eq,card_map]

/-- Bounding the number of recorded observations bounds the number of full permutations. -/
theorem bounded_by_record {β : Type*} [Fintype β] (V : Finset α) (A : Finset (Equiv.Perm α))
    (obs : Equiv.Perm α → β)
    (identifies : ∀ p∈A,∀ q∈A,obs p=obs q → ∀ x∈V,p x=q x) :
    A.card ≤ Fintype.card β * (Fintype.card α-V.card).factorial := by
  classical
  rw [card_eq_sum_card_fiberwise (t:=univ) (f:=obs) (fun _ _ => mem_univ _)]
  calc
    _ ≤ ∑ _ : β, (Fintype.card α-V.card).factorial := by
      refine sum_le_sum fun y _ => ?_
      let G := A.filter fun p => obs p=y
      change G.card ≤ _
      rcases G.eq_empty_or_nonempty with empty | ⟨q,hq⟩
      · simp [empty]
      · rw [←agreement V q]
        apply card_le_card
        intro p hp
        obtain ⟨pin,ey⟩ := mem_filter.mp hp
        obtain ⟨qin,eqy⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨mem_univ _,identifies p pin q qin (ey.trans eqy.symm)⟩
    _ = _ := by simp

/-- A forest is reconstructed from its root labels and one of two successor choices per edge. -/
theorem forest_bound {R E : Type*} [Fintype R] [Fintype E]
    (V : Finset α) (A : Finset (Equiv.Perm α)) (root : R → α) (source target : E → α)
    (step : Bool → α → α)
    (propagate : ∀ P : α → Prop, (∀ r, P (root r)) →
      (∀ e, P (source e) → P (target e)) → ∀ x∈V, P x)
    (obeys : ∀ p∈A,∀ e, p (target e)=step false (p (source e)) ∨
      p (target e)=step true (p (source e))) :
    A.card ≤ (Fintype.card α ^ Fintype.card R * 2^Fintype.card E) * (Fintype.card α-V.card).factorial := by
  classical
  let direction (p : Equiv.Perm α) (e : E) : Bool := decide (p (target e)=step true (p (source e)))
  let obs (p : Equiv.Perm α) : (R→α) × (E→Bool) := (fun r => p (root r),direction p)
  have readDir (p : Equiv.Perm α) (hp : p∈A) (e : E) :
      p (target e) = step (direction p e) (p (source e)) := by
    by_cases h : p (target e)=step true (p (source e))
    · simpa [direction,h] using h
    · simpa [direction,h] using (obeys p hp e).resolve_right h
  have bound := bounded_by_record V A obs (by
    intro p hp q hq same
    apply propagate (fun x => p x=q x)
    · intro r
      exact congrArg (fun o : (R→α) × (E→Bool) => o.1 r) same
    · intro e h
      have dir : direction p e=direction q e := congrArg (fun o : (R→α) × (E→Bool) => o.2 e) same
      rw [readDir p hp e,readDir q hq e,dir,h])
  simpa [Fintype.card_prod,Fintype.card_fun] using bound

end SeatingObservationFibers
end

section

namespace SeatingEdgeRuns
open Finset SeatingEdgeEvents OMA.S_oeis_a393831 Fin.NatCast

variable {n : ℕ} [NeZero n]

theorem next_eq_add (x : Fin n) : next x=x+1 := by
  apply Fin.ext
  change (x.val+1)%n = (x.val+(1%n))%n
  simp

private theorem injective_next : Function.Injective (next (n:=n)) := by
  intro x y h
  simpa only [next_eq_add,add_left_inj] using h

def touched (D : Finset (Fin n)) := D ∪ D.image next

noncomputable def compatible (D : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) := by
  classical exact univ.filter fun p => ∀ x∈D, Adjacent (p x) (p (next x))

/-- Removing an edge breaks the circle. Labels propagate from each touched vertex without
an incoming marked edge, using the successor rule on every marked edge. -/
private theorem marked_induction (D : Finset (Fin n)) (gap : Fin n) (free : gap∉D)
    (P : Fin n → Prop) (root : ∀ x∈touched D \ D.image next, P x)
    (edge : ∀ x∈D, P x → P (next x)) : ∀ x∈touched D, P x := by
  have outside (x : Fin n) (hx : x∉D) : next x∉D.image next := by
    intro bad
    obtain ⟨y,hy,eq⟩ := mem_image.mp bad
    exact hx (injective_next eq ▸ hy)
  have first : next gap∈touched D → P (next gap) := fun h =>
    root _ (mem_sdiff.mpr ⟨h,outside gap free⟩)
  have succ (x : Fin n) (known : x∈touched D → P x) (h : next x∈touched D) : P (next x) := by
    by_cases inD : x∈D
    · exact edge _ inD (known (mem_union_left _ inD))
    · exact root _ (mem_sdiff.mpr ⟨h,outside x inD⟩)
  have travel (k : ℕ) : next gap+(k:Fin n) ∈ touched D → P (next gap+(k:Fin n)) := by
    induction k with
    | zero => simpa using first
    | succ k ih =>
      simpa only [next_eq_add,Nat.cast_succ,add_assoc] using succ (next gap+(k:Fin n)) ih
  intro x hx
  have endeq : next gap+(((x-next gap).val:ℕ):Fin n)=x := by
    rw [Fin.cast_val_eq_self]; abel
  exact endeq ▸ travel (x-next gap).val (endeq.symm ▸ hx)

/-- A marked set of s edges touches v vertices. Its compatible permutations can be
encoded by v-s root images, s signs, and an arbitrary permutation of the rest. -/
theorem bound (D : Finset (Fin n)) (gap : Fin n) (free : gap∉D) :
    (compatible D).card ≤ n^((touched D).card-D.card)*2^D.card*(n-(touched D).card).factorial := by
  classical
  let roots := touched D \ D.image next
  let step (t : Bool) (y : Fin n) := if t then y-1 else y+1
  have lim := SeatingObservationFibers.forest_bound (R:=↥roots) (E:=↥D) (touched D) (compatible D)
    (fun x => x.val) (fun e => e.val) (fun e => next e.val) step (by
      intro P hr he
      exact marked_induction D gap free P (fun x hx => hr ⟨x,hx⟩) (fun x hx => he ⟨x,hx⟩)) (by
      intro p hp e
      have adj := (Finset.mem_filter.mp hp).2 e.val e.property
      rcases adj.2 with fwd|bwd
      · left
        have h : next (p e.val)=p (next e.val) := Fin.ext fwd
        simpa [step,next_eq_add] using h.symm
      · right
        have h : next (p (next e.val))=p e.val := Fin.ext bwd
        change p (next e.val)=p e.val-1
        apply eq_sub_iff_add_eq.mpr
        simpa only [next_eq_add] using h)
  have rcard : roots.card=(touched D).card-D.card := by
    have sub : D.image next ⊆ touched D := subset_union_right
    rw [show roots=touched D \ D.image next from rfl,card_sdiff_of_subset sub,
      card_image_of_injective _ injective_next]
  simpa [Fintype.card_coe,rcard] using lim

end SeatingEdgeRuns
end

section

namespace SeatingEdgeMoments
open Finset SeatingEdgeEvents SeatingEdgeRuns OMA.S_oeis_a393831
open scoped Classical

private theorem numeric_bound {n s v : ℕ} (room : 4*s≤n) (small : s≤v) (large : v≤2*s) :
    n.choose s * (s.factorial * (n^(v-s)*2^s*(n-v).factorial)) ≤ 8^s*n.factorial := by
  have fall : n.choose s*s.factorial ≤ n^s := by
    rw [Nat.mul_comm,←Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have whole : n^v ≤ 2^v*n.descFactorial v := by
    calc
      _ ≤ (2*(n+1-v))^v := Nat.pow_le_pow_left (by omega) _
      _ = _ := mul_pow .. 
      _ ≤ 2^v*n.descFactorial v := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial ..)
  have signs : 2^v*2^s ≤ 8^s := by
    calc
      _ = 2^(v+s) := (pow_add ..).symm
      _ ≤ 2^(3*s) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 8^s := by rw [pow_mul]; rfl
  have vlen : v≤n := by omega
  calc
    _ = (n.choose s*s.factorial)*n^(v-s)*2^s*(n-v).factorial := by ring
    _ ≤ (n^s*n^(v-s))*2^s*(n-v).factorial := by gcongr
    _ = n^v*2^s*(n-v).factorial := by rw [←pow_add,show s+(v-s)=v by omega]
    _ ≤ (2^v*n.descFactorial v)*2^s*(n-v).factorial := by gcongr
    _ = (2^v*2^s)*((n-v).factorial*n.descFactorial v) := by ring
    _ ≤ _ := by rw [Nat.factorial_mul_descFactorial vlen]; gcongr

variable {n : ℕ} [NeZero n]

private theorem choices (s : ℕ) (p : Equiv.Perm (Fin n)) :
    (bad p).choose s = ∑ D ∈ (univ : Finset (Fin n)).powersetCard s,
      if ∀ x∈D, Adjacent (p x) (p (next x)) then 1 else 0 := by
  classical
  let B : Finset (Fin n) := univ.filter fun x => Adjacent (p x) (p (next x))
  have eq : B.powersetCard s = (univ.powersetCard s).filter
      (fun D : Finset (Fin n) => ∀ x∈D, Adjacent (p x) (p (next x))) := by
    ext D
    simp only [mem_powersetCard,mem_filter,subset_univ,true_and]
    constructor
    · rintro ⟨sub,sz⟩
      exact ⟨sz,fun x hx => (mem_filter.mp (sub hx)).2⟩
    · rintro ⟨sz,ap⟩
      exact ⟨fun x hx => mem_filter.mpr ⟨mem_univ _,ap x hx⟩,sz⟩
  change B.card.choose s=_
  rw [←card_powersetCard,eq]
  simp

theorem all_choices (s : ℕ) :
    (∑ p : Equiv.Perm (Fin n), (bad p).choose s) =
      ∑ D ∈ (univ : Finset (Fin n)).powersetCard s, (compatible D).card := by
  classical
  simp_rw [choices]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  simp [compatible]

/-- Uniform factorial bound for edge inclusion–exclusion in the catalogue permutations. -/
theorem moment {s : ℕ} (room : 4*s≤n) :
    (∑ p : Equiv.Perm (Fin n), ((bad p).choose s:ℝ))/n.factorial ≤ (8:ℝ)^s/s.factorial := by
  classical
  let F := (univ : Finset (Fin n)).powersetCard s
  have cf : F.card=n.choose s := by simp [F,card_powersetCard]
  have one (D : Finset (Fin n)) (h : D∈F) :
      n.choose s*(s.factorial*(compatible D).card) ≤ 8^s*n.factorial := by
    have sz : D.card=s := (mem_powersetCard.mp h).2
    have hn := NeZero.pos n
    obtain ⟨g,_,gap⟩ := exists_mem_notMem_of_card_lt_card (s:=D) (t:=univ)
      (by simp only [card_univ,Fintype.card_fin,sz]; omega)
    have lim := bound D g gap
    have im : (D.image next).card=s :=
      (card_image_of_injective _ (fun x y e => by simpa only [next_eq_add,add_left_inj] using e)).trans sz
    have vlow : s≤(touched D).card := sz ▸ (card_le_card (show D⊆touched D from subset_union_left))
    have vhigh : (touched D).card≤2*s := by
      have hi := card_union_le D (D.image next)
      unfold touched
      omega
    rw [sz] at lim
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lim)).trans (numeric_bound room vlow vhigh)
  have big : n.choose s*(s.factorial*∑ D∈F,(compatible D).card) ≤ n.choose s*(8^s*n.factorial) := by
    calc
      _ = ∑ D∈F, n.choose s*(s.factorial*(compatible D).card) := by simp [mul_sum]
      _ ≤ ∑ _ ∈ F, 8^s*n.factorial := sum_le_sum one
      _ = _ := by simp [cf]
  have nat := Nat.le_of_mul_le_mul_left big (Nat.choose_pos (by omega))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have nat' : (∑ p : Equiv.Perm (Fin n), (bad p).choose s)*s.factorial ≤ 8^s*n.factorial := by
    rw [all_choices,Nat.mul_comm _ s.factorial]
    exact nat
  exact_mod_cast nat'

end SeatingEdgeMoments
end

section

namespace SeatingEdgeLimit
open Filter Finset SeatingTruncation SeatingEdgeEvents SeatingEdgeMoments OMA.S_oeis_a393831
open scoped Topology Classical

noncomputable def approximationAt (n L : ℕ) : ℝ :=
  if h : n=0 then 0 else
    haveI : NeZero n := ⟨h⟩
    (∑ p : Equiv.Perm (Fin n), if ∀ x,p x≠x then trunc (bad p) L else 0)/n.factorial

private theorem factorial_next (L : ℕ) :
    (8:ℝ)^(L+1)/(L+1).factorial ≤ 8*((8:ℝ)^L/L.factorial) := by
  rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  calc
    _ ≤ (8:ℝ)^L*8/L.factorial :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_left (by positivity) (by linarith [show 0≤(L:ℝ) by positivity]))
    _ = _ := by ring

/-- Keeping at most the eighth root of n many edge events gives the same asymptotics to
every inverse power, with the exact derangement indicator retained. -/
theorem negligible_edges (J : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^J *
      |(count n:ℝ)/n.factorial - approximationAt n (cutoff n)|) atTop (𝓝 0) := by
  have limit := (negligible J 0 (A:=8) (by norm_num)).mul_const 8
  simp only [pow_zero,mul_one,zero_mul] at limit
  apply squeeze_zero' (.of_forall (fun _ => by positivity)) _ limit
  filter_upwards [eventually_ge_atTop 2,cutoff_atTop.eventually_ge_atTop 8] with n hn hL
  let : NeZero n := ⟨by omega⟩
  let L := cutoff n
  have low : L^8≤n := Nat.pow_nthRoot_le (.inl (by decide : 8 ≠ 0))
  have room : 4*(L+1)≤n := by
    have small : 8≤L := hL
    have sq : 8*L≤L*L := Nat.mul_le_mul_right _ small
    have power : L^2≤L^8 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [pow_two] at power
    omega
  have localBound := (approximation hn L).trans (moment (s:=L+1) room)
  have e : |(count n:ℝ)/n.factorial - approximationAt n L| ≤ 8*((8:ℝ)^L/L.factorial) := by
    simpa only [approximationAt,dif_neg (NeZero.ne n)] using localBound.trans (factorial_next L)
  calc
    _ ≤ (n:ℝ)^J * (8*((8:ℝ)^L/L.factorial)) := mul_le_mul_of_nonneg_left e (by positivity)
    _ = _ := by ring

end SeatingEdgeLimit
end

section

namespace SeatingDiagonalLimit
open Finset SeatingEdgeEvents SeatingFixedMoments
open scoped Classical BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- On a uniform completion with D eligible fixed positions, the exact r-th term is
choose(D,r) times a factorial. Keeping the first L terms loses at most 1/(L+1)!. -/
theorem conditional_truncation (D : Finset α) (L : ℕ) :
    |((univ.filter fun p : Equiv.Perm α => (fixedIn D p).card=0).card:ℝ)/(Fintype.card α).factorial -
      (∑ k ∈ range (L+1), (-1:ℝ)^k*(D.card.choose k:ℝ)*(Fintype.card α-k).factorial) /
        (Fintype.card α).factorial| ≤ 1/(L+1).factorial := by
  classical
  let N := Fintype.card α
  have count : ((univ.filter fun p : Equiv.Perm α => (fixedIn D p).card=0).card:ℝ) =
      ∑ p : Equiv.Perm α, if (fixedIn D p).card=0 then 1 else 0 := by simp
  have sums : (∑ p : Equiv.Perm α, trunc (fixedIn D p).card L) =
      ∑ k∈range (L+1),(-1:ℝ)^k*(D.card.choose k:ℝ)*(N-k).factorial := by
    unfold trunc
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [←Finset.mul_sum]
    have h : (∑ p : Equiv.Perm α, ((fixedIn D p).card.choose k:ℝ)) =
        (D.card.choose k:ℝ)*(N-k).factorial := by exact_mod_cast count_moment D k
    rw [h,mul_assoc]
  rw [count,←sums,←sub_div,abs_div,abs_of_nonneg (by positivity : 0≤((Fintype.card α).factorial:ℝ)),
    ←sum_sub_distrib]
  refine le_trans ?_ (normalized_bound D (L+1))
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => real_bound (fixedIn D p).card L)

end SeatingDiagonalLimit
end

end

section


section

namespace SeatingAffineGraph

variable {V E A : Type*}

def edgeRel (s t : E → V) (v w : V) : Prop := ∃ e, s e=v ∧ t e=w
abbrev Component (s t : E → V) := Quot (edgeRel s t)
def cls (s t : E → V) (v : V) : Component s t := Quot.mk _ v
lemma same_component (s t : E → V) (e : E) : cls s t (s e)=cls s t (t e) :=
  Quot.sound ⟨e,rfl,rfl⟩

instance finite_components [Finite V] (s t : E → V) : Finite (Component s t) :=
  Finite.of_surjective (cls s t) Quot.exists_rep

variable [AddCommGroup A]

def Solution (s t : E → V) (offset : E → A) := {f : V → A // ∀ e, f (t e)-f (s e)=offset e}

/-- For consistent equations of differences, each connected component contributes exactly one
free label, including isolated vertices. The edge family may contain parallel edges. -/
def component_values (s t : E → V) (offset : E → A) (base : Solution s t offset) :
    Solution s t offset ≃ (Component s t → A) where
  toFun x := Quot.lift (fun v => x.val v-base.val v) (by
    rintro _ _ ⟨e,rfl,rfl⟩
    have hx := x.property e
    have hb := base.property e
    abel_nf at hx hb ⊢
    grind [sub_eq_add_neg])
  invFun f := ⟨fun v => base.val v+f (cls s t v),fun e => by
    change base.val (t e)+f (cls s t (t e))-(base.val (s e)+f (cls s t (s e)))=offset e
    rw [same_component s t e]; simpa using base.property e⟩
  left_inv x := by
    apply Subtype.ext
    funext v
    change base.val v+(x.val v-base.val v)=x.val v
    abel
  right_inv f := by
    funext z
    induction z using Quot.ind with
    | _ v => change base.val v+f (cls s t v)-base.val v=_; abel

theorem count (s t : E → V) (offset : E → A) (base : Solution s t offset) [Finite V] [Finite A] :
    Nat.card (Solution s t offset)=Nat.card A ^ Nat.card (Component s t) := by
  rw [Nat.card_congr (component_values s t offset base),Nat.card_fun]

theorem modular_count {n : ℕ} [NeZero n] [Finite V] (s t : E → V) (a : E → ℤ)
    (base : Solution s t a) :
    Nat.card (Solution s t (fun e => (a e:ZMod n)))=n^Nat.card (Component s t) := by
  have b : Solution s t (fun e => (a e:ZMod n)) := ⟨fun v => base.val v,fun e => by
    have h := congrArg (Int.castRingHom (ZMod n)) (base.property e)
    simpa only [map_sub,Int.coe_castRingHom] using h⟩
  rw [count s t _ b,Nat.card_zmod]

/-- If a system has a modular lift with residuals strictly inside one period, it already has an
integer solution. This is the consistency step in the circular hyperplane calculation. -/
theorem integer_lift {n : ℕ} (s t : E → V) (a : E → ℤ) (v : V → ℤ)
    (modular : ∀ e, (v (t e):ZMod n)-(v (s e):ZMod n)=(a e:ZMod n))
    (small : ∀ e, |v (t e)-v (s e)-a e| < (n:ℤ)) : ∀ e, v (t e)-v (s e)=a e := by
  intro e
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd _ (small e)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  push_cast
  exact sub_eq_zero.mpr (modular e)

end SeatingAffineGraph
end

section

namespace SeatingAffineGraph

variable {V E : Type*}

def links (s t : E → V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((∃ e, s e = x ∧ t e = y) ∨ (∃ e, s e = y ∧ t e = x))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma lift_edge {n : ℕ} {s t : E → V} {a : E → ℤ} {M : ℤ}
    (ha : ∀ e, |a e| ≤ M) (f : Solution s t (fun e => (a e : ZMod n))) {x y : V}
    (h : (links s t).Adj x y) :
    ∃ z : ℤ, (z : ZMod n) = f.val y - f.val x ∧ |z| ≤ M := by
  rcases h.2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · exact ⟨a e, (f.property e).symm, ha e⟩
  · refine ⟨-a e, ?_, by simpa using ha e⟩
    simpa only [Int.cast_neg, neg_sub] using congrArg Neg.neg (f.property e).symm

lemma lift_walk {n : ℕ} {s t : E → V} {a : E → ℤ} {M : ℤ} (ha : ∀ e, |a e| ≤ M)
    (f : Solution s t (fun e => (a e : ZMod n))) {x y : V} (p : (links s t).Walk x y) :
    ∃ z : ℤ, (z : ZMod n) = f.val y - f.val x ∧ |z| ≤ (p.length : ℤ) * M := by
  induction p with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons h q ih =>
    obtain ⟨u, hu, bu⟩ := lift_edge ha f h
    obtain ⟨v, hv, bv⟩ := ih
    refine ⟨u+v, by rw [Int.cast_add, hu, hv]; abel, ?_⟩
    simpa [add_mul, SimpleGraph.Walk.length_cons, add_comm] using
      (abs_add_le u v).trans (add_le_add bu bv)

/-- Once the period exceeds the largest possible residual along two simple paths and one edge,
integer and modular consistency are equivalent, including for graphs with loops and parallel edges. -/
theorem integral_iff_modular {n : ℕ} [Fintype V] (s t : E → V) (a : E → ℤ) (M : ℤ)
    (hM : 0 ≤ M) (ha : ∀ e, |a e| ≤ M)
    (hn : (2 * (Fintype.card V : ℤ) + 1) * M < (n : ℤ)) :
    Nonempty (Solution s t a) ↔ Nonempty (Solution s t (fun e => (a e : ZMod n))) := by
  classical
  constructor
  · rintro ⟨f⟩
    refine ⟨⟨fun x => f.val x, fun e => ?_⟩⟩
    simpa only [map_sub, Int.coe_castRingHom] using
      congrArg (Int.castRingHom (ZMod n)) (f.property e)
  · rintro ⟨f⟩
    let G := links s t
    let root := fun x : V => (G.connectedComponentMk x).out
    have hr (x : V) : G.connectedComponentMk (root x) = G.connectedComponentMk x :=
      Quot.out_eq _
    have lift (x : V) : ∃ z : ℤ, (z : ZMod n) = f.val x - f.val (root x) ∧
        |z| ≤ (Fintype.card V : ℤ) * M := by
      obtain ⟨p, hp⟩ := (SimpleGraph.ConnectedComponent.exact (hr x)).exists_isPath
      obtain ⟨z, hz, hb⟩ := lift_walk ha f p
      exact ⟨z, hz, hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hp.length_lt.le) hM)⟩
    choose g hg bg using lift
    refine ⟨⟨g, integer_lift (n := n) s t a g (fun e => ?_) (fun e => ?_)⟩⟩
    · have cc : G.connectedComponentMk (s e) = G.connectedComponentMk (t e) := by
        by_cases he : s e = t e
        · rw [he]
        · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
            (G := G) (show G.Adj (s e) (t e) from ⟨he, Or.inl ⟨e,rfl,rfl⟩⟩)
      have roots : root (s e) = root (t e) := congrArg Quot.out cc
      calc
        _ = f.val (t e) - f.val (s e) := by rw [hg, hg, roots]; abel
        _ = _ := f.property e
    · calc
        |g (t e) - g (s e) - a e| ≤ |g (t e) - g (s e)| + |a e| := abs_sub _ _
        _ ≤ (|g (t e)| + |g (s e)|) + |a e| := by gcongr; exact abs_sub _ _
        _ ≤ ((Fintype.card V : ℤ) * M + (Fintype.card V : ℤ) * M) + M :=
          add_le_add (add_le_add (bg _) (bg _)) (ha _)
        _ = (2 * (Fintype.card V : ℤ) + 1) * M := by ring
        _ < n := hn

end SeatingAffineGraph
end

section

open Finset Polynomial

namespace SeatingAffineGraph

variable {V E : Type*} [Fintype V]

def subSrc (s : E → V) (S : Finset E) : S → V := fun i => s i.val
def subOff (a : E → ℤ) (S : Finset E) : S → ℤ := fun i => a i.val

noncomputable def characteristic (s t : E → V) (a : E → ℤ) (T : Finset E) : ℤ[X] := by
  classical
  exact ∑ S ∈ T.powerset, if Nonempty (Solution (subSrc s S) (subSrc t S) (subOff a S))
    then C ((-1 : ℤ)^S.card) * X ^ Nat.card (Component (subSrc s S) (subSrc t S)) else 0

noncomputable def avoided {n : ℕ} [NeZero n] (s t : E → V) (a : E → ℤ) (T : Finset E) :
    Finset (V → ZMod n) := by
  classical
  exact univ.filter (fun f => ∀ e ∈ T, f (t e) - f (s e) ≠ (a e : ZMod n))

@[simp] theorem mem_avoided {n : ℕ} [NeZero n] (s t : E → V) (a : E → ℤ) (T : Finset E)
    (f : V → ZMod n) :
    f ∈ avoided s t a T ↔ ∀ e ∈ T, f (t e) - f (s e) ≠ (a e : ZMod n) := by
  classical
  simp [avoided]

/-- Exact count at each sufficiently large modulus, with a uniform explicit threshold for all
subfamilies of forbidden differences. The characteristic polynomial is independent of the modulus. -/
theorem eval_characteristic {n : ℕ} [NeZero n] (s t : E → V) (a : E → ℤ) (T : Finset E)
    (M : ℤ) (hM : 0 ≤ M) (ha : ∀ e ∈ T, |a e| ≤ M)
    (hn : (2 * (Fintype.card V : ℤ) + 1) * M < (n : ℤ)) :
    (characteristic s t a T).eval (n : ℤ) = ((avoided (n := n) s t a T).card : ℤ) := by
  classical
  let event := fun e : E => univ.filter (fun f : V → ZMod n => f (t e) - f (s e) = (a e : ZMod n))
  have av : avoided (n := n) s t a T = T.inf (fun e => (event e)ᶜ) := by
    ext f
    simp [event, Finset.mem_inf]
  rw [av, inclusion_exclusion_card_inf_compl]
  simp only [characteristic, eval_finsetSum]
  apply sum_congr rfl
  intro S hS
  let src := subSrc s S
  let dst := subSrc t S
  let off := subOff a S
  have hST := mem_powerset.mp hS
  have eqv : ↥(S.inf event) ≃ Solution src dst (fun i => (off i : ZMod n)) :=
    Equiv.subtypeEquivRight fun f => by simp [event, Finset.mem_inf, src, dst, off, subSrc, subOff]
  have cardEq : (S.inf event).card = Nat.card (Solution src dst (fun i => (off i : ZMod n))) := by
    rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [cardEq]
  by_cases consistent : Nonempty (Solution src dst off)
  · rw [if_pos consistent, modular_count src dst off consistent.some]
    simp [src, dst]
  · have noMod := (integral_iff_modular src dst off M hM (fun i => ha i.val (hST i.property)) hn).mpr.mt consistent
    let : IsEmpty (Solution src dst (fun i => (off i : ZMod n))) := not_nonempty_iff.mp noMod
    rw [if_neg consistent, Nat.card_of_isEmpty]
    simp

end SeatingAffineGraph
end

section

open Finset Polynomial Filter

namespace SeatingAffineGraph

variable {V E : Type*} [DecidableEq V]

def replace (x y : V) (h : x ≠ y) (v : V) : {u : V // u ≠ y} :=
  if hv : v = y then ⟨x,h⟩ else ⟨v,hv⟩

def shift (y : V) (c : ℤ) (v : V) : ℤ := if v = y then c else 0

def restricted (y : V) (c : ℤ) (s t : E → V) (a : E → ℤ) (e : E) : ℤ :=
  a e - shift y c (t e) + shift y c (s e)

def extend {n : ℕ} (x y : V) (h : x ≠ y) (c : ℤ) (f : {u : V // u ≠ y} → ZMod n)
    (v : V) : ZMod n := f (replace x y h v) + (shift y c v : ℤ)

lemma extend_base {n : ℕ} (x y : V) (h : x ≠ y) (c : ℤ)
    (f : {u : V // u ≠ y} → ZMod n) (v : {u : V // u ≠ y}) :
    extend x y h c f v.val = f v := by simp [extend, replace, shift, v.property]

lemma extend_hit {n : ℕ} (x y : V) (h : x ≠ y) (c : ℤ)
    (f : {u : V // u ≠ y} → ZMod n) :
    extend x y h c f y - extend x y h c f x = (c : ZMod n) := by
  simp [extend, replace, shift, h]

lemma extend_recover {n : ℕ} (x y : V) (h : x ≠ y) (c : ℤ) (f : V → ZMod n)
    (onEq : f y - f x = (c : ZMod n)) :
    extend x y h c (fun u => f u.val) = f := by
  funext v
  by_cases hv : v = y
  · subst v
    simp [extend, replace, shift]
    linear_combination -onEq
  · simpa using extend_base x y h c (fun u => f u.val) ⟨v,hv⟩

lemma extend_edge {n : ℕ} (x y : V) (h : x ≠ y) (c : ℤ) (s t : E → V) (a : E → ℤ)
    (f : {u : V // u ≠ y} → ZMod n) (e : E) :
    extend x y h c f (t e) - extend x y h c f (s e) = (a e : ZMod n) ↔
    f (replace x y h (t e)) - f (replace x y h (s e)) =
      (restricted y c s t a e : ZMod n) := by
  simp only [extend, restricted, Int.cast_add, Int.cast_sub]
  constructor <;> intro he <;> linear_combination he

variable [Fintype V]

noncomputable def onEdge {n : ℕ} [NeZero n] (x y : V) (c : ℤ) (s t : E → V) (a : E → ℤ)
    (T : Finset E) : Finset (V → ZMod n) := by
  classical exact (avoided s t a T).filter (fun f => f y - f x = (c : ZMod n))

omit [DecidableEq V] in
@[simp] lemma mem_onEdge {n : ℕ} [NeZero n] (x y : V) (c : ℤ) (s t : E → V) (a : E → ℤ)
    (T : Finset E) (f : V → ZMod n) :
    f ∈ onEdge x y c s t a T ↔ (∀ e ∈ T, f (t e) - f (s e) ≠ (a e : ZMod n)) ∧
      f y - f x = (c : ZMod n) := by simp [onEdge]

/-- On a hyperplane joining two distinct coordinates, deleting one coordinate and shifting
all incident integer offsets gives exactly the induced avoidance problem. -/
noncomputable def restrictionEquiv {n : ℕ} [NeZero n] (x y : V) (h : x ≠ y) (c : ℤ)
    (s t : E → V) (a : E → ℤ) (T : Finset E) :
    ↥(avoided (n := n) (replace x y h ∘ s) (replace x y h ∘ t) (restricted y c s t a) T) ≃
      ↥(onEdge (n := n) x y c s t a T) where
  toFun f := ⟨extend x y h c f.val, (mem_onEdge ..).mpr
    ⟨fun e he eq => (mem_avoided ..).mp f.property e he ((extend_edge ..).mp eq),
     extend_hit ..⟩⟩
  invFun f := ⟨fun u => f.val u.val, (mem_avoided ..).mpr (fun e he eq => by
    obtain ⟨hf, hh⟩ := (mem_onEdge ..).mp f.property
    have hit := (extend_edge x y h c s t a (fun u => f.val u.val) e).mpr eq
    rw [extend_recover x y h c f.val hh] at hit
    exact hf e he hit)⟩
  left_inv f := Subtype.ext (funext (extend_base x y h c f.val))
  right_inv f := Subtype.ext (extend_recover x y h c f.val ((mem_onEdge ..).mp f.property).2)

omit [DecidableEq V] in
theorem partition_count {n : ℕ} [NeZero n] [DecidableEq E] (s t : E → V) (a : E → ℤ) (T : Finset E)
    (i : E) :
    (avoided (n := n) s t a (insert i T)).card + (onEdge (n := n) (s i) (t i) (a i) s t a T).card =
    (avoided (n := n) s t a T).card := by
  classical
  have av : avoided (n := n) s t a (insert i T) =
      (avoided s t a T).filter (fun f => ¬ f (t i) - f (s i) = (a i : ZMod n)) := by
    ext f
    simp [and_comm]
  rw [av, Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not ..

end SeatingAffineGraph
end

section

open Finset Polynomial Filter

namespace SeatingAffineGraph

variable {V E : Type*} [Fintype V]

lemma eventual_eval (s t : E → V) (a : E → ℤ) (T : Finset E) :
    ∀ᶠ n : ℕ in atTop, (characteristic s t a T).eval ((n:ℤ)+1) =
      ((avoided (n := n+1) s t a T).card : ℤ) := by
  classical
  let M : ℤ := ∑ e ∈ T, |a e|
  have hM : 0 ≤ M := Finset.sum_nonneg fun e _ => abs_nonneg _
  have bound (e : E) (he : e ∈ T) : |a e| ≤ M :=
    Finset.single_le_sum (fun i _ => abs_nonneg (a i)) he
  filter_upwards [eventually_ge_atTop ((2*(Fintype.card V:ℤ)+1)*M).toNat] with n hn
  apply eval_characteristic s t a T M hM bound
  have hm : 0 ≤ (2*(Fintype.card V:ℤ)+1)*M := by positivity
  have hn' : (((2*(Fintype.card V:ℤ)+1)*M).toNat : ℤ) ≤ n := by exact_mod_cast hn
  rw [Int.toNat_of_nonneg hm] at hn'
  simpa using (show (2*(Fintype.card V:ℤ)+1)*M < (n:ℤ)+1 by omega)

lemma polynomial_ext_eventual {p q : ℤ[X]}
    (h : ∀ᶠ n : ℕ in atTop, p.eval ((n:ℤ)+1) = q.eval ((n:ℤ)+1)) : p = q := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  apply p.eq_of_infinite_eval_eq q
  apply (Set.infinite_range_of_injective (f := fun k : ℕ => (k:ℤ)+N+1) (by
    intro i j eq; change (i:ℤ)+N+1=(j:ℤ)+N+1 at eq; omega)).mono
  rintro _ ⟨i,rfl⟩
  simpa using hN (i+N) (by omega)

theorem characteristic_empty (s t : E → V) (a : E → ℤ) :
    characteristic s t a ∅ = X ^ Fintype.card V := by
  apply polynomial_ext_eventual
  filter_upwards [eventual_eval s t a ∅] with n h
  rw [h]
  classical
  simp [avoided]

theorem characteristic_zero_loop [DecidableEq E] (s t : E → V) (a : E → ℤ) (T : Finset E) (i : E)
    (he : s i = t i) (h0 : a i = 0) : characteristic s t a (insert i T) = 0 := by
  apply polynomial_ext_eventual
  filter_upwards [eventual_eval s t a (insert i T)] with n h
  rw [h]
  have empty : avoided (n := n+1) s t a (insert i T) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro f hf
    have impossible := (mem_avoided ..).mp hf i (mem_insert_self ..)
    simp [he,h0] at impossible
  simp [empty]

theorem characteristic_unequal_loop [DecidableEq E] (s t : E → V) (a : E → ℤ) (T : Finset E) (i : E)
    (he : s i = t i) (hne : a i ≠ 0) : characteristic s t a (insert i T) = characteristic s t a T := by
  apply polynomial_ext_eventual
  filter_upwards [eventual_eval s t a (insert i T), eventual_eval s t a T,
    eventually_ge_atTop (a i).natAbs] with n hnew hold hn
  rw [hnew,hold]
  congr 2
  ext f
  have nz : (a i : ZMod (n+1)) ≠ 0 := by
    intro h
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h
    apply hne
    apply Int.eq_zero_of_abs_lt_dvd hdvd
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Nat.lt_succ_of_le hn
  simp [he, nz.symm]

/-- Deletion and restriction for the actual integral polynomial, even with other parallel
or repeated constraints. The restriction has one fewer free coordinate. -/
theorem characteristic_deletion [DecidableEq E] [DecidableEq V] (s t : E → V) (a : E → ℤ)
    (T : Finset E) (i : E) (h : s i ≠ t i) :
    characteristic s t a (insert i T) = characteristic s t a T -
      characteristic (replace (s i) (t i) h ∘ s) (replace (s i) (t i) h ∘ t)
        (restricted (t i) (a i) s t a) T := by
  apply polynomial_ext_eventual
  filter_upwards [eventual_eval s t a (insert i T), eventual_eval s t a T,
    eventual_eval (replace (s i) (t i) h ∘ s) (replace (s i) (t i) h ∘ t)
      (restricted (t i) (a i) s t a) T] with n hnew hold hres
  rw [eval_sub,hnew,hold,hres]
  have eq := Fintype.card_congr (restrictionEquiv (n := n+1) (s i) (t i) h (a i) s t a T)
  simp only [Fintype.card_coe] at eq
  have part := partition_count (n := n+1) s t a T i
  omega

end SeatingAffineGraph
end

section

open Finset Polynomial

namespace SeatingAffineGraph

def envelope (v m j : ℕ) : ℤ := if v < j then 0 else m.choose (v-j)

lemma envelope_nonneg (v m j : ℕ) : 0 ≤ envelope v m j := by
  unfold envelope
  split <;> positivity

lemma envelope_mono (v m j : ℕ) : envelope v m j ≤ envelope v (m+1) j := by
  unfold envelope
  split
  · rfl
  · exact_mod_cast Nat.choose_le_choose _ (Nat.le_succ m)

lemma pascal_envelope (v m j : ℕ) :
    envelope (v+1) m j + envelope v m j = envelope (v+1) (m+1) j := by
  by_cases hj : v+1 < j
  · simp [envelope,hj,show v<j by omega]
  by_cases heq : v+1=j
  · subst j; simp [envelope]
  have small : j ≤ v := by omega
  have shift : v+1-j=(v-j)+1 := by omega
  simp [envelope, hj, Nat.not_lt.mpr small, shift, Nat.choose_succ_succ',add_comm]

lemma envelope_empty (v j : ℕ) : |((X ^ v : ℤ[X]).coeff j)| ≤ envelope v 0 j := by
  by_cases eq : v=j
  · subst j; simp [envelope]
  · simpa [Polynomial.coeff_X_pow,Ne.symm eq] using envelope_nonneg v 0 j

/-- The codimension-h coefficient in the circular forbidden-difference count is bounded by
the number of h-element sets of constraints. This bound is uniform over all integer offsets. -/
theorem coefficient_envelope {E : Type*} (T : Finset E) {V : Type*} [Fintype V]
    (s t : E → V) (a : E → ℤ) (j : ℕ) :
    |(characteristic s t a T).coeff j| ≤ envelope (Fintype.card V) T.card j := by
  classical
  induction T using Finset.induction_on generalizing V a with
  | empty =>
    rw [characteristic_empty,card_empty]
    exact envelope_empty _ _
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi]
    by_cases eq : s i = t i
    · by_cases zero : a i = 0
      · rw [characteristic_zero_loop _ _ _ _ _ eq zero]
        simpa using envelope_nonneg (Fintype.card V) (T.card+1) j
      · rw [characteristic_unequal_loop _ _ _ _ _ eq zero]
        exact (ih s t a).trans (envelope_mono ..)
    · rw [characteristic_deletion _ _ _ _ _ eq, coeff_sub]
      let W := {u : V // u ≠ t i}
      have size : Fintype.card V = Fintype.card W + 1 := by
        have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨t i⟩
        have wc : Fintype.card W = Fintype.card V - 1 := by
          simp [W, Fintype.card_subtype_compl]
        omega
      have bound := ih (replace (s i) (t i) eq ∘ s) (replace (s i) (t i) eq ∘ t)
        (restricted (t i) (a i) s t a)
      apply (abs_sub _ _).trans
      calc
        _ ≤ envelope (Fintype.card V) T.card j + envelope (Fintype.card W) T.card j :=
          add_le_add (ih s t a) bound
        _ = envelope (Fintype.card V) (T.card+1) j := by rw [size, pascal_envelope]

theorem codimension_bound {E V : Type*} [Fintype V] (s t : E → V) (a : E → ℤ)
    (T : Finset E) (h : ℕ) (hh : h ≤ Fintype.card V) :
    |(characteristic s t a T).coeff (Fintype.card V - h)| ≤ (T.card.choose h : ℤ) := by
  have b := coefficient_envelope T s t a (Fintype.card V - h)
  simpa [envelope,show ¬Fintype.card V < Fintype.card V-h by omega,
    show Fintype.card V - (Fintype.card V-h) = h by omega] using b

theorem top_coefficient {E V : Type*} [Fintype V] (s t : E → V) (a : E → ℤ)
    (T : Finset E) (proper : ∀ e ∈ T, s e ≠ t e ∨ a e ≠ 0) :
    (characteristic s t a T).coeff (Fintype.card V) = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [characteristic_empty]
  | @insert i T hi ih =>
    have main := ih (fun e he => proper e (mem_insert_of_mem he))
    by_cases eq : s i = t i
    · have hn := (proper i (mem_insert_self ..)).resolve_left (not_not.mpr eq)
      rw [characteristic_unequal_loop _ _ _ _ _ eq hn,main]
    · rw [characteristic_deletion _ _ _ _ _ eq, coeff_sub, main]
      let W := {u : V // u ≠ t i}
      have small : Fintype.card W < Fintype.card V := by
        have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨t i⟩
        simp [W, Fintype.card_subtype_compl,hn]
      have b := coefficient_envelope T (replace (s i) (t i) eq ∘ s) (replace (s i) (t i) eq ∘ t)
        (restricted (t i) (a i) s t a) (Fintype.card V)
      change _ ≤ envelope (Fintype.card W) T.card (Fintype.card V) at b
      simp only [envelope,if_pos small,abs_nonpos_iff] at b
      simp [b]

end SeatingAffineGraph
end

end

section


section

open Finset

namespace SeatingProfileSeries

def Bounded (a : ℕ → ℝ) (A : ℝ) := ∀ k, |a k| ≤ A^k

noncomputable def convolution (a b : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k+1), a i * b (k-i)

theorem bounded_convolution {a b : ℕ → ℝ} {A B : ℝ} (a0 : 0 ≤ A) (b0 : 0 ≤ B)
    (ha : Bounded a A) (hb : Bounded b B) : Bounded (convolution a b) (A+B) := by
  intro k
  unfold convolution
  rw [add_pow]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  have le : i ≤ k := by simpa only [mem_range,Nat.lt_succ_iff] using hi
  have pos : (1:ℝ) ≤ k.choose i := by exact_mod_cast Nat.choose_pos le
  rw [abs_mul]
  calc
    _ ≤ A^i * B^(k-i) := mul_le_mul (ha _) (hb _) (abs_nonneg _) (pow_nonneg a0 _)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) pos

theorem norm_term {a : ℕ → ℝ} {A x : ℝ} (ha : Bounded a A) (hx : 0 ≤ x) (k : ℕ) :
    ‖a k * x^k‖ ≤ (A*x)^k := by
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hx,mul_pow]
  exact mul_le_mul_of_nonneg_right (ha k) (pow_nonneg hx _)

theorem summable_norm {a : ℕ → ℝ} {A x : ℝ} (ha : Bounded a A) (hA : 0 ≤ A) (hx : 0 ≤ x)
    (small : A*x < 1) : Summable fun k : ℕ => ‖a k * x^k‖ :=
  (summable_geometric_of_lt_one (mul_nonneg hA hx) small).of_nonneg_of_le
    (fun _ => norm_nonneg _) (norm_term ha hx)

theorem series_convolution {a b : ℕ → ℝ} {x u v : ℝ}
    (na : Summable fun k => ‖a k*x^k‖) (nb : Summable fun k => ‖b k*x^k‖)
    (sa : HasSum (fun k => a k*x^k) u) (sb : HasSum (fun k => b k*x^k) v) :
    HasSum (fun k => convolution a b k * x^k) (u*v) := by
  have h := hasSum_sum_range_mul_of_summable_norm na nb
  rw [sa.tsum_eq,sb.tsum_eq] at h
  apply h.congr_fun
  intro k
  rw [convolution,Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  have eq : i+(k-i)=k := by simp at hi; omega
  symm
  calc
    a i * x^i * (b (k-i) * x^(k-i)) = a i * b (k-i) * (x^i*x^(k-i)) := by ring
    _ = _ := by rw [←pow_add,eq]

/-- Successively divide the starting series by 1−iX, for 0 ≤ i < v. -/
noncomputable def divided (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => a
  | v+1 => convolution (divided a v) (fun j => (v:ℝ)^j)

noncomputable def radiusCost (A : ℝ) (v : ℕ) : ℝ := A + ∑ i ∈ range v, (i:ℝ)

@[simp] lemma cost_zero (A : ℝ) : radiusCost A 0 = A := by simp [radiusCost]
lemma cost_succ (A : ℝ) (v : ℕ) : radiusCost A (v+1)=radiusCost A v+v := by
  simp [radiusCost,sum_range_succ,add_assoc]

lemma cost_nonneg {A : ℝ} (hA : 0≤A) (v : ℕ) : 0≤radiusCost A v := by
  unfold radiusCost; positivity

lemma cost_bound (A : ℝ) (v : ℕ) : radiusCost A v ≤ A+(v:ℝ)^2 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [cost_succ, Nat.cast_succ]
    nlinarith [show (0:ℝ) ≤ v by positivity]

theorem divided_bound {a : ℕ → ℝ} {A : ℝ} (hA : 0≤A) (ha : Bounded a A) (v : ℕ) :
    Bounded (divided a v) (radiusCost A v) := by
  induction v with
  | zero => simpa [divided] using ha
  | succ v ih =>
    rw [cost_succ]
    exact bounded_convolution (cost_nonneg hA v) (Nat.cast_nonneg v) ih (fun j => by simp)

theorem divided_series {a : ℕ → ℝ} {A x u : ℝ} (hA : 0≤A) (ha : Bounded a A) (hx : 0≤x)
    (sa : HasSum (fun k => a k*x^k) u) (v : ℕ) (small : radiusCost A v*x < 1) :
    HasSum (fun k => divided a v k * x^k) (u * ∏ i ∈ range v, (1-(i:ℝ)*x)⁻¹) := by
  induction v with
  | zero => simpa [divided] using sa
  | succ v ih =>
    rw [cost_succ,add_mul] at small
    have hxv : 0≤(v:ℝ)*x := mul_nonneg (Nat.cast_nonneg _) hx
    have hcx : 0≤radiusCost A v*x := mul_nonneg (cost_nonneg hA _) hx
    have small1 : radiusCost A v*x<1 := by linarith
    have small2 : (v:ℝ)*x<1 := by linarith
    have geom : HasSum (fun k : ℕ => (v:ℝ)^k*x^k) (1-(v:ℝ)*x)⁻¹ := by
      simpa only [←mul_pow] using hasSum_geometric_of_lt_one hxv small2
    have ng := summable_norm (a := fun k : ℕ => (v:ℝ)^k) (A := v)
      (fun k => by simp) (Nat.cast_nonneg v) hx small2
    simpa only [divided,prod_range_succ,mul_assoc] using series_convolution
      (summable_norm (divided_bound hA ha v) (cost_nonneg hA _) hx small1) ng (ih small1) geom

/-- A uniform remainder after keeping orders strictly below L, valid across profiles. -/
theorem remainder {a : ℕ → ℝ} {A x u : ℝ} (hA : 0 ≤ A) (ha : Bounded a A) (hx : 0 ≤ x)
    (small : A*x ≤ 1/2) (hs : HasSum (fun k => a k * x^k) u) (L : ℕ) :
    |u - ∑ k ∈ range L, a k * x^k| ≤ 2*(A*x)^L := by
  let q := A*x
  have q0 : 0 ≤ q := mul_nonneg hA hx
  have q1 : q < 1 := lt_of_le_of_lt small (by norm_num)
  have geo := summable_geometric_of_lt_one q0 q1
  have bound (i : ℕ) : ‖a (i+L)*x^(i+L)‖ ≤ q^L*q^i := by
    simpa [q,pow_add,mul_comm] using norm_term ha hx (i+L)
  have major := geo.mul_left (q^L)
  have ns := major.of_nonneg_of_le (fun i => norm_nonneg _) bound
  have part := hs.summable.sum_add_tsum_nat_add L
  rw [hs.tsum_eq] at part
  calc
    _ = ‖∑' i : ℕ, a (i+L)*x^(i+L)‖ := by rw [←part,Real.norm_eq_abs]; simp
    _ ≤ ∑' i : ℕ, ‖a (i+L)*x^(i+L)‖ := norm_tsum_le_tsum_norm ns
    _ ≤ ∑' i : ℕ, q^L*q^i := ns.tsum_le_tsum bound major
    _ = q^L*(1-q)⁻¹ := by rw [tsum_mul_left,tsum_geometric_of_lt_one q0 q1]
    _ ≤ 2*q^L := by
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg q0 L)
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      change (2:ℝ)⁻¹ ≤ 1 - A*x
      linarith

end SeatingProfileSeries
end

section

open Finset Polynomial SeatingAffineGraph SeatingProfileSeries

namespace SeatingRationalProfiles

noncomputable def normalized (p : ℤ[X]) (u : ℕ) (j : ℕ) : ℝ :=
  if j ≤ u then (p.coeff (u-j) : ℝ) else 0

theorem series_normalized (p : ℤ[X]) (u : ℕ) (hd : p.natDegree ≤ u) {r : ℝ} (hr : r ≠ 0) :
    HasSum (fun k => normalized p u k * r⁻¹^k) (p.eval₂ (Int.castRingHom ℝ) r / r^u) := by
  have sum : (∑ k ∈ range (u+1), normalized p u k*r⁻¹^k) =
      p.eval₂ (Int.castRingHom ℝ) r / r^u := by
    rw [eval₂_eq_sum_range' _ (by omega : p.natDegree<u+1), Finset.sum_div]
    rw [←Finset.sum_range_reflect (fun i => (Int.castRingHom ℝ) (p.coeff i) * r^i / r^u) (u+1)]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ u := by simpa only [mem_range,Nat.lt_succ_iff] using hi
    simp only [normalized,if_pos hi',Nat.add_sub_cancel,Int.coe_castRingHom,inv_pow]
    rw [show r^u = r^(u-i)*r^i from by rw [←pow_add, Nat.sub_add_cancel hi']]
    field_simp
  rw [←sum]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  simp [normalized, show ¬k≤u by simp at hk; omega]

theorem characteristic_degree {V E : Type*} [Fintype V] (s t : E → V) (a : E → ℤ) (T : Finset E) :
    (characteristic s t a T).natDegree ≤ Fintype.card V := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have h := coefficient_envelope T s t a j
  simpa [envelope,hj] using h

theorem normalized_bound {V E : Type*} [Fintype V] (s t : E → V) (a : E → ℤ) (T : Finset E) :
    Bounded (normalized (characteristic s t a T) (Fintype.card V)) (T.card : ℝ) := by
  intro j
  by_cases hj : j ≤ Fintype.card V
  · simp only [normalized,if_pos hj]
    have h := codimension_bound s t a T j hj
    have h' : |((characteristic s t a T).coeff (Fintype.card V-j) : ℤ)| ≤ (T.card : ℤ)^j :=
      h.trans (by exact_mod_cast Nat.choose_le_pow T.card j)
    exact_mod_cast h'
  · simp [normalized,hj]

/-- A single bound, depending on the number of forbidden equations and the number of prescribed
vertices, controls the expansion error uniformly over the integer offsets and the modulus. -/
theorem profile_remainder {V E : Type*} [Fintype V] {n : ℕ} [NeZero n]
    (s t : E → V) (a : E → ℤ) (T : Finset E) (M : ℤ) (hM : 0≤M) (ha : ∀ i∈T, |a i| ≤ M)
    (lift : (2*(Fintype.card V:ℤ)+1)*M < (n:ℤ)) (v L : ℕ)
    (small : radiusCost (T.card : ℝ) v / n ≤ 1/2) :
    let b := divided (normalized (characteristic s t a T) (Fintype.card V)) v
    let x := (n:ℝ)⁻¹
    |((avoided (n := n) s t a T).card : ℝ) / (n:ℝ)^Fintype.card V *
        (∏ i ∈ range v, (1-(i:ℝ)*x)⁻¹) - ∑ j ∈ range L, b j*x^j|
      ≤ 2 * (radiusCost (T.card : ℝ) v / n)^L := by
  let p := characteristic s t a T
  let A : ℝ := T.card
  let u := Fintype.card V
  let x := (n:ℝ)⁻¹
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have nr : 0 ≤ x := by dsimp [x]; positivity
  have bnd := normalized_bound s t a T
  have start := series_normalized p u (characteristic_degree s t a T) hn
  have cast : p.eval₂ (Int.castRingHom ℝ) (n:ℝ) = ((avoided (n := n) s t a T).card : ℝ) := by
    have h := congrArg (Int.castRingHom ℝ) (eval_characteristic s t a T M hM ha lift)
    rw [Polynomial.eval,Polynomial.hom_eval₂] at h
    simpa [p] using h
  rw [cast] at start
  have small' : radiusCost A v*x ≤ 1/2 := by simpa only [A,x,div_eq_mul_inv] using small
  have series := divided_series (Nat.cast_nonneg T.card) bnd nr start v (lt_of_le_of_lt small' (by norm_num))
  simpa only [A,x,div_eq_mul_inv] using remainder (cost_nonneg (Nat.cast_nonneg T.card) v)
    (divided_bound (Nat.cast_nonneg T.card) bnd v) nr small' series L

end SeatingRationalProfiles
end

section

open Finset SeatingAffineGraph

namespace SeatingPlacement

structure Point (V : Type*) where
  coordinate : V
  offset : ℤ

def place {n : ℕ} {V : Type*} (f : V → ZMod n) (p : Point V) : ZMod n :=
  f p.coordinate + (p.offset : ZMod n)

structure Pattern (D V : Type*) where
  domain : D → Point V
  image : D → Point V
  moving : Finset D

variable {D V : Type*} (P : Pattern D V)

abbrev Distinct (D : Type*) := {p : D × D // p.1 ≠ p.2}
abbrev Event := (Distinct D ⊕ Distinct D) ⊕ ↥P.moving

def ends : Event P → Point V × Point V
  | .inl (.inl ij) => (P.domain ij.val.1, P.domain ij.val.2)
  | .inl (.inr ij) => (P.image ij.val.1, P.image ij.val.2)
  | .inr i => (P.domain i.val, P.image i.val)

def source (e : Event P) := (ends P e).1.coordinate
def target (e : Event P) := (ends P e).2.coordinate
def offset (e : Event P) := (ends P e).1.offset - (ends P e).2.offset

def Valid {n : ℕ} (f : V → ZMod n) : Prop :=
  Function.Injective (fun i => place f (P.domain i)) ∧
  Function.Injective (fun i => place f (P.image i)) ∧
  ∀ i ∈ P.moving, place f (P.domain i) ≠ place f (P.image i)

theorem hit_iff {n : ℕ} (f : V → ZMod n) (e : Event P) :
    f (target P e) - f (source P e) = (offset P e : ZMod n) ↔
      place f (ends P e).1 = place f (ends P e).2 := by
  simp only [target,source,offset,place,Int.cast_sub]
  constructor <;> intro h <;> linear_combination -h

theorem valid_iff {n : ℕ} (f : V → ZMod n) :
    Valid P f ↔ ∀ e : Event P, f (target P e)-f (source P e) ≠ (offset P e : ZMod n) := by
  constructor
  · rintro ⟨hd,hi,hm⟩ (e|i) he
    · rcases e with ij|ij
      · exact ij.property (hd ((hit_iff ..).mp he))
      · exact ij.property (hi ((hit_iff ..).mp he))
    · exact hm i.val i.property ((hit_iff ..).mp he)
  · intro avoids
    refine ⟨fun {i j} eq => ?_, fun {i j} eq => ?_, fun i h e => ?_⟩
    · by_contra h
      exact avoids (.inl (.inl ⟨(i,j),h⟩)) ((hit_iff ..).mpr eq)
    · by_contra h
      exact avoids (.inl (.inr ⟨(i,j),h⟩)) ((hit_iff ..).mpr eq)
    · exact avoids (.inr ⟨i,h⟩) ((hit_iff ..).mpr e)

noncomputable def placements {n : ℕ} [NeZero n] [Fintype V] : Finset (V → ZMod n) := by
  classical exact univ.filter (Valid P)

theorem placements_eq {n : ℕ} [NeZero n] [Fintype D] [Fintype V] :
    placements (n := n) P = by
      classical exact avoided (n := n) (source P) (target P) (offset P) univ := by
  classical
  ext f
  simp [placements,valid_iff]

lemma event_bound [Fintype D] : Nat.card (Event P) ≤ 2*Fintype.card D^2+Fintype.card D := by
  classical
  have h := Fintype.card_le_of_injective (@Subtype.val (D×D) (fun e => e.1≠e.2)) Subtype.val_injective
  have c := P.moving.card_le_univ
  simp only [Fintype.card_prod] at h
  simp only [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_coe,Event,pow_two]
  change Fintype.card (Distinct D) ≤ Fintype.card D * Fintype.card D at h
  omega

lemma offset_bound {M : ℤ} (hd : ∀ i, (P.domain i).offset ∈ Set.Icc 0 M)
    (hi : ∀ i, (P.image i).offset ∈ Set.Icc 0 M) (e : Event P) : |offset P e| ≤ M := by
  have difference {x y : ℤ} (a : x ∈ Set.Icc 0 M) (b : y ∈ Set.Icc 0 M) : |x-y| ≤ M :=
    abs_le.mpr ⟨by linarith [a.1,b.2], by linarith [a.2,b.1]⟩
  obtain (ij|ij)|i := e
  · exact difference (hd ij.val.1) (hd ij.val.2)
  · exact difference (hi ij.val.1) (hi ij.val.2)
  · exact difference (hd i.val) (hi i.val)

end SeatingPlacement
end

section

open Finset

namespace SeatingPlacement

theorem extend_injections {D K : Type*} [Fintype D] [Fintype K] (s t : D → K)
    (hs : Function.Injective s) (ht : Function.Injective t) :
    ∃ p : Equiv.Perm K, ∀ i, p (s i) = t i := by
  classical
  let l := Equiv.ofInjective s hs
  let r := Equiv.ofInjective t ht
  let left := l.symm.trans r
  let right : {x : K // x ∉ Set.range s} ≃ {x : K // x ∉ Set.range t} :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_subtype_compl]
      rw [←Fintype.card_congr l, ←Fintype.card_congr r])
  refine ⟨Equiv.subtypeCongr left right, fun i => ?_⟩
  have hi : (l i).val=s i := rfl
  rw [←hi]
  change (Equiv.sumCompl (fun x => x∈Set.range t))
    ((Equiv.sumCongr left right) ((Equiv.sumCompl (fun x => x∈Set.range s)).symm (l i).val)) = _
  rw [Equiv.sumCompl_symm_apply_of_pos (l i).property]
  simp [left,r,l]

/-- Any injective matching between two named lists of d positions has (n−d)! extensions. -/
theorem matching_count {D K : Type*} [Fintype D] [Fintype K] [DecidableEq K] (s t : D → K)
    (hs : Function.Injective s) (ht : Function.Injective t) :
    (by classical exact (univ.filter fun p : Equiv.Perm K => ∀ i, p (s i) = t i).card) =
      (Fintype.card K - Fintype.card D).factorial := by
  classical
  obtain ⟨q,hq⟩ := extend_injections s t hs ht
  let B := univ.image s
  have nB : B.card=Fintype.card D := by simp [B,card_image_of_injective _ hs]
  have same : (univ.filter fun p : Equiv.Perm K => ∀ i, p (s i) = t i) =
      univ.filter fun p : Equiv.Perm K => ∀ x∈B, p x=q x := by
    ext p
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · intro h x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (h i).trans (hq i).symm
    · intro h i
      exact (h _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)).trans (hq i)
  rw [same,SeatingObservationFibers.agreement,nB]

variable {D V : Type*} [Fintype D] [Fintype V] (P : Pattern D V)

noncomputable def matched {n : ℕ} [NeZero n] :
    Finset ((V → ZMod n) × Equiv.Perm (ZMod n)) := by
  classical
  exact (placements P ×ˢ univ).filter (fun z => ∀ i : D,
    z.2 (place z.1 (P.domain i)) = place z.1 (P.image i))

theorem matched_card {n : ℕ} [NeZero n] :
    (matched (n := n) P).card = (placements (n := n) P).card * (n-Fintype.card D).factorial := by
  classical
  have maps : ∀ z ∈ matched (n := n) P, z.1 ∈ placements P :=
    fun z hz => (mem_product.mp (mem_filter.mp hz).1).1
  rw [card_eq_sum_card_fiberwise (t := placements P) (f := Prod.fst) maps]
  calc
    _ = ∑ _f ∈ placements (n := n) P, (n-Fintype.card D).factorial := by
      apply sum_congr rfl
      intro f hf
      let perms := univ.filter (fun p : Equiv.Perm (ZMod n) =>
        ∀ i, p (place f (P.domain i)) = place f (P.image i))
      let emb : Equiv.Perm (ZMod n) ↪ ((V → ZMod n) × Equiv.Perm (ZMod n)) :=
        ⟨fun p => (f,p), fun _ _ eq => congrArg Prod.snd eq⟩
      have fiber : ((matched P).filter fun z => z.1=f) = perms.map emb := by
        ext z
        obtain ⟨g,p⟩ := z
        by_cases hg : g = f
        · subst g
          simp [matched,perms,hf]
          constructor
          · intro hp; exact ⟨p,hp,rfl⟩
          · rintro ⟨q,hq,eq⟩
            have e : q=p := congrArg Prod.snd eq
            simpa [←e] using hq
        · simp [matched,perms,hg]
          intro q _ eq
          exact hg (congrArg Prod.fst eq).symm
      rw [fiber,card_map]
      have ok := (mem_filter.mp hf).2
      have c := matching_count (fun i => place f (P.domain i)) (fun i => place f (P.image i)) ok.1 ok.2.1
      simpa [perms,ZMod.card] using c
    _ = _ := by simp

end SeatingPlacement
end

section

open Finset SeatingPlacement SeatingAffineGraph

namespace SeatingRods

variable {F R : Type*}

abbrev Index (F R : Type*) (length : R → ℕ) := F ⊕ (i : R) × Fin (length i + 1)
abbrev Coord (F R : Type*) := F ⊕ (R × Bool)

def domain (F : Type*) (length : R → ℕ) : Index F R length → Point (Coord F R)
  | .inl f => ⟨.inl f,0⟩
  | .inr ⟨i,j⟩ => ⟨.inr (i,false),j.val⟩

def imagePt (F : Type*) (length : R → ℕ) (sign : R → Bool) : Index F R length → Point (Coord F R)
  | .inl f => ⟨.inl f,0⟩
  | .inr ⟨i,j⟩ => ⟨.inr (i,true),if sign i then (j.val:ℤ) else (length i:ℤ)-j.val⟩

variable [Fintype F] [Fintype R]

noncomputable def pattern (F : Type*) [Fintype F] (length : R → ℕ) (sign : R → Bool) :
    Pattern (Index F R length) (Coord F R) where
  domain := domain F length
  image := imagePt F length sign
  moving := univ.filter (fun i => i.isRight = true)

omit [Fintype F] in
lemma total_ge (length : R → ℕ) (i : R) : length i ≤ ∑ j, length j :=
  single_le_sum (fun j _ => Nat.zero_le (length j)) (mem_univ i)

lemma index_card (length : R → ℕ) :
    Fintype.card (Index F R length) = Fintype.card F + (∑ i, length i) + Fintype.card R := by
  classical
  simp [Index,Fintype.card_sigma,sum_add_distrib,add_assoc]

lemma coord_card : Fintype.card (Coord F R) = Fintype.card F + 2 * Fintype.card R := by
  simp [Coord,Fintype.card_prod,mul_comm]

lemma all_offsets (length : R → ℕ) (sign : R → Bool) (e : Event (pattern F length sign)) :
    |offset (pattern F length sign) e| ≤ ((∑ i, length i : ℕ) : ℤ) := by
  apply offset_bound
  · rintro (f|⟨i,j⟩)
    · exact ⟨le_rfl,by positivity⟩
    · change 0 ≤ (j.val:ℤ) ∧ (j.val:ℤ) ≤ _
      exact ⟨by positivity,by exact_mod_cast (Nat.le_of_lt_succ j.isLt).trans (total_ge length i)⟩
  · rintro (f|⟨i,j⟩)
    · exact ⟨le_rfl,by positivity⟩
    · change (if sign i then (j.val:ℤ) else (length i:ℤ)-j.val) ∈ Set.Icc _ _
      have h := total_ge length i
      have h' := j.isLt
      cases sign i <;> simp only [Bool.false_eq_true,ite_false,ite_true,Set.mem_Icc] <;> omega

omit [Fintype F] [Fintype R] in
private theorem injective_domain (length : R → ℕ) :
    Function.Injective (domain F length) := by
  rintro (f|⟨i,j⟩) (g|⟨k,l⟩) eq
  · congr 1; exact Sum.inl.inj (congrArg Point.coordinate eq)
  · have h := congrArg Point.coordinate eq; simp [domain] at h
  · have h := congrArg Point.coordinate eq; simp [domain] at h
  · have r : i=k := congrArg Prod.fst (Sum.inr.inj (congrArg Point.coordinate eq))
    subst k
    have e : (j.val:ℤ) = l.val := congrArg Point.offset eq
    have same : j=l := Fin.ext (by exact_mod_cast e)
    subst l; rfl

omit [Fintype F] [Fintype R] in
private theorem injective_image (length : R → ℕ) (sign : R → Bool) :
    Function.Injective (imagePt F length sign) := by
  rintro (f|⟨i,j⟩) (g|⟨k,l⟩) eq
  · congr 1; exact Sum.inl.inj (congrArg Point.coordinate eq)
  · have h := congrArg Point.coordinate eq; simp [imagePt] at h
  · have h := congrArg Point.coordinate eq; simp [imagePt] at h
  · have r : i=k := congrArg Prod.fst (Sum.inr.inj (congrArg Point.coordinate eq))
    subst k
    have e := congrArg Point.offset eq
    change (if sign i then (j.val:ℤ) else (length i:ℤ)-j.val) =
      (if sign i then (l.val:ℤ) else (length i:ℤ)-l.val) at e
    have same : j=l := Fin.ext (by cases hb : sign i <;> simp [hb] at e <;> omega)
    subst l; rfl

theorem proper (length : R → ℕ) (sign : R → Bool) (e : Event (pattern F length sign)) :
    source (pattern F length sign) e ≠ target (pattern F length sign) e ∨
      offset (pattern F length sign) e ≠ 0 := by
  obtain (ij|ij)|i := e
  · by_contra! h
    have same : domain F length ij.val.1 = domain F length ij.val.2 := by
      cases h1 : domain F length ij.val.1 with | mk x a =>
        cases h2 : domain F length ij.val.2 with | mk y b =>
          change (domain F length ij.val.1).coordinate = (domain F length ij.val.2).coordinate ∧
            (domain F length ij.val.1).offset - (domain F length ij.val.2).offset=0 at h
          simpa [h1,h2,sub_eq_zero] using h
    exact ij.property (injective_domain length same)
  · by_contra! h
    have same : imagePt F length sign ij.val.1 = imagePt F length sign ij.val.2 := by
      cases h1 : imagePt F length sign ij.val.1 with | mk x a =>
        cases h2 : imagePt F length sign ij.val.2 with | mk y b =>
          change (imagePt F length sign ij.val.1).coordinate = (imagePt F length sign ij.val.2).coordinate ∧
            (imagePt F length sign ij.val.1).offset - (imagePt F length sign ij.val.2).offset=0 at h
          simpa [h1,h2,sub_eq_zero] using h
    exact ij.property (injective_image length sign same)
  · left
    obtain ⟨i,hi⟩ := i
    obtain f|⟨r,j⟩ := i
    · simp [pattern] at hi
    · simp [source,target,ends,pattern,domain,imagePt]

end SeatingRods
end

section

open Finset Polynomial SeatingPlacement SeatingAffineGraph SeatingProfileSeries SeatingRationalProfiles

namespace SeatingPlacement

theorem falling_ratio {n : ℕ} (hn : n ≠ 0) (v : ℕ) (hv : v≤n) :
    (n:ℝ)^v * (n-v).factorial / n.factorial = ∏ i ∈ range v, (1-(i:ℝ)*(n:ℝ)⁻¹)⁻¹ := by
  have fn : (n.factorial:ℝ) ≠ 0 := by positivity
  have rn : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  induction v with
  | zero => simp [fn]
  | succ v ih =>
    have hl : v<n := by omega
    have diff : (n:ℝ) - v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hl.ne')
    have fact : ((n-v).factorial:ℝ) = ((n:ℝ)-v)*(n-(v+1)).factorial := by
      have sub : n-v=(n-(v+1))+1 := by omega
      rw [sub, Nat.factorial_succ, Nat.cast_mul]
      congr 1
      rw [←sub,Nat.cast_sub (by omega)]
    rw [prod_range_succ,←ih hl.le,fact,pow_succ]
    field_simp [rn,fn,diff]

variable {D V : Type*} [Fintype D] [Fintype V] (P : Pattern D V)

noncomputable def polynomial : ℤ[X] := by
  classical exact characteristic (source P) (target P) (offset P) univ

noncomputable def jet (j : ℕ) : ℝ := divided (normalized (polynomial P) (Fintype.card V)) (Fintype.card D) j

noncomputable def cost : ℝ := radiusCost (Nat.card (Event P) : ℝ) (Fintype.card D)

omit [Fintype V] in
theorem cost_bound : cost P ≤ 3*(Fintype.card D:ℝ)^2 + Fintype.card D := by
  have h := SeatingProfileSeries.cost_bound (Nat.card (Event P):ℝ) (Fintype.card D)
  have b : (Nat.card (Event P):ℝ) ≤ 2*(Fintype.card D:ℝ)^2+Fintype.card D := by
    exact_mod_cast event_bound P
  unfold cost
  linarith

theorem match_remainder {n : ℕ} [NeZero n] (hv : Fintype.card D ≤ n)
    (M : ℤ) (hM : 0 ≤ M) (ha : ∀ e, |offset P e| ≤ M)
    (hn : (2*(Fintype.card V:ℤ)+1)*M < (n:ℤ)) (L : ℕ)
    (small : cost P / n ≤ 1/2) :
    |((matched (n := n) P).card:ℝ) / n.factorial * ((n:ℝ)^(Fintype.card D)/(n:ℝ)^(Fintype.card V)) -
        ∑ j ∈ range L, jet P j * (n:ℝ)⁻¹^j| ≤ 2*(cost P/n)^L := by
  classical
  have c : cost P = radiusCost ((univ : Finset (Event P)).card : ℝ) (Fintype.card D) := by
    simp [cost, Nat.card_eq_fintype_card]
  have exp := profile_remainder (n:=n) (source P) (target P) (offset P) univ M hM
    (fun e _ => ha e) hn (Fintype.card D) L (c ▸ small)
  rw [matched_card,Nat.cast_mul,placements_eq]
  have normeq (z : ℝ) : z*(n-Fintype.card D).factorial/n.factorial *
      ((n:ℝ)^(Fintype.card D)/(n:ℝ)^(Fintype.card V)) =
      z/(n:ℝ)^(Fintype.card V) * ∏ i ∈ range (Fintype.card D), (1-(i:ℝ)*(n:ℝ)⁻¹)⁻¹ := by
    rw [←falling_ratio (NeZero.ne n) _ hv]; ring
  rw [normeq,c]
  exact exp

end SeatingPlacement
end

end

section


section

open Finset

namespace SeatingRunCoordinates

variable {n : ℕ} [NeZero n]

structure Marked (n : ℕ) where
  edges : Finset (ZMod n)
  gap : ZMod n
  free : gap ∉ edges

variable (G : Marked n)

def roots := G.edges.filter (fun x => x-1 ∉ G.edges)
def touched := G.edges ∪ G.edges.image (fun x => x+1)

private theorem forward_exists (x : ZMod n) : ∃ j : ℕ, x + j ∉ G.edges := by
  use (G.gap-x).val
  simpa [ZMod.natCast_zmod_val] using G.free

private theorem backward_exists (x : ZMod n) : ∃ j : ℕ, x - (j+1:ℕ) ∉ G.edges := by
  use (x-1-G.gap).val
  convert G.free using 1
  push_cast
  rw [ZMod.natCast_zmod_val]; abel

noncomputable def length (x : ZMod n) := Nat.find (forward_exists G x)
noncomputable def back (x : ZMod n) := Nat.find (backward_exists G x)

theorem ending (x : ZMod n) : x+(length G x : ℕ) ∉ G.edges := Nat.find_spec (forward_exists G x)
theorem preceding (x : ZMod n) : x-((back G x+1:ℕ):ZMod n) ∉ G.edges := Nat.find_spec (backward_exists G x)

theorem before_end (x : ZMod n) {j : ℕ} (h : j < length G x) : x + j ∈ G.edges :=
  not_not.mp (Nat.find_min _ h)

theorem before_back (x : ZMod n) {j : ℕ} (h : j < back G x) : x - ((j+1:ℕ):ZMod n) ∈ G.edges :=
  not_not.mp (Nat.find_min _ h)

theorem length_lt (x : ZMod n) : length G x < n :=
  (Nat.find_min' (forward_exists G x) (m := (G.gap-x).val)
    (by simpa [ZMod.natCast_zmod_val] using G.free)).trans_lt (ZMod.val_lt _)

theorem length_pos {x : ZMod n} (hx : x∈G.edges) : 0 < length G x := by
  by_contra! zero
  have h := ending G x
  simp [Nat.eq_zero_of_le_zero zero,hx] at h

/-- A point j positions into a run, including its terminal vertex, reconstructs j as the
backward distance to the first missing edge. This also proves uniqueness at wrap-around. -/
theorem back_index (r : ↥(roots G)) (j : ℕ) (hj : j ≤ length G r.val) :
    back G (r.val+j) = j := by
  have rootgap := (mem_filter.mp r.property).2
  apply le_antisymm
  · apply Nat.find_min' (backward_exists G _)
    convert rootgap using 1
    push_cast; abel
  · by_contra! smaller
    let k := back G (r.val+j)
    have kh : k+1≤j := smaller
    have loc := before_end G r.val (show j-(k+1)<length G r.val by omega)
    have ng := preceding G (r.val+j)
    apply ng
    change r.val+j-((k+1:ℕ):ZMod n) ∈ G.edges
    rw [add_sub_assoc,←Nat.cast_sub kh]
    exact loc

theorem cover_edge {x : ZMod n} (hx : x∈G.edges) :
    ∃ r : ↥(roots G), ∃ j : Fin (length G r.val), r.val+j.val=x := by
  let b := back G x
  let y := x-b
  have seg (i : ℕ) (hi : i ≤ b) : y+i ∈ G.edges := by
    by_cases eq : i=b
    · simpa [y,eq] using hx
    · have h := before_back G x (show b-i-1 < back G x by change b-i-1<b; omega)
      have cut : b-i-1+1=b-i := by omega
      rw [cut,Nat.cast_sub hi] at h
      have loc : y+(i:ZMod n)=x-((b:ZMod n)-i) := by dsimp [y]; abel
      rwa [loc]
  have yin : y∈G.edges := by simpa using seg 0 (Nat.zero_le _)
  have yprev : y-1 ∉ G.edges := by
    convert preceding G x using 1
    dsimp [y,b]; push_cast; abel
  let r : ↥(roots G) := ⟨y,mem_filter.mpr ⟨yin,yprev⟩⟩
  have le : b<length G r.val := by
    by_contra! hn
    exact ending G y (seg (length G y) hn)
  exact ⟨r,⟨b,le⟩,by change x-b+b=x; abel⟩

theorem cover_vertex {x : ZMod n} (hx : x∈touched G) :
    ∃ r : ↥(roots G), ∃ j : Fin (length G r.val+1), r.val+j.val=x := by
  rcases mem_union.mp hx with he|he
  · obtain ⟨r,j,h⟩ := cover_edge G he
    exact ⟨r,j.castSucc,h⟩
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    obtain ⟨r,j,h⟩ := cover_edge G hz
    refine ⟨r,j.succ,?_⟩
    simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one,←add_assoc,h]

theorem indices_unique (r s : ↥(roots G)) (i j : ℕ)
    (hi : i ≤ length G r.val) (hj : j ≤ length G s.val)
    (same : r.val+(i:ZMod n) = s.val+j) : r=s ∧ i=j := by
  have dist := congrArg (back G) same
  rw [back_index G r i hi,back_index G s j hj] at dist
  subst j
  exact ⟨Subtype.ext (add_right_cancel same),rfl⟩

end SeatingRunCoordinates
end

section

open Finset

namespace SeatingRunCoordinates

variable {n : ℕ} [NeZero n] (G : Marked n)

private theorem record_injective {L : ↥(roots G) → ℕ} (bound : ∀ r, L r ≤ length G r.val+1) :
    Function.Injective (fun p : (r : ↥(roots G)) × Fin (L r) => p.1.val+(p.2.val:ZMod n)) := by
    rintro ⟨r,i⟩ ⟨s,j⟩ eq
    obtain ⟨same,num⟩ := indices_unique G r s i.val j.val
      (by have := i.isLt; have := bound r; omega)
      (by have := j.isLt; have := bound s; omega) eq
    subst s
    have e : i=j := Fin.ext num
    subst j; rfl

noncomputable def edgeEquiv : ((r : ↥(roots G)) × Fin (length G r.val)) ≃ ↥G.edges := by
  let f (p : (r : ↥(roots G)) × Fin (length G r.val)) : ↥G.edges :=
    ⟨p.1.val+p.2.val,before_end G _ p.2.isLt⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b eq
    exact record_injective G (fun _ => Nat.le_succ _) (congrArg Subtype.val eq)
  · intro x
    obtain ⟨r,j,h⟩ := cover_edge G x.property
    exact ⟨⟨r,j⟩,Subtype.ext h⟩

theorem marked_sum : (∑ r : ↥(roots G), length G r.val) = G.edges.card := by
  simpa [Fintype.card_sigma] using Fintype.card_congr (edgeEquiv G)

theorem index_touched (r : ↥(roots G)) (j : ℕ) (hj : j≤length G r.val) : r.val+j∈touched G := by
  cases j with
  | zero =>
    simp only [Nat.cast_zero,add_zero]
    exact mem_union_left _ (mem_filter.mp r.property).1
  | succ j =>
    exact mem_union_right _ (mem_image.mpr ⟨r.val+j,before_end G _ (by omega),by push_cast; abel⟩)

noncomputable def vertexEquiv : ((r : ↥(roots G)) × Fin (length G r.val+1)) ≃ ↥(touched G) := by
  let f (p : (r : ↥(roots G)) × Fin (length G r.val+1)) : ↥(touched G) :=
    ⟨p.1.val+p.2.val,index_touched G _ _ (Nat.le_of_lt_succ p.2.isLt)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b eq
    exact record_injective G (fun _ => le_rfl) (congrArg Subtype.val eq)
  · intro x
    obtain ⟨r,j,h⟩ := cover_vertex G x.property
    exact ⟨⟨r,j⟩,Subtype.ext h⟩

theorem touched_card : (touched G).card = G.edges.card + (roots G).card := by
  have h := Fintype.card_congr (vertexEquiv G)
  simp only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_coe,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul,mul_one,marked_sum] at h
  exact h.symm

end SeatingRunCoordinates
end

section

namespace SeatingRunCoordinates

variable {n : ℕ} [NeZero n] (G : Marked n)

def Preserves (p : Equiv.Perm (ZMod n)) := ∀ x ∈ G.edges, p (x+1)=p x+1 ∨ p (x+1)=p x-1

private lemma propagate {A : Type*} [AddCommGroup A] (f : ℕ → A) (w : A) (L : ℕ)
    (first : f 1 = f 0+w)
    (step : ∀ k<L, f (k+1)=f k+w ∨ f (k+1)=f k-w)
    (noReturn : ∀ k, k+2≤L → f (k+2) ≠ f k) : ∀ k<L, f (k+1)=f k+w := by
  intro k
  induction k with
  | zero => exact fun _ => first
  | succ k ih =>
    intro hk
    apply (step (k+1) hk).resolve_right
    intro reverse
    apply noReturn k (by omega)
    rw [reverse,ih (by omega),add_sub_cancel_right]

noncomputable def positive (p : Equiv.Perm (ZMod n)) (x : ZMod n) : Bool :=
  decide (p (x+1) = p x+1)

theorem straight (hn : 2<n) (p : Equiv.Perm (ZMod n)) (hp : Preserves G p)
    (r : ↥(roots G)) (j : ℕ) (hj : j ≤ length G r.val) :
    p (r.val+j) = if positive p r.val then p r.val+j else p r.val-j := by
  let f := fun k : ℕ => p (r.val+k)
  let L := length G r.val
  have hL : 0<L := length_pos G (Finset.mem_filter.mp r.property).1
  have step (k : ℕ) (hk : k<L) : f (k+1)=f k+1 ∨ f (k+1)=f k-1 := by
    simpa [f,Nat.cast_succ,←add_assoc] using hp _ (before_end G r.val hk)
  have noReturn (k : ℕ) (_hk : k+2 ≤ L) : f (k+2) ≠ f k := by
    intro h
    have h := p.injective h
    change r.val+((k+2:ℕ):ZMod n) = r.val+k at h
    have two : (2:ZMod n)=0 := by push_cast at h; linear_combination h
    have dv : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by exact_mod_cast two)
    exact (Nat.le_of_dvd (by decide : 0<2) dv).not_gt hn
  have firstEq : f 1=f 0+1 ↔ p (r.val+1)=p r.val+1 := by simp [f]
  have accumulate (w : ZMod n) (h : ∀ k<L, f (k+1)=f k+w) : ∀ i≤L, f i = f 0 + i • w := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro he
      rw [h i (by omega),ih (by omega),succ_nsmul,add_assoc]
  by_cases sign : p (r.val+1)=p r.val+1
  · have h := accumulate 1 (propagate f 1 L (firstEq.mpr sign) step noReturn) j hj
    simpa [positive,sign,f] using h
  · have back : f 1=f 0-1 := (step 0 hL).resolve_left (firstEq.not.mpr sign)
    have h := accumulate (-1) (propagate f (-1) L (by simpa [sub_eq_add_neg] using back)
      (fun k hk => by simpa [sub_eq_add_neg] using (step k hk).symm) noReturn) j hj
    simpa [positive,sign,f,sub_eq_add_neg] using h

noncomputable def imageStart (p : Equiv.Perm (ZMod n)) (r : ↥(roots G)) :=
  if positive p r.val then p r.val else p (r.val+(length G r.val:ℕ))

theorem image_coordinates (hn : 2<n) (p : Equiv.Perm (ZMod n)) (hp : Preserves G p)
    (r : ↥(roots G)) (j : Fin (length G r.val+1)) :
    p (r.val+j.val) = imageStart G p r +
      ((if positive p r.val then (j.val:ℤ) else (length G r.val:ℤ)-j.val) : ZMod n) := by
  have h := straight G hn p hp r j.val (Nat.le_of_lt_succ j.isLt)
  have e := straight G hn p hp r (length G r.val) le_rfl
  cases s : positive p r.val
  · simp only [s,imageStart,Bool.false_eq_true,ite_false,Int.cast_natCast] at h e ⊢
    rw [e,h]; abel
  · simpa [imageStart,s] using h

end SeatingRunCoordinates
end

section

open Finset SeatingRunCoordinates

namespace SeatingRodGeometry

variable {n : ℕ} [NeZero n] {R : Type*} [Fintype R]

structure Layout (R : Type*) (n : ℕ) where
  length : R → ℕ
  positive : ∀ r, 0 < length r
  start : R → ZMod n
  disjoint : Function.Injective (fun i : (r : R) × Fin (length r+1) => start i.1+(i.2.val:ZMod n))

variable (Q : Layout R n)

def point (r : R) (j : ℕ) : ZMod n := Q.start r+j

noncomputable def edges : Finset (ZMod n) := by
  classical exact univ.image (fun i : (r : R) × Fin (Q.length r) => point Q i.1 i.2.val)

omit [NeZero n] in
@[simp] lemma mem_edges (x : ZMod n) : x ∈ edges Q ↔ ∃ r : R, ∃ j : Fin (Q.length r), point Q r j.val=x := by
  classical simp [edges]

omit [NeZero n] [Fintype R] in
lemma unique (r s : R) {i j : ℕ} (hi : i ≤ Q.length r) (hj : j ≤ Q.length s)
    (eq : point Q r i = point Q s j) : r=s ∧ i=j := by
  let x : (r : R) × Fin (Q.length r+1) := ⟨r,⟨i,by omega⟩⟩
  let y : (r : R) × Fin (Q.length r+1) := ⟨s,⟨j,by omega⟩⟩
  have hxy : x=y := Q.disjoint eq
  exact ⟨congrArg Sigma.fst hxy,congrArg (fun z => z.2.val) hxy⟩

omit [NeZero n] [Fintype R] in
lemma start_injective : Function.Injective Q.start := by
  intro r s eq
  exact (unique Q r s (Nat.zero_le _) (Nat.zero_le _) (by simpa [point] using eq)).1

omit [NeZero n] in
lemma cardinal : (edges Q).card = ∑ r, Q.length r := by
  classical
  have inj : Function.Injective (fun i : (r : R) × Fin (Q.length r) => point Q i.1 i.2.val) := by
    rintro ⟨r,i⟩ ⟨s,j⟩ eq
    obtain ⟨hr,num⟩ := unique Q r s i.isLt.le j.isLt.le eq
    subst s
    have same : i=j := Fin.ext num
    subst j; rfl
  simp [edges,card_image_of_injective _ inj,Fintype.card_sigma]

omit [NeZero n] in
lemma inside (r : R) {i : ℕ} (hi : i<Q.length r) : point Q r i ∈ edges Q :=
  (mem_edges Q _).mpr ⟨r,⟨i,hi⟩,rfl⟩

omit [NeZero n] in
lemma terminal (r : R) : point Q r (Q.length r) ∉ edges Q := by
  intro h
  obtain ⟨s,j,hj⟩ := (mem_edges Q _).mp h
  obtain ⟨same,num⟩ := unique Q s r j.isLt.le le_rfl hj
  subst s
  exact j.isLt.ne num

omit [NeZero n] in
lemma start_gap (r : R) : Q.start r-1 ∉ edges Q := by
  intro h
  obtain ⟨s,j,hj⟩ := (mem_edges Q _).mp h
  have eq : point Q s (j.val+1) = point Q r 0 := by
    change Q.start s+((j.val+1:ℕ):ZMod n) = Q.start r+(0:ℕ)
    change Q.start s+j.val=Q.start r-1 at hj
    push_cast; linear_combination hj
  have bad := (unique Q s r j.isLt (Nat.zero_le _) eq).2
  omega

omit [NeZero n] in
theorem roots_set : (edges Q).filter (fun x => x-1 ∉ edges Q) = univ.image Q.start := by
  classical
  ext x
  simp only [mem_filter,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨hx,hprev⟩
    obtain ⟨r,j,hj⟩ := (mem_edges Q _).mp hx
    refine ⟨r,?_⟩
    cases hv : j.val with
    | zero => simpa [point,hv] using hj
    | succ k =>
      exfalso
      apply hprev
      have eq : x-1=point Q r k := by rw [←hj,hv]; simp [point,Nat.cast_succ,←add_assoc]
      rw [eq]
      exact inside Q r (by have := j.isLt; omega)
  · rintro ⟨r,rfl⟩
    exact ⟨by simpa [point] using inside Q r (Q.positive r), start_gap Q r⟩

noncomputable def marking (gap : ZMod n) (hg : gap∉edges Q) : Marked n := ⟨edges Q,gap,hg⟩

noncomputable def rootEquiv (gap : ZMod n) (hg : gap ∉ edges Q) : R ≃ ↥(roots (marking Q gap hg)) := by
  classical
  have eq : roots (marking Q gap hg) = univ.image Q.start := roots_set Q
  let embed (r : R) : ↥(roots (marking Q gap hg)) :=
    ⟨Q.start r, by rw [eq]; exact mem_image.mpr ⟨r,mem_univ _,rfl⟩⟩
  refine Equiv.ofBijective embed ⟨fun _ _ h => start_injective Q (congrArg Subtype.val h),?_⟩
  intro x
  have hx : x.val ∈ univ.image Q.start := (congrArg (fun S : Finset (ZMod n) => x.val ∈ S) eq).mp x.property
  obtain ⟨r,_,hr⟩ := mem_image.mp hx
  exact ⟨r,Subtype.ext hr⟩

@[simp] lemma rootEquiv_val (gap : ZMod n) (hg : gap ∉ edges Q) (r : R) :
    (rootEquiv Q gap hg r).val=Q.start r := rfl

omit [NeZero n] in
theorem touched_index (gap : ZMod n) (hg : gap ∉ edges Q) {x : ZMod n}
    (hx : x∈touched (marking Q gap hg)) : ∃ r : R, ∃ j : Fin (Q.length r+1), point Q r j.val=x := by
  rcases mem_union.mp hx with he|he
  · obtain ⟨r,j,h⟩ := (mem_edges Q _).mp he
    exact ⟨r,j.castSucc,h⟩
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    obtain ⟨r,j,h⟩ := (mem_edges Q _).mp hy
    exact ⟨r,j.succ,by simp only [Fin.val_succ,point,Nat.cast_succ,←add_assoc] at *; rw [h]⟩

lemma recovered_length (gap : ZMod n) (hg : gap∉edges Q) (r : R) :
    length (marking Q gap hg) (Q.start r) = Q.length r := by
  apply le_antisymm
  · by_contra! h
    exact terminal Q r (before_end (marking Q gap hg) (Q.start r) h)
  · by_contra! h
    exact ending (marking Q gap hg) (Q.start r) (inside Q r h)

end SeatingRodGeometry
end

section

open Finset SeatingPlacement SeatingRunCoordinates SeatingRods

namespace SeatingPlacement

@[simp] lemma mem_matched {n : ℕ} [NeZero n] {D W : Type*} [Fintype D] [Fintype W]
    (P : Pattern D W) (f : W → ZMod n) (p : Equiv.Perm (ZMod n)) :
    (f,p) ∈ matched P ↔ Valid P f ∧ ∀ i, p (place f (P.domain i)) = place f (P.image i) := by
  classical
  simp [matched,placements]

end SeatingPlacement

namespace SeatingCanonicalProfile

variable {n : ℕ} [NeZero n] {F R : Type*} [Fintype F] [Fintype R]

variable (G : Marked n) (p : Equiv.Perm (ZMod n)) (f : F → ZMod n) (b : R ≃ ↥(roots G))

noncomputable def widths (i : R) := length G (b i).val
noncomputable def signs (i : R) := positive p (b i).val
noncomputable def coords : Coord F R → ZMod n
  | .inl i => f i
  | .inr ⟨r,false⟩ => (b r).val
  | .inr ⟨r,true⟩ => imageStart G p (b r)

noncomputable abbrev P := pattern F (widths G b) (signs G p b)

private lemma dom_injective (hf : Function.Injective f) (outside : ∀ i, f i ∉ touched G) :
    Function.Injective (fun i => place (coords G p f b) ((P G p b).domain i)) := by
  rintro (i|⟨r,j⟩) (k|⟨s,l⟩) eq
  · apply congrArg Sum.inl; apply hf
    simpa [P,pattern,domain,coords,place] using eq
  · have h : f i = (b s).val + l.val := by simpa [P,pattern,domain,coords,place] using eq
    exact False.elim (outside i (h ▸ index_touched G (b s) l.val (Nat.le_of_lt_succ l.isLt)))
  · have h : f k = (b r).val + j.val := by simpa [P,pattern,domain,coords,place] using eq.symm
    exact False.elim (outside k (h ▸ index_touched G (b r) j.val (Nat.le_of_lt_succ j.isLt)))
  · have h : (b r).val+j.val=(b s).val+l.val := by simpa [P,pattern,domain,coords,place] using eq
    obtain ⟨root,idx⟩ := indices_unique G (b r) (b s) j.val l.val (Nat.le_of_lt_succ j.isLt)
      (Nat.le_of_lt_succ l.isLt) h
    have rs := b.injective root
    subst s
    have jl : j=l := Fin.ext idx
    subst l; rfl

private lemma matching (hn : 2 < n) (hp : Preserves G p) (fixed : ∀ i, p (f i)=f i)
    (i : Index F R (widths G b)) : p (place (coords G p f b) ((P G p b).domain i)) =
      place (coords G p f b) ((P G p b).image i) := by
  obtain i|⟨r,j⟩ := i
  · simp [P,pattern,domain,imagePt,coords,place,fixed]
  · have h := image_coordinates G hn p hp (b r) j
    cases hb : positive p (b r).val <;> simpa [P,pattern,domain,imagePt,coords,place,widths,signs,hb] using h

/-- Every circular edge marking with all incident vertices moved, together with an ordered
selection of its other fixed vertices, gives an actual labelled interval profile. -/
theorem canonical (hn : 2 < n) (hp : Preserves G p) (hf : Function.Injective f)
    (fixed : ∀ i, p (f i)=f i) (outside : ∀ i, f i ∉ touched G)
    (moves : ∀ x ∈ touched G, p x ≠ x) : (coords G p f b,p) ∈ matched (P G p b) := by
  classical
  have eq := matching G p f b hn hp fixed
  have inj := dom_injective G p f b hf outside
  have ok : Valid (P G p b) (coords G p f b) := by
    refine ⟨inj,fun {i j} e => inj (p.injective ((eq i).trans (e.trans (eq j).symm))),?_⟩
    rintro (i|⟨r,j⟩) hi
    · simp [P,pattern] at hi
    · rw [←eq]
      apply Ne.symm
      apply moves
      simpa [P,pattern,domain,coords,place] using index_touched G (b r) j.val (Nat.le_of_lt_succ j.isLt)
  exact (mem_matched ..).mpr ⟨ok,eq⟩

omit [Fintype R] in
theorem canonical_lengths_pos (r : R) : 0 < widths G b r :=
  length_pos G (mem_filter.mp (b r).property).1

theorem canonical_lengths_sum : (∑ r, widths G b r) = G.edges.card := by
  unfold widths
  rw [←marked_sum G]
  exact b.sum_comp (fun x => length G x.val)

end SeatingCanonicalProfile
end

section

open Finset SeatingPlacement SeatingRods SeatingRunCoordinates SeatingRodGeometry

namespace SeatingDecodeProfile

variable {F R : Type*} [Fintype F] [Fintype R] {n : ℕ} [NeZero n]
variable (w : R → ℕ) (s : R → Bool) (f : Coord F R → ZMod n) (p : Equiv.Perm (ZMod n))
variable (hw : ∀ r, 0<w r) (data : (f,p) ∈ matched (pattern F w s))

noncomputable def layout : Layout R n where
  length := w
  positive := hw
  start := fun r => f (.inr (r,false))
  disjoint := by
    have inj := ((mem_matched ..).mp data).1.1
    rintro ⟨r,j⟩ ⟨q,k⟩ h
    have eq : place f ((pattern F w s).domain (.inr ⟨r,j⟩)) =
        place f ((pattern F w s).domain (.inr ⟨q,k⟩)) := by simpa [place,pattern,domain] using h
    exact Sum.inr.inj (inj eq)

include data in
theorem fixed (i : F) : p (f (.inl i))=f (.inl i) := by
  simpa [pattern,place,domain,imagePt] using ((mem_matched ..).mp data).2 (.inl i)

include data in
theorem fixed_injective : Function.Injective (fun i : F => f (.inl i)) := by
  intro i j h
  have inj := ((mem_matched ..).mp data).1.1
  apply Sum.inl.inj (inj (a₁ := Sum.inl i) (a₂ := Sum.inl j) ?_)
  simpa [place,pattern,domain] using h

include data in
theorem at_index (r : R) (i : ℕ) (h : i ≤ w r) :
    p (f (.inr (r,false))+(i:ZMod n)) = f (.inr (r,true)) +
      (if s r then (i:ZMod n) else (w r:ZMod n)-i) := by
  have eq := ((mem_matched ..).mp data).2 (.inr ⟨r,⟨i,by omega⟩⟩)
  cases hs : s r <;> simpa [pattern,place,domain,imagePt,hs] using eq

include data in
theorem changes (r : R) (i : ℕ) (h : i ≤ w r) :
    p (f (.inr (r,false))+(i:ZMod n)) ≠ f (.inr (r,false))+i := by
  let j : Index F R w := .inr ⟨r,⟨i,by omega⟩⟩
  have moves := ((mem_matched ..).mp data).1.2.2 j (by simp [j,pattern])
  have eq := ((mem_matched ..).mp data).2 j
  have ne : p (place f ((pattern F w s).domain j)) ≠ place f ((pattern F w s).domain j) :=
    fun h0 => moves (h0.symm.trans eq)
  simpa [j,pattern,place,domain] using ne

include data in
theorem free_of_fixed (i : F) (r : R) (j : ℕ) (hj : j ≤ w r) :
    f (.inl i) ≠ f (.inr (r,false))+(j:ZMod n) := by
  intro h
  have eq : place f ((pattern F w s).domain (.inl i)) =
      place f ((pattern F w s).domain (.inr ⟨r,⟨j,by omega⟩⟩)) := by
    simpa [pattern,place,domain] using h
  have impossible := ((mem_matched ..).mp data).1.1 eq
  cases impossible

include data in
theorem along_edge (r : R) (i : ℕ) (hi : i<w r) :
    p (f (.inr (r,false))+(i:ZMod n)+1) =
      if s r then p (f (.inr (r,false))+(i:ZMod n))+1 else p (f (.inr (r,false))+(i:ZMod n))-1 := by
  have left := at_index w s f p data r (i+1) hi
  have right := at_index w s f p data r i hi.le
  cases hs : s r <;> simp [hs,Nat.cast_succ,←add_assoc] at left right ⊢ <;> rw [left,right] <;> abel


theorem preserves (gap : ZMod n) (hg : gap∉edges (layout w s f p hw data)) : Preserves (marking (layout w s f p hw data) gap hg) p := by
  intro x hx
  obtain ⟨r,j,hr⟩ := (mem_edges (layout w s f p hw data) _).mp hx
  subst x
  have h := along_edge w s f p data r j.val j.isLt
  cases hs : s r <;> simp [hs] at h
  · exact Or.inr h
  · exact Or.inl h

theorem moves_touched (gap : ZMod n) (hg : gap∉edges (layout w s f p hw data)) {x : ZMod n}
    (hx : x∈touched (marking (layout w s f p hw data) gap hg)) : p x ≠ x := by
  obtain ⟨r,j,rfl⟩ := touched_index (layout w s f p hw data) gap hg hx
  exact changes w s f p data r j.val (Nat.le_of_lt_succ j.isLt)

theorem fixed_outside (gap : ZMod n) (hg : gap∉edges (layout w s f p hw data)) (i : F) :
    f (.inl i) ∉ touched (marking (layout w s f p hw data) gap hg) := by
  intro e
  obtain ⟨r,j,h⟩ := touched_index (layout w s f p hw data) gap hg e
  exact free_of_fixed w s f p data i r j.val (Nat.le_of_lt_succ j.isLt) h.symm

theorem recover_sign (hn : 2<n) (r : R) :
    positive p (((layout w s f p hw data)).start r) = s r := by
  have h := along_edge w s f p data r 0 (hw r)
  cases hs : s r
  · simp only [hs, Bool.false_eq_true,ite_false,Nat.cast_zero,add_zero] at h
    have ne : p (((layout w s f p hw data)).start r+1) ≠ p (((layout w s f p hw data)).start r)+1 := by
      intro e
      change p (f (.inr (r,false))+1)=p (f (.inr (r,false)))+1 at e
      have bad : (2:ZMod n)=0 := by linear_combination h - e
      have dv : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by exact_mod_cast bad)
      exact (Nat.le_of_dvd (by decide : 0<2) dv).not_gt hn
    simp [positive,ne]
  · simp only [hs,ite_true,Nat.cast_zero,add_zero] at h
    change decide (p (f (.inr (r,false))+1)=p (f (.inr (r,false)))+1)=true
    simp [h]

theorem recover_image (hn : 2<n) (gap : ZMod n) (hg : gap∉edges (layout w s f p hw data)) (r : R) :
    imageStart (marking (layout w s f p hw data) gap hg) p (rootEquiv (layout w s f p hw data) gap hg r) = f (.inr (r,true)) := by
  rw [imageStart,rootEquiv_val,recover_sign w s f p hw data hn,recovered_length]
  have lo := at_index w s f p data r 0 (Nat.zero_le _)
  have hi := at_index w s f p data r (w r) le_rfl
  cases hs : s r
  · simpa [hs,layout] using hi
  · simpa [hs,layout] using lo

end SeatingDecodeProfile
end

section

open Finset SeatingPlacement SeatingRods SeatingRunCoordinates

namespace SeatingTagged

variable {F R : Type*} {n k : ℕ} [NeZero n] [Fintype F] [Fintype R]

structure Code (F R : Type*) (n : ℕ) where
  widths : R → ℕ
  signs : R → Bool
  positions : Coord F R → ZMod n
  perm : Equiv.Perm (ZMod n)

theorem Code.eq_fields {x y : Code F R n} :
    x.widths = y.widths → x.signs = y.signs → x.positions = y.positions → x.perm = y.perm → x=y := by
  cases x; cases y; simp_all

structure GoodCode (c : Code F R n) (k : ℕ) : Prop where
  pos : ∀ r, 0<c.widths r
  sum : ∑ r, c.widths r = k
  matchPerm : (c.positions,c.perm) ∈ matched (pattern F c.widths c.signs)

structure Record (F R : Type*) (n : ℕ) where
  edges : Finset (ZMod n)
  roots : R → ZMod n
  fixed : F → ZMod n
  perm : Equiv.Perm (ZMod n)

theorem Record.eq_fields {x y : Record F R n} :
    x.edges = y.edges → x.roots = y.roots → x.fixed = y.fixed → x.perm = y.perm → x=y := by
  cases x; cases y; simp_all

structure GoodRecord (d : Record F R n) (k : ℕ) : Prop where
  card : d.edges.card=k
  root_inj : Function.Injective d.roots
  root_image : univ.image d.roots = d.edges.filter (fun x => x-1∉d.edges)
  fixed_inj : Function.Injective d.fixed
  fixed_points : ∀ i, d.perm (d.fixed i)=d.fixed i
  outside : ∀ i, d.fixed i ∉ d.edges ∪ d.edges.image (fun x => x+1)
  moves : ∀ x∈d.edges ∪ d.edges.image (fun z => z+1), d.perm x ≠ x
  preserves : ∀ x∈d.edges, d.perm (x+1)=d.perm x+1 ∨ d.perm (x+1)=d.perm x-1

abbrev Codes (F R : Type*) [Fintype F] [Fintype R] (n k : ℕ) [NeZero n] :=
  {c : Code F R n // GoodCode c k}
abbrev Records (F R : Type*) [Fintype F] [Fintype R] (n k : ℕ) [NeZero n] :=
  {d : Record F R n // GoodRecord d k}

noncomputable def graph (E : Finset (ZMod n)) (h : E.card<n) : Marked n := by
  have small : E ≠ univ := by
    rintro rfl
    simp [ZMod.card] at h
  have missing : ∃ x, x ∉ E := by simpa [Finset.eq_univ_iff_forall] using small
  exact ⟨E,missing.choose,missing.choose_spec⟩

variable (c : Codes F R n k) (d : Records F R n k) (hk : k<n)

noncomputable abbrev lay :=
  SeatingDecodeProfile.layout c.val.widths c.val.signs c.val.positions c.val.perm c.property.pos c.property.matchPerm

lemma edge_count : (SeatingRodGeometry.edges (lay c)).card=k :=
  (SeatingRodGeometry.cardinal (lay c)).trans c.property.sum

noncomputable def toRecord : Records F R n k := by
  let Q := lay c
  let G := graph (SeatingRodGeometry.edges Q) ((edge_count c).trans_lt hk)
  let result : Record F R n := ⟨G.edges,Q.start,fun i => c.val.positions (.inl i),c.val.perm⟩
  let w := c.val.widths
  let s := c.val.signs
  let f := c.val.positions
  let p := c.val.perm
  have hw := c.property.pos
  have hm := c.property.matchPerm
  exact ⟨result,
    ⟨edge_count c,SeatingRodGeometry.start_injective Q,(SeatingRodGeometry.roots_set Q).symm,
     SeatingDecodeProfile.fixed_injective w s f p hm,SeatingDecodeProfile.fixed w s f p hm,
     SeatingDecodeProfile.fixed_outside w s f p hw hm G.gap G.free,
     fun _ hx => SeatingDecodeProfile.moves_touched w s f p hw hm G.gap G.free hx,
     SeatingDecodeProfile.preserves w s f p hw hm G.gap G.free⟩⟩

noncomputable abbrev marked := graph d.val.edges (d.property.card.trans_lt hk)

noncomputable def labels : R ≃ ↥(roots (marked d hk)) := by
  let embed (r : R) : ↥(roots (marked d hk)) :=
    ⟨d.val.roots r, (congrArg (fun S : Finset (ZMod n) => d.val.roots r ∈ S)
      d.property.root_image).mp (mem_image.mpr ⟨r,mem_univ _,rfl⟩)⟩
  refine Equiv.ofBijective embed ⟨fun _ _ h => d.property.root_inj (congrArg Subtype.val h),?_⟩
  intro x
  have h : x.val ∈ univ.image d.val.roots :=
    (congrArg (fun S : Finset (ZMod n) => x.val ∈ S) d.property.root_image).mpr x.property
  obtain ⟨r,_,eq⟩ := mem_image.mp h
  exact ⟨r,Subtype.ext eq⟩

@[simp] lemma labels_apply (r : R) : (labels d hk r).val=d.val.roots r := rfl

noncomputable def fromRecord (hn : 2<n) : Codes F R n k := by
  let G := marked d hk
  let b := labels d hk
  let p := d.val.perm
  let f := d.val.fixed
  let c : Code F R n := ⟨SeatingCanonicalProfile.widths G b,SeatingCanonicalProfile.signs G p b,
    SeatingCanonicalProfile.coords G p f b,p⟩
  exact ⟨c,⟨SeatingCanonicalProfile.canonical_lengths_pos G b,
    (SeatingCanonicalProfile.canonical_lengths_sum G b).trans d.property.card,
    SeatingCanonicalProfile.canonical G p f b hn d.property.preserves d.property.fixed_inj
      d.property.fixed_points d.property.outside d.property.moves⟩⟩

end SeatingTagged
end

section

open Finset SeatingPlacement SeatingRods SeatingRunCoordinates SeatingRodGeometry

namespace SeatingTagged

variable {F R : Type*} {n k : ℕ} [NeZero n] [Fintype F] [Fintype R]

theorem record_then_profile (hn : 2<n) (hk : k<n) (c : Codes F R n k) :
    fromRecord (toRecord c hk) hk hn = c := by
  let d := toRecord c hk
  let G := marked d hk
  let Q := lay c
  have hg : G.gap ∉ edges Q := G.free
  apply Subtype.ext
  apply Code.eq_fields
  · funext r
    change length G (Q.start r)=c.val.widths r
    exact recovered_length Q G.gap hg r
  · funext r
    change positive c.val.perm (Q.start r)=c.val.signs r
    exact SeatingDecodeProfile.recover_sign c.val.widths c.val.signs c.val.positions c.val.perm
      c.property.pos c.property.matchPerm hn r
  · funext v
    obtain i|⟨r,orientation⟩ := v
    · rfl
    · cases orientation
      · rfl
      · change imageStart G c.val.perm (labels d hk r)=c.val.positions (.inr (r,true))
        have e : (labels d hk r : ↥(roots G)) = rootEquiv Q G.gap hg r := Subtype.ext rfl
        rw [e]
        exact SeatingDecodeProfile.recover_image c.val.widths c.val.signs c.val.positions c.val.perm
          c.property.pos c.property.matchPerm hn G.gap hg r
  · rfl

theorem profile_then_record (hn : 2<n) (hk : k<n) (d : Records F R n k) :
    toRecord (fromRecord d hk hn) hk = d := by
  let c := fromRecord d hk hn
  let G := marked d hk
  let b := labels d hk
  apply Subtype.ext
  apply Record.eq_fields
  · change edges (lay c)=d.val.edges
    ext x
    rw [mem_edges]
    constructor
    · rintro ⟨r,j,h⟩
      change (b r).val+j.val=x at h
      rw [←h]
      exact before_end G (b r).val j.isLt
    · intro he
      obtain ⟨r,j,coordinate⟩ := cover_edge G he
      obtain ⟨i,rfl⟩ := b.surjective r
      exact ⟨i,j,coordinate⟩
  · rfl
  · rfl
  · rfl

/-- Ordered circular runs, their orientations, and selected fixed positions give a bijection
with actual labelled partial events for permutations. Every record has a unique encoding. -/
noncomputable def bijection (hn : 2<n) (hk : k<n) : Codes F R n k ≃ Records F R n k where
  toFun c := toRecord c hk
  invFun d := fromRecord d hk hn
  left_inv := record_then_profile hn hk
  right_inv := profile_then_record hn hk

end SeatingTagged
end

end

section


section

open Finset SeatingRods SeatingPlacement SeatingTagged

namespace SeatingTagged

variable {F R : Type*} [Fintype F] [Fintype R] {n k : ℕ} [NeZero n]

noncomputable def allowed (R : Type*) [Fintype R] (k : ℕ) : Finset (R → ℕ) := by
  classical
  exact (Fintype.piFinset (fun _ : R => Icc 1 k)).filter (fun w => ∑ r, w r = k)

theorem allowed_iff (w : R → ℕ) : w ∈ allowed R k ↔ (∀ r, 0<w r) ∧ ∑ r, w r=k := by
  classical
  simp only [allowed,mem_filter,Fintype.mem_piFinset,mem_Icc]
  constructor
  · rintro ⟨hr,e⟩; exact ⟨fun r => (hr r).1,e⟩
  · rintro ⟨h,e⟩
    exact ⟨fun r => ⟨h r,(single_le_sum (fun i _ => Nat.zero_le (w i)) (mem_univ r)).trans e.le⟩,e⟩

noncomputable def widthEquiv :
    Codes F R n k ≃ (w : ↥(allowed R k)) × (s : R → Bool) × ↥(matched (n:=n) (pattern F w.val s)) where
  toFun c := ⟨⟨c.val.widths,(allowed_iff _).mpr ⟨c.property.pos,c.property.sum⟩⟩,
    c.val.signs,⟨(c.val.positions,c.val.perm),c.property.matchPerm⟩⟩
  invFun
    | ⟨w,s,z⟩ => ⟨⟨w.val,s,z.val.1,z.val.2⟩,⟨((allowed_iff _).mp w.property).1,
      ((allowed_iff _).mp w.property).2,z.property⟩⟩
  left_inv := fun _ => rfl
  right_inv := fun ⟨_,_,_⟩ => rfl

open scoped Classical in
theorem profiles_card : Nat.card (Codes F R n k) =
    ∑ w ∈ allowed R k, ∑ s : R → Bool, (matched (n:=n) (pattern F w s)).card := by
  classical
  rw [Nat.card_congr (widthEquiv (F:=F) (R:=R) (n:=n) (k:=k))]
  simp [Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_attach (allowed R k) (fun w => ∑ s : R → Bool, (matched (n:=n) (pattern F w s)).card)

open scoped Classical in
theorem records_card (hn : 2<n) (hk : k<n) : Nat.card (Records F R n k) =
    ∑ w ∈ allowed R k, ∑ s : R → Bool, (matched (n:=n) (pattern F w s)).card := by
  rw [←Nat.card_congr (bijection (F:=F) (R:=R) hn hk),profiles_card]

end SeatingTagged
end

section

open Finset SeatingPlacement

namespace SeatingTagged

variable {F R : Type*} [Fintype F] [Fintype R] {n k : ℕ} [NeZero n]

def incident (E : Finset (ZMod n)) := E ∪ E.image (fun x => x+1)
def starts (E : Finset (ZMod n)) := E.filter (fun x => x-1∉E)
abbrev EdgePair (n : ℕ) := Finset (ZMod n) × Equiv.Perm (ZMod n)

noncomputable def possible (n k : ℕ) [NeZero n] : Finset (EdgePair n) := by
  classical
  exact univ.filter (fun z => z.1.card=k ∧
    (∀ x∈incident z.1, z.2 x ≠ x) ∧ (∀ x∈z.1, z.2 (x+1)=z.2 x+1 ∨ z.2 (x+1)=z.2 x-1))

noncomputable def available (q : EdgePair n) : Finset (ZMod n) := by
  classical exact univ.filter (fun x => x ∉ incident q.1 ∧ q.2 x=x)

@[simp] lemma mem_possible (z : EdgePair n) : z∈possible n k ↔ z.1.card=k ∧
    (∀ x∈incident z.1, z.2 x ≠ x) ∧ (∀ x∈z.1, z.2 (x+1)=z.2 x+1 ∨ z.2 (x+1)=z.2 x-1) := by
  classical simp [possible]
@[simp] lemma mem_available (q : EdgePair n) (x : ZMod n) :
    x∈available q ↔ x ∉ incident q.1 ∧ q.2 x=x := by
  classical simp [available]

private noncomputable def labelRoots (d : Records F R n k) : R ≃ ↥(starts d.val.edges) := by
  let y : R → ↥(starts d.val.edges) := fun r => ⟨d.val.roots r,
    (congrArg (fun S : Finset (ZMod n) => d.val.roots r ∈ S) d.property.root_image).mp
      (mem_image.mpr ⟨r,mem_univ _,rfl⟩)⟩
  refine Equiv.ofBijective y ⟨fun _ _ e => d.property.root_inj (congrArg Subtype.val e),?_⟩
  intro x
  have hx : x.val∈univ.image d.val.roots :=
    (congrArg (fun S : Finset (ZMod n) => x.val∈S) d.property.root_image).mpr x.property
  obtain ⟨r,_,eq⟩ := mem_image.mp hx
  exact ⟨r,Subtype.ext eq⟩

private noncomputable def labelFixed (d : Records F R n k) : F ↪ ↥(available (d.val.edges,d.val.perm)) where
  toFun i := ⟨d.val.fixed i, (mem_available ..).mpr ⟨d.property.outside _,d.property.fixed_points _⟩⟩
  inj' _ _ eq := d.property.fixed_inj (congrArg Subtype.val eq)

private theorem image_of_equiv {I K : Type*} [Fintype I] [DecidableEq K] (Y : Finset K) (e : I ≃ ↥Y) :
    univ.image (fun i => (e i).val)=Y := by
  ext x
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩; exact (e i).property
  · intro hx; exact ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩

/-- After fixing the underlying permutation and its selected edges, runs can be labelled by
any bijection and the extra fixed vertices by any injection into the eligible diagonals. -/
noncomputable def multiplicities : Records F R n k ≃ (q : ↥(possible n k)) ×
    ((R ≃ ↥(starts q.val.1)) × (F ↪ ↥(available q.val))) where
  toFun d := ⟨⟨(d.val.edges,d.val.perm),(mem_possible ..).mpr
      ⟨d.property.card,d.property.moves,d.property.preserves⟩⟩,labelRoots d,labelFixed d⟩
  invFun
    | ⟨q,b,f⟩ => ⟨⟨q.val.1,fun r => (b r).val,fun i => (f i).val,q.val.2⟩,
        ⟨((mem_possible ..).mp q.property).1,Subtype.val_injective.comp b.injective,
         image_of_equiv _ b,Subtype.val_injective.comp f.injective,
         fun i => ((mem_available ..).mp (f i).property).2,
         fun i => ((mem_available ..).mp (f i).property).1,
         ((mem_possible ..).mp q.property).2.1,((mem_possible ..).mp q.property).2.2⟩⟩
  left_inv d := rfl
  right_inv := fun ⟨⟨⟨E,p⟩,h⟩,b,f⟩ => by
    apply Sigma.ext (by rfl)
    apply heq_of_eq
    apply Prod.ext
    · apply Equiv.ext; intro i; exact Subtype.ext rfl
    · apply Function.Embedding.ext; intro i; exact Subtype.ext rfl

theorem label_count {I K : Type*} [Fintype I] [Fintype K] :
    Nat.card (I ≃ K) = if Fintype.card K=Fintype.card I then (Fintype.card I).factorial else 0 := by
  classical
  split
  · rename_i h
    let e := Fintype.equivOfCardEq h.symm
    rw [Nat.card_congr (Equiv.equivCongr (Equiv.refl I) e.symm),Nat.card_eq_fintype_card,Fintype.card_perm]
  · rename_i h
    have : IsEmpty (I ≃ K) := ⟨fun e => h (Fintype.card_congr e).symm⟩
    exact Nat.card_of_isEmpty

theorem records_moment :
    Nat.card (Records F R n k) =
    ∑ q ∈ possible n k, (if (starts q.1).card=Fintype.card R then (Fintype.card R).factorial else 0) *
      ((available q).card.choose (Fintype.card F) * (Fintype.card F).factorial) := by
  classical
  rw [Nat.card_congr (multiplicities (F:=F) (R:=R) (n:=n) (k:=k)),Nat.card_sigma]
  simp only [Nat.card_prod,label_count,Fintype.card_coe]
  have emb (q : EdgePair n) : Nat.card (F ↪ ↥(available q)) =
      (available q).card.choose (Fintype.card F)*(Fintype.card F).factorial := by
    rw [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_coe,Nat.descFactorial_eq_factorial_mul_choose,mul_comm]
  simp_rw [emb]
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach (possible n k) (fun q => (if (starts q.1).card=Fintype.card R then
    (Fintype.card R).factorial else 0) * ((available q).card.choose (Fintype.card F) * (Fintype.card F).factorial))

end SeatingTagged
end

section

open Finset SeatingPlacement SeatingRods

open scoped Classical

namespace SeatingTagged

variable {n : ℕ} [NeZero n]

noncomputable def mixed (n k r : ℕ) [NeZero n] : ℕ :=
  ∑ q ∈ possible n k, (available q).card.choose r

noncomputable def layer (n k r c : ℕ) [NeZero n] : ℕ :=
  ∑ q ∈ possible n k, if (starts q.1).card=c then (available q).card.choose r else 0

lemma starts_bound {k : ℕ} {q : EdgePair n} (hq : q∈possible n k) : (starts q.1).card ≤ k :=
  (Finset.card_filter_le ..).trans ((mem_possible q).mp hq).1.le

theorem mixed_layers (k r : ℕ) : mixed n k r=∑ c ∈ range (k+1), layer n k r c := by
  unfold mixed layer
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  simp [show (starts q.1).card<k+1 by have h := starts_bound hq; omega]

theorem layer_labels (k r c : ℕ) :
    Nat.card (Records (Fin r) (Fin c) n k) = r.factorial*c.factorial*layer n k r c := by
  rw [records_moment,layer,Finset.mul_sum]
  simp only [Fintype.card_fin]
  apply sum_congr rfl
  intro q hq
  by_cases eq : (starts q.1).card=c
  · simp [eq]; ring
  · simp [eq]

noncomputable def genericSum (F R : Type*) [Fintype F] [Fintype R] (n k : ℕ) [NeZero n] : ℕ :=
  ∑ w ∈ allowed R k, ∑ s : R → Bool, (matched (n:=n) (pattern F w s)).card

noncomputable abbrev profileSum (n k r c : ℕ) [NeZero n] := genericSum (Fin r) (Fin c) n k

lemma records_sum (F R : Type*) [Fintype F] [Fintype R] (hn : 2<n) {k : ℕ} (hk : k<n) :
    Nat.card (Records F R n k) = genericSum F R n k := records_card hn hk

theorem exact_weight (hn : 2<n) {k : ℕ} (hk : k<n) (r c : ℕ) :
    r.factorial*c.factorial*layer n k r c = profileSum n k r c :=
  (layer_labels (n:=n) k r c).symm.trans (records_sum (Fin r) (Fin c) hn hk)

/-- The joint factorial moment of marked edges and available fixed positions is an exact
finite sum over lengths and orientations. The two factorials remove precisely the labels. -/
theorem mixed_profiles (hn : 2<n) {k : ℕ} (hk : k<n) (r : ℕ) :
    (mixed n k r : ℝ) = ∑ c ∈ range (k+1), (profileSum n k r c : ℝ) /
      ((r.factorial:ℝ)*c.factorial) := by
  rw [mixed_layers,Nat.cast_sum]
  apply sum_congr rfl
  intro c hc
  rw [←exact_weight hn hk, Nat.cast_mul,Nat.cast_mul]
  field_simp

end SeatingTagged
end

section

open Finset SeatingFixedMoments

namespace SeatingConditionalMoments

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def fiber (V : Finset α) (q : Equiv.Perm α) : Finset (Equiv.Perm α) := by
  classical exact univ.filter fun p => ∀ x∈V, p x=q x

@[simp] lemma mem_fiber (V : Finset α) (q p : Equiv.Perm α) :
    p∈fiber V q ↔ ∀ x∈V, p x=q x := by classical simp [fiber]

lemma fiber_card (V : Finset α) (q : Equiv.Perm α) :
    (fiber V q).card=(Fintype.card α-V.card).factorial := SeatingObservationFibers.agreement V q

private lemma mark_choices (D : Finset α) (r : ℕ) (p : Equiv.Perm α) :
    (fixedIn D p).card.choose r =
      ∑ T∈D.powersetCard r, if ∀ x∈T,p x=x then 1 else 0 := by
  classical
  have eq : (fixedIn D p).powersetCard r = (D.powersetCard r).filter fun T => ∀ x∈T,p x=x := by
    ext T
    simp only [mem_powersetCard,mem_filter,fixedIn]
    constructor
    · rintro ⟨sub,sz⟩
      exact ⟨⟨fun x hx => (mem_filter.mp (sub hx)).1,sz⟩,fun x hx => (mem_filter.mp (sub hx)).2⟩
    · rintro ⟨⟨sub,sz⟩,fixes⟩
      exact ⟨fun x hx => mem_filter.mpr ⟨sub hx,fixes x hx⟩,sz⟩
  rw [←card_powersetCard,eq]
  simp

private lemma joint_card (V : Finset α) (q : Equiv.Perm α) (r : ℕ) (T : Finset α)
    (hT : T∈Vᶜ.powersetCard r) :
    ((fiber V q).filter (fun p => ∀ x∈T,p x=x)).card ≤ (Fintype.card α-V.card-r).factorial := by
  classical
  let A := (fiber V q).filter fun p => ∀ x∈T,p x=x
  change A.card ≤ _
  rcases A.eq_empty_or_nonempty with empty | ⟨b,hb⟩
  · simp [empty]
  · have bV := (mem_fiber ..).mp (mem_filter.mp hb).1
    have bT := (mem_filter.mp hb).2
    have sub : A ⊆ fiber (V∪T) b := by
      intro p hp
      obtain ⟨pV,pT⟩ := mem_filter.mp hp
      apply (mem_fiber ..).mpr
      intro x hx
      rcases mem_union.mp hx with hx|hx
      · exact ((mem_fiber ..).mp pV x hx).trans (bV x hx).symm
      · exact (pT x hx).trans (bT x hx).symm
    have disj : Disjoint V T := disjoint_left.mpr fun x hxV hxT =>
      (mem_compl.mp ((mem_powersetCard.mp hT).1 hxT)) hxV
    simpa only [fiber_card,card_union_of_disjoint disj,(mem_powersetCard.mp hT).2,Nat.sub_add_eq] using card_le_card sub

/-- Even after prescribing all images on V, the rth factorial moment of fixed points
outside V is at most one. This holds for each individual nonempty fiber. -/
theorem fiber_moment (V : Finset α) (q : Equiv.Perm α) (r : ℕ) :
    (∑ p∈fiber V q,(fixedIn Vᶜ p).card.choose r)*r.factorial ≤ (fiber V q).card := by
  classical
  have bound : (∑ p∈fiber V q,(fixedIn Vᶜ p).card.choose r) ≤
      (Fintype.card α-V.card).choose r*(Fintype.card α-V.card-r).factorial := by
    simp_rw [mark_choices]
    rw [sum_comm]
    calc
      _ ≤ ∑ _ ∈ Vᶜ.powersetCard r, (Fintype.card α-V.card-r).factorial := by
        apply sum_le_sum
        intro T hT
        simpa using joint_card V q r T hT
      _ = _ := by simp [card_powersetCard,Finset.card_compl]
  rw [fiber_card]
  apply (Nat.mul_le_mul_right r.factorial bound).trans
  by_cases hr : r≤Fintype.card α-V.card
  · rw [Nat.mul_right_comm, Nat.choose_mul_factorial_mul_factorial hr]
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hr)]

/-- The bound survives conditioning on any event determined by the images on V. -/
theorem observable_moment (V : Finset α) (A : Finset (Equiv.Perm α))
    (closed : ∀ q∈A, ∀ p∈fiber V q, p∈A) (r : ℕ) :
    (∑ p∈A,(fixedIn Vᶜ p).card.choose r)*r.factorial ≤ A.card := by
  classical
  let obs (p : Equiv.Perm α) (x : ↥V) := p x.val
  let G (y : ↥V → α) := A.filter fun p => obs p=y
  have each (y : ↥V → α) : (∑ p∈G y,(fixedIn Vᶜ p).card.choose r)*r.factorial ≤ (G y).card := by
    rcases (G y).eq_empty_or_nonempty with empty | ⟨b,hb⟩
    · simp [empty]
    · obtain ⟨bA,bY⟩ := mem_filter.mp hb
      have eq : G y = fiber V b := by
        ext p
        simp only [G,mem_filter,mem_fiber]
        constructor
        · rintro ⟨_,hy⟩ x hx
          exact congrFun (hy.trans bY.symm) ⟨x,hx⟩
        · intro h
          exact ⟨closed b bA p ((mem_fiber ..).mpr h), (funext (fun x : ↥V => h x.val x.property)).trans bY⟩
      rw [eq]
      exact fiber_moment V b r
  have sumG := sum_fiberwise_of_maps_to (s:=A) (t:=univ) (g:=obs) (fun _ _ => mem_univ _)
    (fun p => (fixedIn Vᶜ p).card.choose r)
  have countG := card_eq_sum_card_fiberwise (s:=A) (t:=univ) (f:=obs) (fun _ _ => mem_univ _)
  rw [←sumG,sum_mul,countG]
  exact sum_le_sum fun y _ => each y

end SeatingConditionalMoments
end

section

open Finset SeatingEdgeEvents OMA.S_oeis_a393831
open scoped Classical

namespace SeatingCircleTransport

variable {n : ℕ} [NeZero n]

abbrev circle (n : ℕ) [NeZero n] := (ZMod.finEquiv n).toEquiv
abbrev transport (n : ℕ) [NeZero n] := (circle n).permCongr

@[simp] theorem circle_next (x : Fin n) : circle n (next x)=circle n x+1 := by
  change ZMod.finEquiv n (next x)=ZMod.finEquiv n x+1
  rw [SeatingEdgeRuns.next_eq_add,map_add,map_one]

@[simp] theorem transport_at (p : Equiv.Perm (Fin n)) (x : Fin n) :
    transport n p (circle n x)=circle n (p x) := by simp [transport]

theorem moves_iff (p : Equiv.Perm (Fin n)) : (∀ x, p x≠x) ↔ (∀ z,transport n p z≠z) := by
  constructor
  · intro h z; obtain ⟨x,rfl⟩ := (circle n).surjective z
    simpa only [transport_at,ne_eq,Equiv.apply_eq_iff_eq] using h x
  · intro h x; simpa only [transport_at,ne_eq,Equiv.apply_eq_iff_eq] using h (circle n x)

noncomputable def goodEdges (p : Equiv.Perm (ZMod n)) := univ.filter fun x =>
  p (x+1)=p x+1 ∨ p (x+1)=p x-1

private theorem smooth (x y : Fin n) (xy : x≠y) : Adjacent x y ↔
    circle n y=circle n x+1 ∨ circle n y=circle n x-1 := by
  rw [show Adjacent x y ↔ next x=y ∨ next y=x by
    constructor
    · intro h; exact h.2.imp Fin.ext Fin.ext
    · intro h; exact ⟨xy,h.imp (congrArg Fin.val) (congrArg Fin.val)⟩]
  have f : next x=y ↔ circle n y=circle n x+1 := by
    rw [←circle_next,Equiv.apply_eq_iff_eq,eq_comm]
  have b : next y=x ↔ circle n y=circle n x-1 := by
    rw [eq_sub_iff_add_eq,←circle_next,Equiv.apply_eq_iff_eq]
  exact or_congr f b

private theorem distinct_next (hn : 2≤n) (x : Fin n) : x≠next x := by
  intro eq
  have d := congrArg Fin.val eq
  change x.val=(x.val+1)%n at d
  by_cases h : x.val+1<n
  · rw [Nat.mod_eq_of_lt h] at d; omega
  · have xl := x.isLt
    rw [show x.val+1=n by omega,Nat.mod_self] at d
    omega

/-- The original catalogue test for an undirected edge and the signed modular step count
agree on every permutation after transporting the labels. -/
theorem bad_transport (hn : 2≤n) (p : Equiv.Perm (Fin n)) : bad p=(goodEdges (transport n p)).card := by
  unfold bad
  apply card_bijective _ (circle n).bijective
  intro x
  simp only [goodEdges,mem_filter,mem_univ,true_and,←circle_next,transport_at]
  simpa only [circle_next] using smooth (p x) (p (next x)) (fun eq => distinct_next hn x (p.injective eq))

/-- The unsigned choice count for each edge degree transfers along the same equivalence. -/
theorem moment_transport (hn : 2≤n) (k : ℕ) :
    (∑ p : Equiv.Perm (ZMod n), ((goodEdges p).card.choose k : ℝ)) =
      ∑ p : Equiv.Perm (Fin n), ((bad p).choose k : ℝ) := by
  symm
  apply Fintype.sum_equiv (transport n)
  intro p
  rw [bad_transport hn]

end SeatingCircleTransport
end

section

open Finset SeatingTagged SeatingFixedMoments SeatingCircleTransport SeatingConditionalMoments
open scoped Classical

namespace SeatingMarkedMoments

variable {n : ℕ} [NeZero n]

noncomputable def valid (E : Finset (ZMod n)) := univ.filter fun p : Equiv.Perm (ZMod n) =>
  (∀ x∈incident E,p x≠x) ∧ (∀ x∈E,p (x+1)=p x+1 ∨ p (x+1)=p x-1)

lemma valid_iff (E : Finset (ZMod n)) (p : Equiv.Perm (ZMod n)) :
    p∈valid E ↔ (∀ x∈incident E,p x≠x) ∧ E⊆goodEdges p := by
  simp only [valid,mem_filter,mem_univ,true_and]
  apply and_congr_right
  intro _
  exact ⟨fun h _ hx => mem_filter.mpr ⟨mem_univ _,h _ hx⟩,fun h _ hx => (mem_filter.mp (h hx)).2⟩

lemma sum_valid {M : Type*} [AddCommMonoid M] (E : Finset (ZMod n)) (f : Equiv.Perm (ZMod n) → M) :
    ∑ p∈valid E, f p = ∑ p, if p∈valid E then f p else 0 := by simp

lemma outside (E : Finset (ZMod n)) (p : Equiv.Perm (ZMod n)) :
    available (E,p)=fixedIn (incident E)ᶜ p := by
  ext x
  simp [available,fixedIn]

/-- Disintegrate the marked pairs by their actual unlabelled edge set. -/
theorem sum_possible {M : Type*} [AddCommMonoid M] (k : ℕ) (f : EdgePair n → M) :
    ∑ q∈possible n k, f q = ∑ E∈(univ : Finset (ZMod n)).powersetCard k, ∑ p∈valid E,f (E,p) := by
  classical
  have fam : (univ : Finset (ZMod n)).powersetCard k = univ.filter (fun E : Finset (ZMod n) => E.card=k) := by
    ext E; simp
  rw [possible,sum_filter,Fintype.sum_prod_type,fam,sum_filter]
  apply sum_congr rfl
  intro E _
  by_cases h : E.card=k
  · simp only [h,true_and,if_true,valid,sum_filter]
  · simp [h]

lemma valid_closed (E : Finset (ZMod n)) : ∀ q∈valid E,∀ p ∈ fiber (incident E) q,p∈valid E := by
  intro q hq p hp
  have qin := (valid_iff E q).mp hq
  have agree := (mem_fiber ..).mp hp
  apply (valid_iff E p).mpr
  refine ⟨fun x hx => (agree x hx).symm ▸ qin.1 x hx,?_⟩
  intro x hx
  have in0 : x∈incident E := mem_union_left _ hx
  have in1 : x+1∈incident E := mem_union_right _ (mem_image.mpr ⟨x,hx,rfl⟩)
  simpa only [goodEdges,mem_filter,mem_univ,true_and,agree _ in0,agree _ in1] using qin.2 hx

/-- An extra set of r marked fixed points costs at least a factor r! in the total count,
even after conditioning on the chosen adjacency events. -/
theorem mixed_bound (k r : ℕ) : mixed n k r*r.factorial ≤ (possible n k).card := by
  classical
  rw [mixed,sum_possible,Finset.card_eq_sum_ones (possible n k),sum_possible,Finset.sum_mul]
  apply sum_le_sum
  intro E _
  simpa [outside] using
    observable_moment (incident E) (valid E) (valid_closed E) r

lemma edge_choices (p : Equiv.Perm (ZMod n)) (k : ℕ) :
    (goodEdges p).card.choose k=∑ E∈(univ : Finset (ZMod n)).powersetCard k, if E⊆goodEdges p then 1 else 0 := by
  have eq : (goodEdges p).powersetCard k = (univ.powersetCard k).filter fun E => E⊆goodEdges p := by
    ext E; simp only [mem_filter,mem_powersetCard,subset_univ,true_and,and_comm]
  rw [←card_powersetCard,eq]
  simp

lemma possible_bound (k : ℕ) : (possible n k).card ≤ ∑ p : Equiv.Perm (ZMod n), (goodEdges p).card.choose k := by
  rw [Finset.card_eq_sum_ones (possible n k),sum_possible]
  simp_rw [edge_choices]
  rw [sum_comm]
  apply sum_le_sum
  intro E _
  rw [←card_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  apply card_le_card
  intro p hp
  exact mem_filter.mpr ⟨mem_univ _,((valid_iff E p).mp hp).2⟩

end SeatingMarkedMoments
end

section

open Finset Filter SeatingTagged SeatingCircleTransport SeatingMarkedMoments SeatingEdgeEvents
open scoped Classical Topology

namespace SeatingFixedCutoff

variable {n : ℕ} [NeZero n]

private lemma zero_iff (E : Finset (ZMod n)) (p : Equiv.Perm (ZMod n)) :
    p∈valid E ∧ (available (E,p)).card=0 ↔ E⊆goodEdges p ∧ ∀ x,p x≠x := by
  rw [valid_iff,Finset.card_eq_zero]
  constructor
  · rintro ⟨⟨moves,sub⟩,empty⟩
    refine ⟨sub,fun x hx => ?_⟩
    by_cases inside : x∈incident E
    · exact moves x inside hx
    · have yes := (mem_available (E,p) x).mpr ⟨inside,hx⟩
      simp [empty] at yes
  · rintro ⟨sub,moves⟩
    refine ⟨⟨fun x _ => moves x,sub⟩,eq_empty_iff_forall_notMem.mpr ?_⟩
    intro x hx
    exact moves x ((mem_available (E,p) x).mp hx).2

noncomputable def exactDegree (n k : ℕ) [NeZero n] : ℝ :=
  ∑ q∈possible n k, if (available q).card=0 then 1 else 0

noncomputable def fixedDegree (n k L : ℕ) [NeZero n] : ℝ :=
  ∑ q∈possible n k, trunc (available q).card L

lemma exact_degree (k : ℕ) : exactDegree n k = ∑ p : Equiv.Perm (ZMod n),
    if ∀ x,p x≠x then ((goodEdges p).card.choose k:ℝ) else 0 := by
  rw [exactDegree,sum_possible]
  simp_rw [sum_valid]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [edge_choices,Nat.cast_sum]
  by_cases hp : ∀ x,p x≠x
  · rw [if_pos hp]
    refine sum_congr rfl fun E _ => ?_
    by_cases h : E⊆goodEdges p
    · obtain ⟨valid,empty⟩ := (zero_iff E p).mpr ⟨h,hp⟩
      simp [valid,empty,h]
    · have nv : p∉valid E := fun mem => h ((valid_iff E p).mp mem).2
      simp [nv,h]
  · rw [if_neg hp]
    apply sum_eq_zero
    intro E _
    by_cases v : p∈valid E
    · have ne : (available (E,p)).card≠0 := fun z => hp ((zero_iff E p).mp ⟨v,z⟩).2
      simp [v,ne]
    · simp [v]

lemma exact_sum (hn : 2≤n) (L : ℕ) : SeatingEdgeLimit.approximationAt n L =
    (∑ k∈range (L+1), (-1:ℝ)^k *exactDegree n k) / n.factorial := by
  rw [SeatingEdgeLimit.approximationAt,dif_neg (NeZero.ne n)]
  congr 1
  simp_rw [exact_degree,Finset.mul_sum]
  rw [sum_comm]
  apply Fintype.sum_equiv (transport n)
  intro p
  change (if ∀ x,p x≠x then trunc (bad p) L else 0) = ∑ k ∈ range (L+1),
    (-1:ℝ)^k * (if ∀ z, transport n p z≠z then ((goodEdges (transport n p)).card.choose k : ℝ) else 0)
  by_cases hp : ∀ x,p x≠x
  · rw [if_pos hp]
    simp_rw [if_pos ((moves_iff p).mp hp)]
    rw [bad_transport hn]; rfl
  · rw [if_neg hp]
    have neg : ¬(∀ x,transport n p x≠x) := fun h => hp ((moves_iff p).mpr h)
    simp_rw [if_neg neg]
    simp

theorem degree_error (k L : ℕ) : |exactDegree n k-fixedDegree n k L| * (L+1).factorial ≤ (possible n k).card := by
  unfold exactDegree fixedDegree
  rw [←sum_sub_distrib]
  have est := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun q (_ : q∈possible n k) => real_bound (available q).card L))
  have m : (∑ q∈possible n k, ((available q).card.choose (L+1):ℝ))*((L+1).factorial:ℝ) ≤ (possible n k).card := by
    exact_mod_cast mixed_bound (n:=n) k (L+1)
  exact (mul_le_mul_of_nonneg_right est (by positivity)).trans m

noncomputable def doubleAt (n K L : ℕ) : ℝ :=
  if h : n=0 then 0 else
    haveI : NeZero n := ⟨h⟩
    (∑ k∈range (K+1),(-1:ℝ)^k*fixedDegree n k L)/n.factorial

theorem exact_mixed (k L : ℕ) : fixedDegree n k L=∑ r∈range (L+1),(-1:ℝ)^r*(mixed n k r:ℝ) := by
  unfold fixedDegree trunc
  rw [sum_comm]
  simp only [mixed,Nat.cast_sum,mul_sum]

end SeatingFixedCutoff
end

section

open Finset Filter SeatingTagged SeatingMarkedMoments SeatingCircleTransport SeatingFixedCutoff
open scoped Classical Topology

namespace SeatingDoubleLimit

variable {n : ℕ} [NeZero n]

lemma count_bound (hn : 2≤n) (k : ℕ) (room : 4*k≤n) :
    ((possible n k).card:ℝ) ≤ 8^k * n.factorial := by
  have p : ((possible n k).card:ℝ) ≤ ∑ q : Equiv.Perm (ZMod n), ((goodEdges q).card.choose k:ℝ) := by
    exact_mod_cast possible_bound (n:=n) k
  rw [moment_transport hn] at p
  have h := (div_le_iff₀ (by positivity : (0:ℝ)<n.factorial)).mp (SeatingEdgeMoments.moment room)
  apply p.trans (h.trans ?_)
  gcongr
  apply div_le_self (by positivity)
  exact_mod_cast Nat.factorial_pos k

/-- The cost of the second truncation, uniformly over every edge degree retained by the
first truncation. A crude geometric upper bound is enough at this moving cutoff. -/
theorem error (hn : 2≤n) (L : ℕ) (room : 4*L≤n) :
    |SeatingEdgeLimit.approximationAt n L-doubleAt n L L| ≤ (8:ℝ)^L/L.factorial := by
  have pos : (0:ℝ)<n.factorial := by positivity
  have hL : (0:ℝ)<(L+1).factorial := by positivity
  rw [exact_sum hn,doubleAt,dif_neg (NeZero.ne n),←sub_div,abs_div,abs_of_pos pos,←sum_sub_distrib]
  have each (k : ℕ) (hk : k∈range (L+1)) :
      |(-1:ℝ)^k*exactDegree n k-(-1:ℝ)^k*fixedDegree n k L| ≤
        (8:ℝ)^L*n.factorial/(L+1).factorial := by
    have le : k≤L := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,le_div_iff₀ hL]
    apply (degree_error k L).trans ((count_bound hn k (by omega)).trans ?_)
    gcongr
    norm_num
  apply (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum each)) pos.le).trans
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have pos1 : (L:ℝ)+1≠0 := by positivity
  have fac : (L.factorial:ℝ)≠0 := by positivity
  apply le_of_eq
  field_simp

open OMA.S_oeis_a393831 SeatingTruncation in
/-- The catalogue probability and the exact signed double sum over marked edges and fixed
points have identical asymptotics to every inverse power of n. -/
theorem negligible (J : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)^J*
    |(count n:ℝ)/n.factorial-doubleAt n (cutoff n) (cutoff n)|) atTop (𝓝 0) := by
  have edges := SeatingEdgeLimit.negligible_edges J
  have fixed := SeatingTruncation.negligible J 0 (A:=8) (by norm_num)
  simp only [pow_zero,mul_one] at fixed
  have lim := edges.add fixed
  rw [add_zero] at lim
  apply squeeze_zero' (.of_forall (fun _ => by positivity)) _ lim
  filter_upwards [eventually_ge_atTop 2,cutoff_atTop.eventually_ge_atTop 4] with n hn hL
  let : NeZero n := ⟨by omega⟩
  let L := cutoff n
  have low : L^8≤n := Nat.pow_nthRoot_le (.inl (by decide : 8 ≠ 0))
  have room : 4*L≤n := calc
    4*L ≤ L*L := Nat.mul_le_mul_right L hL
    _ = L^2 := (pow_two _).symm
    _ ≤ L^8 := Nat.pow_le_pow_right (by change 1≤cutoff n; omega) (by decide)
    _ ≤ n := low
  have tri := abs_sub_le ((count n:ℝ)/n.factorial) (SeatingEdgeLimit.approximationAt n L) (doubleAt n L L)
  calc
    _ ≤ (n:ℝ)^J*(|(count n:ℝ)/n.factorial-SeatingEdgeLimit.approximationAt n L| + (8:ℝ)^L/L.factorial) :=
      mul_le_mul_of_nonneg_left (tri.trans (add_le_add_right (error hn L room) _)) (by positivity)
    _ = _ := by ring

end SeatingDoubleLimit
end

section

open Finset SeatingTagged
open scoped Classical

namespace SeatingWidthCounts

/-- Removing the mandatory first edge from each run leaves a weak composition. -/
noncomputable def excessEquiv (R : Type*) [Fintype R] (d : ℕ) :
    ↥(allowed R (Fintype.card R+d)) ≃ {g : R → ℕ // ∑ i,g i=d} where
  toFun w := ⟨fun i => w.val i-1,by
    obtain ⟨pos,size⟩ := (allowed_iff _).mp w.property
    have eq : ∀ i,w.val i=(w.val i-1)+1 := fun i => by have := pos i; omega
    have sumPlus : (∑ i,(w.val i-1)) + Fintype.card R = ∑ i,w.val i := by
      calc
        _ = ∑ i, ((w.val i-1)+1) := by simp [sum_add_distrib]
        _ = ∑ i,w.val i := sum_congr rfl fun i _ => (eq i).symm
    change (∑ i,(w.val i-1))=d
    omega⟩
  invFun g := ⟨fun i => g.val i+1,(allowed_iff _).mpr ⟨fun i => Nat.succ_pos _,by
    simp [sum_add_distrib,g.property,Nat.add_comm]⟩⟩
  left_inv w := by
    apply Subtype.ext; funext i
    have := ((allowed_iff _).mp w.property).1 i
    exact Nat.sub_add_cancel this
  right_inv g := by apply Subtype.ext; funext i; simp

/-- Exact profile multiplicity for k chosen edges split into c labelled runs, including
the empty family. -/
theorem widths (c k : ℕ) (hc : c≤k) : (allowed (Fin c) k).card=(k-1).choose (k-c) := by
  let d := k-c
  let e := (excessEquiv (Fin c) d).trans (Sym.equivNatSumOfFintype (Fin c) d).symm
  have h := Fintype.card_congr e
  have e2 : c+d=k := by dsimp [d]; omega
  simpa only [Fintype.card_coe,Sym.card_sym_eq_choose,Fintype.card_fin,e2] using h

/-- The factorials and orientations bound each excess layer by a Poisson weight times
k^(2d)/d!, uniformly over every possible number of adjacent marked edges. -/
theorem weighted (c k : ℕ) (hc : c≤k) :
    (allowed (Fin c) k).card * 2^c * k.factorial * (k-c).factorial ≤
      2^k*(k^2)^(k-c)*c.factorial := by
  let d := k-c
  have b1 : (k-1).choose d*d.factorial≤k^d := by
    rw [Nat.mul_comm,←Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left (by omega) _)
  have b2 : k.factorial≤c.factorial*k^d := by
    have dh : d≤k := by dsimp [d]; omega
    rw [←Nat.factorial_mul_descFactorial dh,show k-d=c by dsimp [d]; omega]
    exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow ..)
  have b3 : 2^c≤2^k := Nat.pow_le_pow_right (by decide) hc
  rw [widths c k hc]
  change (k-1).choose d * 2^c * k.factorial * d.factorial ≤ 2^k*(k^2)^d*c.factorial
  calc
    _ = ((k-1).choose d*d.factorial)*2^c*k.factorial := by ring
    _ ≤ k^d*2^k*(c.factorial*k^d) := by gcongr
    _ = _ := by rw [pow_two,mul_pow]; ring

end SeatingWidthCounts
end

end

section


section

open Finset SeatingPlacement SeatingProfileSeries SeatingRationalProfiles SeatingAffineGraph

namespace SeatingShiftedJets

noncomputable def shifted (d : ℕ) (a : ℕ → ℝ) (j : ℕ) : ℝ := if d≤j then a (j-d) else 0

lemma partial_shift (d J : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    (∑ j∈range J, shifted d a j*x^j) = x^d*∑ g∈range (J-d),a g*x^g := by
  by_cases le : d≤J
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [sum_range_add]
    have early : (∑ j∈range d,shifted d a j*x^j)=0 := by
      apply sum_eq_zero; intro j hj; simp [shifted,not_le.mpr (mem_range.mp hj)]
    rw [early,zero_add,Nat.add_sub_cancel_left,mul_sum]
    apply sum_congr rfl; intro j _
    simp [shifted,pow_add]; ring
  · rw [Nat.sub_eq_zero_of_le (by omega : J≤d),range_zero,sum_empty,mul_zero]
    apply sum_eq_zero; intro j hj
    have h := mem_range.mp hj
    simp [shifted,show ¬d≤j by omega]

/-- Shifting a uniform remainder by x^d keeps a single formula, including d≥J. -/
theorem shift_error {u B x : ℝ} (hx : 0<x) (d J : ℕ) (a : ℕ → ℝ)
    (h : |u/x^d - ∑ g∈range (J-d), a g*x^g| ≤ 2*(B*x)^(J-d)) :
    |u-∑ j∈range J,shifted d a j*x^j| ≤ 2*x^d*(B*x)^(J-d) := by
  have h' := mul_le_mul_of_nonneg_left h (pow_nonneg hx.le d)
  rw [partial_shift]
  have eq : u-x^d*(∑ g∈range (J-d),a g*x^g) =
      x^d*(u/x^d-∑ g∈range (J-d),a g*x^g) := by field_simp
  rw [eq,abs_mul,abs_of_pos (pow_pos hx _)]
  linarith only [h',show x^d*(2*(B*x)^(J-d))=2*x^d*(B*x)^(J-d) by ring]

/-- Compensation for the growth in the number of run lengths. -/
theorem absorb {K B x : ℝ} (hK : 0≤K) (hKB : K≤B) (hx : 0≤x) (small : K*x≤1) (d J : ℕ) :
    K^d * (x^d*(B*x)^(J-d)) ≤ B^J*x^J := by
  have hB := hK.trans hKB
  by_cases le : d≤J
  · rw [mul_pow]
    calc
      _ = (K^d*B^(J-d))*(x^d*x^(J-d)) := by ring
      _ ≤ (B^d*B^(J-d))*(x^d*x^(J-d)) := by gcongr
      _ = _ := by rw [←pow_add,←pow_add,Nat.add_sub_of_le le]
  · have le' : J≤d := by omega
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le le'
    rw [Nat.sub_eq_zero_of_le (by omega : J≤J+b),pow_zero,mul_one,←mul_pow,pow_add]
    have h : (K*x)^b≤1 := pow_le_one₀ (mul_nonneg hK hx) small
    calc
      _ ≤ (K*x)^J*1 := mul_le_mul_of_nonneg_left h (pow_nonneg (mul_nonneg hK hx) _)
      _ ≤ _ := by rw [mul_one,mul_pow]; gcongr

variable {D V : Type*} [Fintype D] [Fintype V] (P : Pattern D V)

theorem jet_bound : Bounded (jet P) (cost P) := by
  classical
  have h := divided_bound (Nat.cast_nonneg (univ : Finset (Event P)).card)
    (normalized_bound (source P) (target P) (offset P) univ) (Fintype.card D)
  intro j
  simpa only [jet,cost,polynomial,Nat.card_eq_fintype_card,card_univ] using h j

end SeatingShiftedJets
end

section

open Finset SeatingTagged SeatingRods SeatingShiftedJets SeatingPlacement
open scoped Classical

namespace SeatingRodEstimates

def size (r k : ℕ) := r+k+1
def major (r k : ℕ) := 16*(size r k)^2

lemma size_pos (r k : ℕ) : 1≤ size r k := Nat.succ_le_succ (Nat.zero_le _)
lemma edge_major (r k : ℕ) : k^2 ≤ major r k := by
  have h : k≤ size r k := by unfold size; omega
  have p := Nat.pow_le_pow_left h 2
  unfold major; omega

lemma room_at_cutoff {r k L n : ℕ} (hr : r≤L) (hk : k≤L) (hL : 4≤L) (hn : L^8≤n) :
    2*major r k≤n := by
  have h : size r k≤3*L := by unfold size; omega
  have p : 288≤L^6 := (show 288≤4^6 by decide).trans (Nat.pow_le_pow_left hL _)
  calc
    2*major r k ≤ 2*(16*(3*L)^2) := by unfold major; gcongr
    _ = 288*L^2 := by ring
    _ ≤ L^6*L^2 := Nat.mul_le_mul_right _ p
    _ = L^8 := (pow_add _ 6 2).symm
    _ ≤ n := hn

lemma major_geometry {r k c : ℕ} (hc : c≤k) :
    r+k+c ≤ major r k ∧ (2*(r+2*c)+1)*k < 2*major r k ∧ 3*(r+k+c)^2+(r+k+c) ≤ major r k := by
  let z := size r k
  have hz : 1≤z := size_pos r k
  have z2 : z≤z^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hz
  have v : r+k+c≤2*z := by dsimp [z,size]; omega
  have u : r+2*c≤2*z := by dsimp [z,size]; omega
  have k0 : k≤z := by dsimp [z,size]; omega
  have p : (2*(r+2*c)+1)*k≤(4*z+1)*z := Nat.mul_le_mul (by omega) k0
  have q := Nat.pow_le_pow_left v 2
  change _ ≤ 16*z^2 ∧ _ < 2*(16*z^2) ∧ _≤16*z^2
  constructor
  · omega
  constructor <;> nlinarith

variable {r k c n : ℕ} [NeZero n]

lemma rod_cost (hc : c≤k) {w : Fin c → ℕ} (hw : w∈allowed (Fin c) k) (s : Fin c → Bool) :
    cost (pattern (Fin r) w s) ≤ (major r k:ℝ) := by
  apply (cost_bound _).trans
  have eq : Fintype.card (Index (Fin r) (Fin c) w) = r+k+c := by
    rw [index_card,((allowed_iff _).mp hw).2,Fintype.card_fin,Fintype.card_fin]
  rw [eq]
  exact_mod_cast (major_geometry (r:=r) hc).2.2

/-- Remove the dimension shift between independent coordinates and prescribed images before
summing different width types. The estimate includes profiles whose first term is beyond J. -/
theorem rod_error (hc : c≤k) (room : 2*major r k≤n) {w : Fin c → ℕ}
    (hw : w∈allowed (Fin c) k) (s : Fin c → Bool) (J : ℕ) :
    let P := pattern (Fin r) w s
    let x := (n:ℝ)⁻¹
    |((matched (n:=n) P).card:ℝ)/n.factorial-∑ j∈range J,shifted (k-c) (jet P) j*x^j| ≤
      2*x^(k-c)*((major r k:ℝ)*x)^(J-(k-c)) := by
  let P := pattern (Fin r) w s
  let d := k-c
  let x := (n:ℝ)⁻¹
  have n0 : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have x0 : 0<x := inv_pos.mpr n0
  have wid := ((allowed_iff _).mp hw).2
  have vi : Fintype.card (Index (Fin r) (Fin c) w)=r+k+c := by rw [index_card,wid,Fintype.card_fin,Fintype.card_fin]
  have ui : Fintype.card (Coord (Fin r) (Fin c))=r+2*c := by rw [coord_card,Fintype.card_fin,Fintype.card_fin]
  have fac := major_geometry (r:=r) hc
  have hv : Fintype.card (Index (Fin r) (Fin c) w) ≤ n := by rw [vi]; omega
  have lift : (2*(Fintype.card (Coord (Fin r) (Fin c)):ℤ)+1)*(k:ℤ)<(n:ℤ) := by
    rw [ui]; exact_mod_cast fac.2.1.trans_le room
  have costB := rod_cost (r:=r) hc hw s
  have small : cost P/n≤1/2 := by
    rw [div_le_div_iff₀ n0 (by norm_num)]
    have h : (2:ℝ)*(major r k:ℝ)≤n := by exact_mod_cast room
    change cost (pattern (Fin r) w s)*2≤1*n
    linarith
  have rem := match_remainder P hv (k:ℤ) (by positivity)
    (fun e => by simpa only [wid] using all_offsets (F:=Fin r) w s e) lift (J-d) small
  have eq : (n:ℝ)^(Fintype.card (Index (Fin r) (Fin c) w))/(n:ℝ)^(Fintype.card (Coord (Fin r) (Fin c))) =
      (x^d)⁻¹ := by
    rw [vi,ui,show r+k+c=(r+2*c)+d by dsimp [d]; omega,pow_add]
    dsimp [x]; rw [inv_pow,inv_inv]; field_simp
  have v := shift_error x0 d J (jet P) (by
    rw [eq,←div_eq_mul_inv,div_eq_mul_inv (cost P) (n:ℝ)] at rem
    exact rem)
  apply v.trans
  have cm : 0≤cost P := SeatingProfileSeries.cost_nonneg (Nat.cast_nonneg _) _
  gcongr

end SeatingRodEstimates
end

section

open Finset SeatingTagged
open scoped Classical

namespace SeatingLayerAverage

abbrev Profile (c : ℕ) := (Fin c → ℕ) × (Fin c → Bool)
noncomputable def family (k c : ℕ) : Finset (Profile c) := (allowed (Fin c) k) ×ˢ univ
noncomputable def avg (r k c : ℕ) (f : Profile c → ℝ) : ℝ :=
  (∑ a∈family k c, f a)/((r.factorial:ℝ)*c.factorial)
noncomputable def weight (r k : ℕ) : ℝ := (2:ℝ)^k/((r.factorial:ℝ)*k.factorial)

lemma weight_pos (r k : ℕ) : 0<weight r k := by unfold weight; positivity

lemma family_card (k c : ℕ) : (family k c).card=(allowed (Fin c) k).card*2^c := by
  simp [family]

lemma count_weight (r k c : ℕ) (le : c≤k) :
    ((family k c).card:ℝ)/((r.factorial:ℝ)*c.factorial) ≤ weight r k * ((k:ℝ)^2)^(k-c) := by
  let d := k-c
  have b := SeatingWidthCounts.weighted c k le
  have one : 1≤d.factorial := Nat.factorial_pos _
  have nat : (family k c).card*k.factorial ≤ 2^k*(k^2)^d*c.factorial := by
    rw [family_card]
    apply (Nat.le_mul_of_pos_right _ one).trans b
  have h : ((family k c).card:ℝ)*k.factorial ≤ (2:ℝ)^k*((k:ℝ)^2)^d*c.factorial := by exact_mod_cast nat
  unfold weight
  field_simp
  dsimp [d] at h
  nlinarith [mul_le_mul_of_nonneg_left h (show (0:ℝ)≤r.factorial by positivity)]

lemma avg_bound (r k c : ℕ) (le : c≤k) (f : Profile c → ℝ) {B : ℝ} (b0 : 0≤B)
    (bound : ∀ a∈family k c, |f a|≤B) : |avg r k c f| ≤ (weight r k * ((k:ℝ)^2)^(k-c))*B := by
  have den : 0<((r.factorial:ℝ)*c.factorial) := by positivity
  unfold avg
  rw [abs_div,abs_of_pos den]
  calc
    _ ≤ (∑ _∈family k c,B)/((r.factorial:ℝ)*c.factorial) :=
      div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum bound)) den.le
    _ = ((family k c).card/((r.factorial:ℝ)*c.factorial))*B := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (count_weight r k c le) b0

lemma avg_sub (r k c : ℕ) (f g : Profile c → ℝ) :
    avg r k c (fun a => f a-g a)=avg r k c f-avg r k c g := by
  simp only [avg,sum_sub_distrib,sub_div]

lemma avg_partial (r k c J : ℕ) (f : Profile c → ℕ → ℝ) (x : ℝ) :
    avg r k c (fun a => ∑ j∈range J, f a j*x^j) =
      ∑ j∈range J, avg r k c (fun a => f a j)*x^j := by
  unfold avg
  rw [sum_comm,Finset.sum_div]
  apply sum_congr rfl; intro j _
  rw [←sum_mul]; ring

end SeatingLayerAverage
end

section

open Finset SeatingTagged SeatingRods SeatingShiftedJets SeatingPlacement SeatingRodEstimates SeatingLayerAverage
open scoped Classical

namespace SeatingLayerEstimates

noncomputable def atom (r k c : ℕ) (a : Profile c) : ℕ → ℝ := shifted (k-c) (jet (pattern (Fin r) a.1 a.2))
noncomputable def coeff (r k c j : ℕ) := avg r k c (fun a => atom r k c a j)
noncomputable def mass (n r k c : ℕ) [NeZero n] := avg r k c
  (fun a => ((matched (n:=n) (pattern (Fin r) a.1 a.2)).card:ℝ)/n.factorial)

lemma mass_eq (n r k c : ℕ) [NeZero n] : mass n r k c =
    (profileSum n k r c : ℝ)/((r.factorial:ℝ)*c.factorial)/n.factorial := by
  unfold mass avg family profileSum genericSum
  rw [sum_product]
  simp only [Nat.cast_sum,Finset.sum_div]
  apply sum_congr rfl; intro w _
  apply sum_congr
  · ext s; simp
  · intro s _; ring

lemma coeff_bound (r k c j : ℕ) (le : c≤k) :
    |coeff r k c j| ≤ weight r k*(major r k:ℝ)^j := by
  let d := k-c
  have B : (0:ℝ)≤ major r k := by positivity
  have K : (k:ℝ)^2≤(major r k:ℝ) := by exact_mod_cast edge_major r k
  by_cases low : d≤j
  · have each (a : Profile c) (ha : a∈family k c) : |atom r k c a j| ≤ (major r k:ℝ)^(j-d) := by
      have hw := (mem_product.mp ha).1
      change |shifted d (jet (pattern (Fin r) a.1 a.2)) j| ≤ _
      rw [shifted,if_pos low]
      apply (jet_bound _ (j-d)).trans
      have c0 : 0≤cost (pattern (Fin r) a.1 a.2) := SeatingProfileSeries.cost_nonneg (Nat.cast_nonneg _) _
      exact pow_le_pow_left₀ c0 (rod_cost le hw _) _
    apply (avg_bound r k c le _ (pow_nonneg B _) each).trans
    calc
      _ ≤ weight r k*(major r k:ℝ)^d*(major r k:ℝ)^(j-d) := by
        change weight r k*((k:ℝ)^2)^d*(major r k:ℝ)^(j-d) ≤ _
        have h := weight_pos r k; gcongr
      _ = _ := by rw [mul_assoc,←pow_add,Nat.add_sub_of_le low]
  · have h : coeff r k c j=0 := by
      simp [coeff,avg,atom,shifted,show ¬k-c≤j from low]
    rw [h,abs_zero]; exact mul_nonneg (weight_pos ..).le (pow_nonneg B _)

/-- After summing all positive widths and directions at fixed edge, root and singleton
counts, the factorial weights absorb the full excess power in the uniform remainder. -/
theorem layer_error (n r k c J : ℕ) [NeZero n] (le : c≤k) (room : 2*major r k≤n) :
    |mass n r k c-∑ j∈range J,coeff r k c j*(n:ℝ)⁻¹^j| ≤
      2*weight r k*(major r k:ℝ)^J*(n:ℝ)⁻¹^J := by
  let d := k-c
  let x := (n:ℝ)⁻¹
  let B := (major r k:ℝ)
  let K := (k:ℝ)^2
  have B0 : 0≤B := by dsimp [B]; positivity
  have K0 : 0≤K := by dsimp [K]; positivity
  have x0 : 0≤x := by dsimp [x]; positivity
  have KB : K≤B := by dsimp [K,B]; exact_mod_cast edge_major r k
  have Kx : K*x≤1 := by
    change K*(n:ℝ)⁻¹≤1
    rw [←div_eq_mul_inv,div_le_one (by exact_mod_cast NeZero.pos n : (0:ℝ)<n)]
    apply KB.trans
    dsimp [B]; exact_mod_cast (show major r k≤n by omega)
  change |avg r k c _ - ∑ j∈range J, avg r k c (fun a => atom r k c a j)*x^j| ≤ _
  rw [←avg_partial,←avg_sub]
  have bound := avg_bound r k c le _ (show 0≤2*x^d*(B*x)^(J-d) by positivity)
    (fun a ha => rod_error le room (mem_product.mp ha).1 a.2 J)
  apply bound.trans
  have h := absorb K0 KB x0 Kx d J
  calc
    _ = 2*weight r k*(K^d*(x^d*(B*x)^(J-d))) := by dsimp [K,d]; ring
    _ ≤ 2*weight r k*(B^J*x^J) := mul_le_mul_of_nonneg_left h (by have := weight_pos r k; positivity)
    _ = _ := by ring

end SeatingLayerEstimates
end

section

open Finset Filter
open scoped Topology

namespace SeatingFactorialRectangle

noncomputable def term (A : ℝ) (i : ℕ) := A^i/i.factorial
noncomputable def full (A : ℝ) := ∑' i : ℕ,term A i
noncomputable def tail (A : ℝ) (L : ℕ) := ∑' i : ℕ,term A (i+L)
noncomputable def rect (L : ℕ) (f : ℕ → ℕ → ℝ) := ∑ k∈range L, ∑ r∈range L, f k r
noncomputable def total (f : ℕ → ℕ → ℝ) := ∑' k : ℕ, ∑' r : ℕ, f k r

lemma term_nonneg {A : ℝ} (h : 0≤A) (i : ℕ) : 0≤term A i := by unfold term; positivity
lemma term_summable (A : ℝ) : Summable (term A) := Real.summable_pow_div_factorial A
lemma full_nonneg {A : ℝ} (h : 0≤A) : 0≤full A := tsum_nonneg (term_nonneg h)
lemma tail_nonneg {A : ℝ} (h : 0≤A) (L : ℕ) : 0≤tail A L := tsum_nonneg (fun _ => term_nonneg h _)
lemma partial_le_full {A : ℝ} (h : 0≤A) (L : ℕ) : ∑ i∈range L,term A i≤full A :=
  (term_summable A).sum_le_tsum _ (fun i _ => term_nonneg h i)

private theorem one_dim {a : ℕ → ℝ} {A M : ℝ} (bg : ∀ i,|a i|≤M*term A i) (L : ℕ) :
    |(∑' i : ℕ, a i) - ∑ i∈range L,a i| ≤ M*tail A L := by
  have major := (term_summable A).mul_left M
  have sub : Summable a := major.of_norm_bounded (fun i => (Real.norm_eq_abs _).symm ▸ bg i)
  have tailMajor := (summable_nat_add_iff L).mpr major
  have norms := tailMajor.of_nonneg_of_le (fun i => norm_nonneg (a (i+L))) (fun i => by
    rw [Real.norm_eq_abs]; exact bg (i+L))
  have id := sub.sum_add_tsum_nat_add L
  rw [←id,add_sub_cancel_left,←Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm norms).trans
  have comp := norms.tsum_le_tsum (fun i => (Real.norm_eq_abs _).symm ▸ bg (i+L)) tailMajor
  simpa only [tail,tsum_mul_left] using comp

lemma full_bound {a : ℕ → ℝ} {A M : ℝ} (bg : ∀ i,|a i|≤M*term A i) : |∑' i : ℕ,a i| ≤ M*full A := by
  simpa [full,tail] using one_dim bg 0

/-- A factorial product bound makes both tails of a square summation region small. -/
theorem rect_tail {A M : ℝ} (hA : 0≤A) (hM : 0≤M) {f : ℕ → ℕ → ℝ}
    (bg : ∀ k r,|f k r|≤M*term A k*term A r) (L : ℕ) :
    |total f-rect L f| ≤ 2*M*full A*tail A L := by
  let rows (k : ℕ) := ∑' r : ℕ, f k r
  have bRow (k : ℕ) : |rows k| ≤ (M*full A)*term A k := by
    calc
      _ ≤ (M*term A k)*full A := full_bound (bg k)
      _ = _ := by ring
  have a := one_dim bRow L
  have b : |(∑ k∈range L,rows k)-rect L f| ≤ (M*tail A L)*full A := by
    rw [rect,←sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ k∈range L, M*term A k*tail A L := sum_le_sum fun k _ => one_dim (bg k) L
      _ = (M*tail A L)*∑ k∈range L,term A k := by rw [mul_sum]; apply sum_congr rfl; intro i _; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (partial_le_full hA _) (mul_nonneg hM (tail_nonneg hA _))
  have tri := abs_sub_le (total f) (∑ k∈range L,rows k) (rect L f)
  have bnd := tri.trans (add_le_add a b)
  linarith only [bnd,show (M*full A)*tail A L+(M*tail A L)*full A=2*M*full A*tail A L by ring]

lemma tail_mono {A : ℝ} (hA : 0≤A) (L : ℕ) : tail A (L+1)≤tail A L := by
  have s := (summable_nat_add_iff L).mpr (term_summable A)
  have eq := s.sum_add_tsum_nat_add 1
  have rest : (∑' i : ℕ,term A (i+1+L))=tail A (L+1) := by
    unfold tail; congr 1; funext i; rw [show i+1+L=i+(L+1) by omega]
  change (∑ i∈range 1, term A (i+L))+(∑' i : ℕ, term A (i+1+L))=tail A L at eq
  rw [rest] at eq
  simp only [sum_range_one,zero_add] at eq
  linarith [term_nonneg hA L]

theorem negligible (p : ℕ) {A M : ℝ} (hA : 0≤A) (hM : 0≤M) {f : ℕ → ℕ → ℝ}
    (bg : ∀ k r, |f k r|≤M*term A k*term A r) :
    Tendsto (fun n : ℕ => (n:ℝ)^p * |total f-rect (SeatingTruncation.cutoff n+1) f|) atTop (𝓝 0) := by
  have limit := (SeatingTruncation.negligible_tail p 0 A hA).mul_const (2*M*full A)
  simp only [pow_zero,one_mul,zero_mul] at limit
  apply squeeze_zero (fun _ => by positivity) _ limit
  intro n
  let L := SeatingTruncation.cutoff n
  have c0 : 0≤2*M*full A := by have := full_nonneg hA; positivity
  calc
    _ ≤ (n:ℝ)^p*(2*M*full A*tail A L) := mul_le_mul_of_nonneg_left
      ((rect_tail hA hM bg (L+1)).trans (mul_le_mul_of_nonneg_left (tail_mono hA L) c0)) (by positivity)
    _ = _ := by
      have t : tail A L = ∑' r : ℕ,A^(L+r)/(L+r).factorial := by
        unfold tail term; apply tsum_congr; intro r; rw [Nat.add_comm r]
      rw [t]; change _ = ((n:ℝ)^p*(∑' r : ℕ,A^(L+r)/(L+r).factorial))*(2*M*full A); ring

/-- At a fixed rectangle no infinite-series rearrangement is needed to control the rowwise errors. -/
theorem rect_bound {A M : ℝ} (hA : 0≤A) (hM : 0≤M) (L : ℕ) (f : ℕ → ℕ → ℝ)
    (bg : ∀ k∈range L,∀ r∈range L, |f k r|≤M*term A k*term A r) :
    |rect L f| ≤ M*(full A)^2 := by
  unfold rect
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k∈range L, M*term A k*full A := by
      apply sum_le_sum; intro k hk
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply (sum_le_sum (bg k hk)).trans
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (partial_le_full hA L) (mul_nonneg hM (term_nonneg hA _))
    _ = (M*full A)*(∑ k∈range L,term A k) := by rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    _ ≤ (M*full A)*full A := mul_le_mul_of_nonneg_left (partial_le_full hA L) (mul_nonneg hM (full_nonneg hA))
    _ = _ := by ring

end SeatingFactorialRectangle
end

section

open Finset SeatingLayerEstimates SeatingLayerAverage SeatingRodEstimates SeatingFactorialRectangle

namespace SeatingDegreeJets

noncomputable def partialJet (f : ℕ → ℝ) (J : ℕ) (x : ℝ) := ∑ j∈range J, f j*x^j

lemma partial_sum {I : Type*} (T : Finset I) (a : I → ℕ → ℝ) (z x : ℝ) (J : ℕ) :
    partialJet (fun j => z*∑ i∈T,a i j) J x=z*∑ i∈T,partialJet (a i) J x := by
  unfold partialJet
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _; ring

noncomputable def rowCoeff (k r j : ℕ) := (-1:ℝ)^(k+r) * ∑ c∈range (k+1),coeff r k c j
noncomputable def rowMass (n k r : ℕ) [NeZero n] := (-1:ℝ)^(k+r) * ∑ c∈range (k+1),mass n r k c

def base (j : ℕ) := 4*2^(2*j)

lemma factor_bound (r k j : ℕ) : (k+1)*2^k*(major r k)^j ≤ 16^j*(base j)^k*(base j)^r := by
  have s : size r k ≤ 2^k*2^r := calc
    size r k ≤ (k+1)*(r+1) := by dsimp [size]; nlinarith [Nat.zero_le (k*r)]
    _ ≤ _ := Nat.mul_le_mul k.lt_two_pow_self r.lt_two_pow_self
  have add : (k+1)*2^k ≤ 4^k := by
    calc
      _ ≤ 2^k*2^k := Nat.mul_le_mul_right _ k.lt_two_pow_self
      _ = _ := (mul_pow 2 2 k).symm
  have castPow (i : ℕ) : (2^i)^(2*j)=(2^(2*j))^i := by rw [←pow_mul,←pow_mul,Nat.mul_comm i]
  have cmp : (2^(2*j))^r ≤ (base j)^r :=
    Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide : 0<4)) _
  calc
    _ = ((k+1)*2^k)*(16^j*(size r k)^(2*j)) := by rw [major,mul_pow,pow_mul]
    _ ≤ 4^k*(16^j*(2^k*2^r)^(2*j)) := by gcongr
    _ = 16^j*(base j)^k*(2^(2*j))^r := by rw [mul_pow,castPow,castPow,base,mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ cmp

lemma dominated (r k j : ℕ) : ((k+1:ℕ):ℝ)*weight r k*(major r k:ℝ)^j ≤
    (16:ℝ)^j*term (base j) k*term (base j) r := by
  have nat := factor_bound r k j
  have real : ((k+1:ℕ):ℝ)*2^k*(major r k:ℝ)^j ≤ (16:ℝ)^j*(base j:ℝ)^k*(base j:ℝ)^r := by exact_mod_cast nat
  calc
    _ = (((k+1:ℕ):ℝ)*2^k*(major r k:ℝ)^j)/((r.factorial:ℝ)*k.factorial) := by unfold weight; ring
    _ ≤ ((16:ℝ)^j*(base j:ℝ)^k*(base j:ℝ)^r)/((r.factorial:ℝ)*k.factorial) := div_le_div_of_nonneg_right real (by positivity)
    _ = _ := by unfold term; ring

lemma coefficient (k r j : ℕ) : |rowCoeff k r j| ≤ (16:ℝ)^j*term (base j) k*term (base j) r := by
  unfold rowCoeff
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _∈range (k+1),weight r k*(major r k:ℝ)^j := sum_le_sum fun c hc => coeff_bound r k c j (Nat.le_of_lt_succ (mem_range.mp hc))
    _ = ((k+1:ℕ):ℝ)*weight r k*(major r k:ℝ)^j := by simp; ring
    _ ≤ _ := dominated r k j

theorem row_error (n k r J : ℕ) [NeZero n] (room : 2*major r k≤n) :
    |rowMass n k r-partialJet (rowCoeff k r) J (n:ℝ)⁻¹| ≤
      (2*(16:ℝ)^J*(n:ℝ)⁻¹^J)*term (base J) k*term (base J) r := by
  let x := (n:ℝ)⁻¹
  unfold rowMass rowCoeff
  rw [partial_sum,←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,←sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _∈range (k+1), 2*weight r k*(major r k:ℝ)^J*x^J :=
      sum_le_sum fun c hc => layer_error n r k c J (Nat.le_of_lt_succ (mem_range.mp hc)) room
    _ = (2*x^J)*(((k+1:ℕ):ℝ)*weight r k*(major r k:ℝ)^J) := by simp; ring
    _ ≤ (2*x^J)*((16:ℝ)^J*term (base J) k*term (base J) r) :=
      mul_le_mul_of_nonneg_left (dominated r k J) (by dsimp [x]; positivity)
    _ = _ := by ring

end SeatingDegreeJets
end

section

open Finset Filter SeatingFactorialRectangle SeatingDegreeJets SeatingTagged SeatingLayerEstimates SeatingRodEstimates
open scoped Topology Classical

namespace SeatingRectangleJets

noncomputable def coefficient (j : ℕ) := total (fun k r => rowCoeff k r j)
noncomputable def moving (n j : ℕ) := rect (SeatingTruncation.cutoff n+1) (fun k r => rowCoeff k r j)

lemma exact_rect {n : ℕ} [NeZero n] (hn : 2<n) (L : ℕ) (small : L<n) :
    SeatingFixedCutoff.doubleAt n L L = rect (L+1) (fun k r => rowMass n k r) := by
  rw [SeatingFixedCutoff.doubleAt,dif_neg (NeZero.ne n),Finset.sum_div,rect]
  apply sum_congr rfl
  intro k hk
  have kn : k<n := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hk)) small
  rw [SeatingFixedCutoff.exact_mixed,Finset.mul_sum,Finset.sum_div]
  apply sum_congr rfl; intro r _
  rw [mixed_profiles hn kn r,rowMass,pow_add]
  simp only [mass_eq,Finset.mul_sum,Finset.sum_div]
  apply sum_congr rfl; intro c _; ring

lemma partial_rect (L J : ℕ) (x : ℝ) :
    partialJet (fun j => rect L (fun k r => rowCoeff k r j)) J x =
      rect L (fun k r => partialJet (rowCoeff k r) J x) := by
  have linear (a : ℕ → ℕ → ℝ) : partialJet (fun j => ∑ i∈range L,a i j) J x =
      ∑ i∈range L,partialJet (a i) J x := by simpa only [one_mul] using partial_sum (range L) a 1 x J
  unfold rect
  rw [linear]
  apply sum_congr rfl; intro k _
  exact linear _

/-- The constant in this bound is independent of n and of either finite cutoff. -/
theorem rect_error {n L : ℕ} [NeZero n] (hn : 2<n) (small : L<n) (hL : 4≤L) (power : L^8≤n) (J : ℕ) :
    |SeatingFixedCutoff.doubleAt n L L-partialJet (fun j => rect (L+1) (fun k r => rowCoeff k r j)) J (n:ℝ)⁻¹| ≤
      (2*(16:ℝ)^J*(n:ℝ)⁻¹^J)*(full (base J))^2 := by
  rw [exact_rect hn L small,partial_rect]
  have linear (f g : ℕ → ℕ → ℝ) : rect (L+1) f-rect (L+1) g=rect (L+1) (fun k r => f k r-g k r) := by
    simp only [rect,Finset.sum_sub_distrib]
  rw [linear]
  apply rect_bound (A:=(base J:ℝ)) (by positivity) (by positivity)
  intro k hk r hr
  have h := room_at_cutoff (Nat.le_of_lt_succ (mem_range.mp hr)) (Nat.le_of_lt_succ (mem_range.mp hk)) hL power
  exact row_error n k r J h

lemma truncation_tail (p j : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)^p*|coefficient j-moving n j|) atTop (𝓝 0) :=
  SeatingFactorialRectangle.negligible p (A:=(base j:ℝ)) (M:=(16:ℝ)^j) (by positivity) (by positivity)
    (fun k r => SeatingDegreeJets.coefficient k r j)

lemma from_abs (p : ℕ) (f : ℕ → ℝ)
    (lim : Tendsto (fun n : ℕ => (n:ℝ)^p*|f n|) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)^p*f n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs,abs_mul,abs_pow,Nat.abs_cast] using lim

lemma decay (p : ℕ) (M : ℝ) : Tendsto (fun n : ℕ => (n:ℝ)^p*((n:ℝ)⁻¹^(p+1)*M)) atTop (𝓝 0) := by
  have z : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have scaled := z.mul_const M
  rw [zero_mul] at scaled
  apply scaled.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have pos : (n:ℝ)≠0 := by positivity
  rw [pow_succ,inv_pow]; field_simp

open SeatingTruncation in
theorem negligible_moving (p : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)^p*
    |SeatingFixedCutoff.doubleAt n (cutoff n) (cutoff n)-partialJet (moving n) (p+1) (n:ℝ)⁻¹|) atTop (𝓝 0) := by
  let J := p+1
  let M := 2*(16:ℝ)^J*(full (base J))^2
  apply squeeze_zero' (.of_forall (fun _ => by positivity)) _ (decay p M)
  filter_upwards [eventually_ge_atTop 3,cutoff_atTop.eventually_ge_atTop 4] with n hn hL
  let L := cutoff n
  have ln : L^8≤n := Nat.pow_nthRoot_le (.inl (by decide : 8≠0))
  have low : L<n := by
    have t : L^2≤L^8 := Nat.pow_le_pow_right (by change 1≤cutoff n; omega) (by decide)
    have big : L+1≤L^2 := by rw [pow_two]; have le : 4≤L := hL; nlinarith
    omega
  let : NeZero n := ⟨by omega⟩
  have e := rect_error (show 2<n by omega) low hL ln J
  apply mul_le_mul_of_nonneg_left _ (show (0:ℝ)≤(n:ℝ)^p by positivity)
  apply e.trans_eq
  dsimp [M,J]; ring

end SeatingRectangleJets
end

section

open Finset Filter OMA.S_oeis_a393831 SeatingTruncation SeatingDegreeJets SeatingRectangleJets
open scoped Topology

namespace SeatingAllOrders

/-- Infinite coefficient sums can replace the growing finite rectangle to any prescribed
order. Each individual coefficient has two absolutely summable factorial tails. -/
theorem extend (p J : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)^p*(partialJet (moving n) J (n:ℝ)⁻¹-
    partialJet SeatingRectangleJets.coefficient J (n:ℝ)⁻¹)) atTop (𝓝 0) := by
  have inverse : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  let t (j n : ℕ) := (n:ℝ)^p*((moving n j-SeatingRectangleJets.coefficient j)*(n:ℝ)⁻¹^j)
  have one (j : ℕ) : Tendsto (t j) atTop (𝓝 0) := by
    have tail := from_abs p (fun n => SeatingRectangleJets.coefficient j-moving n j) (truncation_tail p j)
    have lim := tail.neg.mul (inverse.pow j)
    simp only [neg_zero,zero_mul] at lim
    apply lim.congr
    intro n; dsimp [t]; ring
  have lim := tendsto_finsetSum (range J) (fun j _ => one j)
  simp only [sum_const_zero] at lim
  apply lim.congr
  intro n
  dsimp only [partialJet,t]
  rw [←sum_sub_distrib,mul_sum]
  apply sum_congr rfl; intro j _; ring

/-- Full inverse-power expansion for the actual fraction of catalogue permutations. -/
theorem probability (p : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)^p *
    ((count n:ℝ)/n.factorial-partialJet SeatingRectangleJets.coefficient (p+1) (n:ℝ)⁻¹)) atTop (𝓝 0) := by
  let a (n : ℕ) := SeatingFixedCutoff.doubleAt n (cutoff n) (cutoff n)
  let b (n : ℕ) := partialJet (moving n) (p+1) (n:ℝ)⁻¹
  have edges := from_abs p (fun n => (count n:ℝ)/n.factorial-a n) (SeatingDoubleLimit.negligible p)
  have jets := from_abs p (fun n => a n-b n) (negligible_moving p)
  have joined := (edges.add jets).add (extend p (p+1))
  simp only [add_zero] at joined
  apply joined.congr
  intro n; dsimp [a,b]; ring

noncomputable def coefficient (j : ℕ) := Real.exp 3 * SeatingRectangleJets.coefficient j

/-- The coefficients used by the officially stated first reduction step include the
normalization exp(3). Their low-order numerical identification is a separate assertion. -/
theorem normalized (p : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)^p *
    (Real.exp 3*((count n:ℝ)/n.factorial)-∑ j∈range (p+1),coefficient j/(n:ℝ)^j)) atTop (𝓝 0) := by
  have lim := (probability p).const_mul (Real.exp 3)
  rw [mul_zero] at lim
  apply lim.congr
  intro n
  have e : (∑ j∈range (p+1),coefficient j/(n:ℝ)^j) =
      Real.exp 3 * partialJet SeatingRectangleJets.coefficient (p+1) (n:ℝ)⁻¹ := by
    rw [partialJet,mul_sum]
    apply sum_congr rfl; intro j _; simp only [coefficient,inv_pow,div_eq_mul_inv]; ring
  rw [e]; ring

end SeatingAllOrders
end

end

end

section

namespace SeatingJets

open Filter Polynomial
open scoped Topology

noncomputable def truncSeq (b : ℕ → ℝ) (k n : ℕ) : ℝ := ∑ j ∈ Finset.range (k+1), b j/(n:ℝ)^j

def Approx (k : ℕ) (u v : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n:ℝ)^k*(u n-v n)) atTop (𝓝 0)

noncomputable def atInv (P : Polynomial ℝ) (n : ℕ) : ℝ := P.eval (n:ℝ)⁻¹

theorem small (k : ℕ) {u v : ℕ → ℝ} (h : Approx k u v) {i : ℕ} (hi : i≤k) : Approx i u v := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hi
  subst k
  have s := h.mul ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).pow d :
      Tendsto (fun n : ℕ => (n:ℝ)⁻¹^d) atTop (𝓝 ((0:ℝ)^d)))
  unfold Approx
  apply (s.congr' ?_).trans (by simp)
  filter_upwards [eventually_ge_atTop 1] with n hn
  dsimp
  rw [pow_add,inv_pow]
  field_simp [show (n:ℝ)≠0 by positivity]

theorem trans {k : ℕ} {u v w : ℕ → ℝ} (h : Approx k u v) (h' : Approx k v w) : Approx k u w := by
  unfold Approx at *
  have a := h.add h'
  apply (a.congr ?_).trans (by simp)
  intro n
  ring

theorem symm {k : ℕ} {u v : ℕ → ℝ} (h : Approx k u v) : Approx k v u := by
  unfold Approx at *
  have a := h.neg
  apply (a.congr ?_).trans (by simp)
  intro n
  ring

theorem tail_monomial (k j : ℕ) (hj : k<j) (b : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^k*(b/(n:ℝ)^j)) atTop (𝓝 0) := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ j by omega)
  have degree : j=k+(d+1) := by omega
  have z : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)^(d+1)) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).pow (d+1) :
      Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)^(d+1)) atTop (𝓝 ((0:ℝ)^(d+1))))
  have s := z.const_mul b
  apply (s.congr' ?_).trans (by simp)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [degree,pow_add,inv_pow]; field_simp [show (n:ℝ)≠0 by positivity]; rw [pow_add,pow_succ]; ring

theorem poly_tail (P : Polynomial ℝ) (k : ℕ) : Approx k (atInv P) (truncSeq P.coeff k) := by
  classical
  let M := max (P.natDegree+1) (k+1)
  have ev (n : ℕ) : atInv P n = ∑ j ∈ Finset.range M, P.coeff j/(n:ℝ)^j := by
    have h := Polynomial.eval_eq_sum_range (x:=(n:ℝ)⁻¹) (p:=P)
    rw [atInv,h]
    simp only [inv_pow,←div_eq_mul_inv]
    apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
    intro j _ hj
    have d : P.natDegree<j := by simpa using hj
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt d]
  let T := Finset.range M \ Finset.range (k+1)
  have ht (n : ℕ) : (n:ℝ)^k*(atInv P n-truncSeq P.coeff k n) =
      ∑ j ∈ T, (n:ℝ)^k*(P.coeff j/(n:ℝ)^j) := by
    have sub : Finset.range (k+1) ⊆ Finset.range M := Finset.range_mono (le_max_right _ _)
    rw [ev,truncSeq,←Finset.sum_sdiff sub,add_sub_cancel_right,Finset.mul_sum]
  unfold Approx
  simp_rw [ht]
  convert tendsto_finsetSum T (fun j hj => tail_monomial k j (by
    have h := (Finset.mem_sdiff.mp hj).2; simp at h; omega) (P.coeff j)) using 1
  simp

theorem consistent {k : ℕ} {u : ℕ → ℝ} {b c : ℕ → ℝ}
    (hb : ∀ i≤k, Approx i u (truncSeq b i)) (hc : ∀ i≤k, Approx i u (truncSeq c i)) :
    ∀ i≤k,b i=c i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have z := trans (symm (hb i hi)) (hc i hi)
    have common : ∀ n : ℕ, (∑ j ∈ Finset.range i,b j/(n:ℝ)^j) =
        ∑ j ∈ Finset.range i,c j/(n:ℝ)^j := by
      intro n
      exact Finset.sum_congr rfl fun j hj => by rw [ih j (Finset.mem_range.mp hj) ((Finset.mem_range.mp hj).le.trans hi)]
    have a : Tendsto (fun _ : ℕ => b i - c i) atTop (𝓝 0) := z.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [truncSeq,Finset.sum_range_succ,common]
      field_simp [show (n:ℝ)≠0 by positivity]
      ring)
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds a)

theorem fits {u : ℕ → ℝ} {P : ℕ → Polynomial ℝ} (proved : ∀ k, Approx k u (atInv (P k))) :
    ∀ k, Approx k u (truncSeq (fun j => (P j).coeff j) k) := by
  have piece (i k : ℕ) (hi : i≤k) : Approx i u (truncSeq (P k).coeff i) :=
    trans (small k (proved k) hi) (poly_tail _ _)
  intro k
  have links (j : ℕ) (hj : j≤k) : (P j).coeff j = (P k).coeff j :=
    consistent (fun i hi => piece i j hi) (fun i hi => piece i k (hi.trans hj)) j le_rfl
  have eqp : truncSeq (fun j => (P j).coeff j) k = truncSeq (P k).coeff k := by
    funext n; unfold truncSeq
    exact Finset.sum_congr rfl fun j hj => by dsimp; rw [links j (by simpa using hj)]
  rw [eqp]
  exact piece k k le_rfl

end SeatingJets

namespace SeatingJets
open Filter Polynomial
open scoped Topology

noncomputable def argument (b : ℕ → ℝ) (k : ℕ) : Polynomial ℝ :=
  1 - ∑ j ∈ Finset.range (k+1), C (b j) * X^j

noncomputable def logPoly (b : ℕ → ℝ) (a : ℝ) (k : ℕ) : Polynomial ℝ :=
  C (-a) - ∑ i ∈ Finset.range k, C ((i+1:ℝ)⁻¹) * (argument b k)^(i+1)

theorem eval_argument (b : ℕ → ℝ) (k n : ℕ) : atInv (argument b k) n = 1 - truncSeq b k n := by
  simp [atInv,argument,truncSeq,Polynomial.eval_finsetSum,div_eq_mul_inv,inv_pow]

theorem eval_logPoly (b : ℕ → ℝ) (a : ℝ) (k n : ℕ) : atInv (logPoly b a k) n =
    -a - ∑ i ∈ Finset.range k, (atInv (argument b k) n)^(i+1)/(i+1:ℝ) := by
  simp [atInv,logPoly,Polynomial.eval_finsetSum,div_eq_mul_inv,mul_comm]

theorem powers_approx {k : ℕ} {u v : ℕ → ℝ} (h : Approx k u v)
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0)) (j : ℕ) :
    Approx k (fun n => u n^j) (fun n => v n^j) := by
  induction j with
  | zero => simp [Approx]
  | succ j ih =>
    have h₁ := ih.mul hu
    have h₂ := (hv.pow j).mul h
    unfold Approx
    apply ((h₁.add h₂).congr ?_).trans (by simp)
    intro n
    dsimp
    rw [pow_succ,pow_succ]
    ring

theorem log_series_error (k : ℕ) (u : ℕ → ℝ) (B : ℝ)
    (hu : Tendsto u atTop (𝓝 0)) (hnu : Tendsto (fun n : ℕ => (n:ℝ)*u n) atTop (𝓝 B)) :
    Tendsto (fun n : ℕ => (n:ℝ)^k*((∑ i ∈ Finset.range k, (u n)^(i+1)/(i+1:ℝ)) +
      Real.log (1-u n))) atTop (𝓝 0) := by
  have ha : Tendsto (fun n => |u n|) atTop (𝓝 0) := by simpa using hu.abs
  have hb := ((hnu.abs.pow k).mul ha).const_mul 2
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ (hb.trans (by simp))
  filter_upwards [ha.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn
  have q := Real.abs_log_sub_add_sum_range_le (x:=u n) (by linarith : |u n|<1) k
  have pn : 0 ≤ (n:ℝ)^k := by positivity
  have dn : 0<1-|u n| := by linarith
  have q' : |(∑ i ∈ Finset.range k,(u n)^(i+1)/(i+1:ℝ)) + Real.log (1-u n)| ≤
      2*|u n|^(k+1) := q.trans ((div_le_iff₀ dn).2 (by nlinarith [pow_nonneg (abs_nonneg (u n)) (k+1)]))
  change |(n:ℝ)^k * _| ≤ 2*(|(n:ℝ)*u n|^k*|u n|)
  simp only [abs_mul, abs_of_nonneg pn, Nat.abs_cast, mul_pow]
  calc
    _ ≤ (n:ℝ)^k*(2*|u n|^(k+1)) := mul_le_mul_of_nonneg_left q' pn
    _ = _ := by ring

theorem matching_poly (a : ℝ) (b g : ℕ → ℝ) (b0 : b 0=1)
    (hg : ∀ k, Approx k (fun n => Real.exp a*g n) (truncSeq b k)) (k : ℕ) :
    Approx k (fun n => Real.log (g n)) (atInv (logPoly b a k)) := by
  let u : ℕ → ℝ := fun n => 1-Real.exp a*g n
  let v : ℕ → ℝ := atInv (argument b k)
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := (hg 0).neg
    simpa [u,Approx,truncSeq,b0,neg_sub] using h
  have hnu : Tendsto (fun n : ℕ => (n:ℝ)*u n) atTop (𝓝 (-b 1)) := by
    have s := ((hg 1).neg).sub_const (b 1)
    apply (s.congr' ?_).trans (by simp)
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [u,truncSeq,Finset.sum_range_succ,b0]
    field_simp [show (n:ℝ)≠0 by positivity]
    ring
  have hvu : Approx k u v := by
    unfold Approx; simp only [u,v,eval_argument,sub_sub_sub_cancel_left]
    exact symm (hg k)
  have hv : Tendsto v atTop (𝓝 0) := by
    have e := small k hvu (Nat.zero_le k)
    have t := hu.sub e
    simpa [Approx] using t
  have series := log_series_error k u _ hu hnu
  have replacement : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range k,
      (n:ℝ)^k*((v n^(i+1))/(i+1:ℝ)-(u n^(i+1))/(i+1:ℝ))) atTop (𝓝 0) := by
    have localTerm (i : ℕ) := ((symm (powers_approx hvu hu hv (i+1))).div_const (i+1:ℝ))
    apply ((tendsto_finsetSum (Finset.range k) (fun i _ => localTerm i)).congr ?_).trans (by simp)
    intro n
    exact Finset.sum_congr rfl fun i _ => by dsimp; ring
  have positive := hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  unfold Approx
  apply ((series.add replacement).congr' ?_).trans (by simp)
  filter_upwards [positive] with n hn
  have gpos : 0 < g n := by
    change 1-Real.exp a*g n<1 at hn
    by_contra! hg'; linarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos a).le hg']
  have logu : Real.log (1-u n) = a + Real.log (g n) := by
    simp [u,Real.log_mul (Real.exp_pos a).ne' gpos.ne']
  rw [eval_logPoly,logu]
  simp only [←Finset.mul_sum,Finset.sum_sub_distrib]
  change _ = (n:ℝ)^k*(Real.log (g n)-(-a-∑ i ∈ Finset.range k,v n^(i+1)/(i+1:ℝ)))
  ring

end SeatingJets

namespace SeatingJets
open Filter Polynomial
open scoped Topology
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in

theorem jet_low (b : ℕ → ℝ) (a : ℝ) (b0 : b 0=1) :
    (logPoly b a 0).coeff 0 = -a ∧ (logPoly b a 1).coeff 1 = b 1 ∧
    (logPoly b a 2).coeff 2 = b 2-(b 1)^2/2 ∧
    (logPoly b a 3).coeff 3 = b 3-b 1*b 2+(b 1)^3/3 := by
  have c0 (p q : Polynomial ℝ) : (p*q).coeff 0=p.coeff 0*q.coeff 0 := Polynomial.mul_coeff_zero ..
  have c1 (p q : Polynomial ℝ) : (p*q).coeff 1=p.coeff 0*q.coeff 1+p.coeff 1*q.coeff 0 := Polynomial.mul_coeff_one ..
  have c2 (p q : Polynomial ℝ) : (p*q).coeff 2=p.coeff 0*q.coeff 2+p.coeff 1*q.coeff 1+p.coeff 2*q.coeff 0 := by
    rw [Polynomial.coeff_mul,Finset.Nat.antidiagonal_eq_map]; simp [Finset.sum_range_succ]; rfl
  have c3 (p q : Polynomial ℝ) : (p*q).coeff 3=p.coeff 0*q.coeff 3+p.coeff 1*q.coeff 2+p.coeff 2*q.coeff 1+p.coeff 3*q.coeff 0 := by
    rw [Polynomial.coeff_mul,Finset.Nat.antidiagonal_eq_map]; simp [Finset.sum_range_succ]; rfl
  refine ⟨?_,?_,?_,?_⟩ <;>
    norm_num [logPoly,argument,Finset.sum_range_succ,b0,Polynomial.coeff_sub,Polynomial.coeff_add,
      Polynomial.coeff_C_mul,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C,Polynomial.coeff_X,
      Polynomial.coeff_one,pow_succ,c0,c1,c2,c3] <;> ring

theorem log_expansion (g b : ℕ → ℝ) (a : ℝ) (b0 : b 0=1)
    (hg : ∀ k, Approx k (fun n => Real.exp a*g n) (truncSeq b k)) :
    ∃ c : ℕ → ℝ, c 0= -a ∧ c 1=b 1 ∧ c 2=b 2-(b 1)^2/2 ∧
      c 3=b 3-b 1*b 2+(b 1)^3/3 ∧ ∀ k, Approx k (fun n => Real.log (g n)) (truncSeq c k) := by
  obtain ⟨h0,h1,h2,h3⟩ := jet_low b a b0
  exact ⟨fun j => (logPoly b a j).coeff j,h0,h1,h2,h3,fits (matching_poly a b g b0 hg)⟩
end SeatingJets

end

section

-- Prior first-order result: desk note 462170, IntelligentRebel.

section

open Finset Filter OMA.S_oeis_a393831 SeatingAffineGraph SeatingProfileSeries SeatingRationalProfiles
open SeatingRods SeatingTagged SeatingPlacement SeatingShiftedJets SeatingLayerAverage SeatingLayerEstimates
open SeatingDegreeJets SeatingFactorialRectangle
open scoped Topology Classical

namespace SeatingLeadingTerm

lemma divided_zero (a : ℕ → ℝ) (v : ℕ) : divided a v 0=a 0 := by
  induction v with
  | zero => rfl
  | succ v ih => simp [divided,SeatingProfileSeries.convolution,ih]

lemma pattern_leading {D V : Type*} [Fintype D] [Fintype V] (P : Pattern D V)
    (properP : ∀ e,source P e≠target P e ∨ offset P e≠0) : jet P 0=1 := by
  classical
  rw [jet,divided_zero,normalized,if_pos (Nat.zero_le _),Nat.sub_zero,polynomial]
  have h := top_coefficient (source P) (target P) (offset P) univ (fun e _ => properP e)
  exact_mod_cast h

lemma rod_leading {F R : Type*} [Fintype F] [Fintype R] (w : R → ℕ) (s : R → Bool) :
    jet (pattern F w s) 0=1 := pattern_leading _ (proper w s)

/-- Every fixed-excess profile starts with coefficient one before division by label factorials. -/
lemma first_layer (r k c : ℕ) (le : c≤k) : coeff r k c (k-c)=
    (((k-1).choose (k-c):ℕ):ℝ)*2^c/((r.factorial:ℝ)*c.factorial) := by
  unfold coeff avg
  simp only [atom,shifted,le_refl,if_true,Nat.sub_self,rod_leading,sum_const,nsmul_eq_mul,mul_one]
  rw [family_card, SeatingWidthCounts.widths c k le, Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

lemma layer_vanish (r k c j : ℕ) (h : j<k-c) : coeff r k c j=0 := by
  simp [coeff,avg,atom,shifted,not_le.mpr h]

lemma row_zero (k r : ℕ) : rowCoeff k r 0 = term (-2) k*term (-1) r := by
  have top : coeff r k k 0 = (2:ℝ)^k/((r.factorial:ℝ)*k.factorial) := by
    simpa only [Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,one_mul] using first_layer r k k le_rfl
  rw [rowCoeff,sum_range_succ,show (∑ c∈range k, coeff r k c 0)=0 by
    apply sum_eq_zero; intro c hc; exact layer_vanish r k c 0 (Nat.sub_pos_of_lt (mem_range.mp hc)),zero_add,top]
  unfold term
  rw [pow_add,show (-2:ℝ)=(-1)*2 by norm_num,mul_pow]
  ring

lemma exp_series (z : ℝ) : (∑' r : ℕ,term z r)=Real.exp z := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]; rfl

/-- The actual limiting probability is exp(−3). This identifies the first normalized
coefficient in addition to proving existence of the expansion to every order. -/
theorem leading : SeatingAllOrders.coefficient 0=1 := by
  unfold SeatingAllOrders.coefficient SeatingRectangleJets.coefficient total
  simp_rw [row_zero,tsum_mul_left,exp_series,tsum_mul_right,exp_series]
  rw [←Real.exp_add,←Real.exp_add]
  norm_num

end SeatingLeadingTerm
end

section

open Finset Filter Polynomial SeatingAffineGraph

namespace SeatingCanonicalPlanes

abbrev Plane (V : Type*) := V × V × ℤ
def left {V : Type*} (h : Plane V) := h.1
def right {V : Type*} (h : Plane V) := h.2.1
def bias {V : Type*} (h : Plane V) := h.2.2

def canon {V : Type*} [LinearOrder V] (x y : V) (a : ℤ) : Plane V :=
  if x≤y then (x,y,a) else (y,x,-a)

def planes {V E : Type*} [LinearOrder V] (s t : E → V) (a : E → ℤ) (T : Finset E) : Finset (Plane V) :=
  (T.filter (fun i => s i≠t i)).image (fun i => canon (s i) (t i) (a i))

lemma mem_planes {V E : Type*} [LinearOrder V] (s t : E → V) (a : E → ℤ) (T : Finset E) (h : Plane V) :
    h∈planes s t a T ↔ ∃ i∈T, s i≠t i ∧ canon (s i) (t i) (a i)=h := by
  simp only [planes,mem_image,mem_filter]; aesop

lemma sorted {V E : Type*} [LinearOrder V] (s t : E → V) (a : E → ℤ) (T : Finset E) :
    ∀ h∈planes s t a T, left h<right h := by
  rintro _ h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have diff := (mem_filter.mp hi).2
  by_cases le : s i≤t i <;> simp [canon,le,left,right,lt_of_le_of_ne,lt_of_not_ge,diff]

lemma canon_hit {V : Type*} [LinearOrder V] {n : ℕ} (f : V → ZMod n) (x y : V) (a : ℤ) :
    f (right (canon x y a))-f (left (canon x y a))=(bias (canon x y a):ZMod n) ↔ f y-f x=(a:ZMod n) := by
  by_cases h : x≤y
  · simp [canon,h,left,right,bias]
  · simp only [canon,if_neg h,left,right,bias,Int.cast_neg]
    constructor <;> intro eq <;> linear_combination -eq

/-- Remove repeated, reversed and identically impossible equations without changing the
actual characteristic polynomial. A zero self-loop is excluded by the properness premise. -/
theorem polynomial_eq {V E : Type*} [Fintype V] [LinearOrder V] (s t : E → V) (a : E → ℤ)
    (T : Finset E) (proper : ∀ i∈T,s i≠t i ∨ a i≠0) :
    characteristic s t a T = characteristic left right bias (planes s t a T) := by
  classical
  let M := ∑ i∈T,(a i).natAbs
  apply polynomial_ext_eventual
  filter_upwards [eventual_eval s t a T,eventual_eval left right bias (planes s t a T),eventually_ge_atTop M]
    with n h1 h2 hn
  rw [h1,h2]
  suffices eq : avoided (n:=n+1) s t a T=avoided left right bias (planes s t a T) by rw [eq]
  ext f; rw [mem_avoided,mem_avoided]
  constructor
  · intro original z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (canon_hit f _ _ _).not.mpr (original _ (mem_filter.mp hi).1)
  · intro reduced i hi
    by_cases diff : s i=t i
    · have nz := (proper i hi).resolve_left (not_not.mpr diff)
      have size : (a i).natAbs≤M := single_le_sum (fun j _ => Nat.zero_le (a j).natAbs) hi
      have free : (a i:ZMod (n+1))≠0 := by
        intro hz
        have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz
        apply nz (Int.eq_zero_of_abs_lt_dvd dv ?_)
        rw [Int.abs_eq_natAbs]; exact_mod_cast Nat.lt_succ_of_le (size.trans hn)
      simpa only [diff,sub_self] using free.symm
    · apply (canon_hit f _ _ _).not.mp
      exact reduced _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,diff⟩,rfl⟩)

lemma restriction_proper {V : Type*} [LinearOrder V] (h g : Plane V)
    (sh : left h<right h) (sg : left g<right g) (ne : g≠h) :
    replace (left h) (right h) sh.ne (left g) ≠ replace (left h) (right h) sh.ne (right g) ∨
      restricted (right h) (bias h) left right bias g ≠ 0 := by
  obtain ⟨x,y,d⟩ := h; obtain ⟨u,v,a⟩ := g
  change x<y at sh; change u<v at sg
  change replace x y sh.ne u ≠ replace x y sh.ne v ∨ a-shift y d v + shift y d u ≠ 0
  by_contra! bad
  have eq := congrArg Subtype.val bad.1
  have off := bad.2
  by_cases eu : u=y <;> by_cases ev : v=y
  · exact sg.ne (eu.trans ev.symm)
  · simp only [replace,dif_pos eu,dif_neg ev] at eq
    exact (not_lt_of_ge sh.le) (eu ▸ eq.symm ▸ sg)
  · simp only [replace,dif_neg eu,dif_pos ev] at eq
    simp only [shift,if_pos ev,if_neg eu,add_zero,sub_eq_zero] at off
    exact ne (by simp [eq,ev,off])
  · simp only [replace,dif_neg eu,dif_neg ev] at eq
    exact sg.ne eq

/-- The first subleading coefficient is minus the number of distinct affine hyperplanes. -/
theorem codim_one {V : Type*} [Fintype V] [LinearOrder V] (T : Finset (Plane V))
    (ordered : ∀ h∈T,left h<right h) (hV : 0<Fintype.card V) :
    (characteristic left right bias T).coeff (Fintype.card V-1) = -(T.card:ℤ) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [characteristic_empty,Polynomial.coeff_X_pow,show Fintype.card V-1≠Fintype.card V by omega]
  | @insert h T fresh ih =>
    have sh := ordered h (mem_insert_self ..)
    have ordT := fun g (hg : g∈T) => ordered g (mem_insert_of_mem hg)
    have main := ih ordT
    rw [characteristic_deletion left right bias T h sh.ne,coeff_sub,main,card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one]
    let W := {u : V // u≠right h}
    have sz : Fintype.card W=Fintype.card V-1 := by simp [W,Fintype.card_subtype_compl]
    have res := top_coefficient (replace (left h) (right h) sh.ne ∘ left)
      (replace (left h) (right h) sh.ne ∘ right) (restricted (right h) (bias h) left right bias) T
      (fun g hg => restriction_proper h g sh (ordT g hg) (fun e => fresh (e ▸ hg)))
    rw [show Fintype.card V-1=Fintype.card W from sz.symm,res]; ring

end SeatingCanonicalPlanes
end

section

open Finset SeatingProfileSeries

namespace SeatingDenominatorJets

noncomputable def first (v : ℝ) := v*(v-1)/2
noncomputable def second (v : ℝ) := v*(v-1)*(v+1)*(3*v-2)/24
noncomputable def third (v : ℝ) := v^2*(v-1)^2*(v+1)*(v+2)/48

/-- The normalized falling-factorial denominator acts explicitly on the first four
coefficients of an arbitrary numerator, with no assumption on the number of vertices. -/
theorem three (a : ℕ → ℝ) (v : ℕ) :
    divided a v 0=a 0 ∧ divided a v 1=a 1+first v*a 0 ∧
    divided a v 2=a 2+first v*a 1+second v*a 0 ∧
    divided a v 3=a 3+first v*a 2+second v*a 1+third v*a 0 := by
  induction v with
  | zero => simp [divided,first,second,third]
  | succ v ih =>
    obtain ⟨h0,h1,h2,h3⟩ := ih
    refine ⟨?_,?_,?_,?_⟩ <;>
      norm_num [divided,SeatingProfileSeries.convolution,Finset.sum_range_succ,h0,h1,h2,h3,first,second,third] <;> ring

end SeatingDenominatorJets
end

section

open Finset SeatingRods SeatingCanonicalPlanes

namespace SeatingUnitPlanes

abbrev Seat (r k : ℕ) := Coord (Fin r) (Fin k)
abbrev Pair (m : ℕ) := {a : Fin m × Fin m // a.1<a.2}
abbrev Link (r k : ℕ) := Fin r × Fin k × Bool × Fin 2
abbrev Same (k : ℕ) := Pair k × Bool × Fin 3
abbrev Own {k : ℕ} (s : Fin k → Bool) := (i : Fin k) × Fin (if s i then 1 else 2)
abbrev Key (r k : ℕ) (s : Fin k → Bool) := (Pair r ⊕ Link r k) ⊕ (Same k ⊕ Own s)

def number {r k : ℕ} : Seat r k → ℕ
  | .inl i => i.val
  | .inr (i,b) => r+2*i.val+b.toNat

lemma number_inj {r k : ℕ} : Function.Injective (@number r k) := by
  rintro (i|⟨i,b⟩) (j|⟨j,e⟩) eq
  · exact congrArg Sum.inl (Fin.ext eq)
  · change i.val=r+2*j.val+e.toNat at eq; have := i.isLt; omega
  · change r+2*i.val+b.toNat=j.val at eq; have := j.isLt; omega
  · change r+2*i.val+b.toNat=r+2*j.val+e.toNat at eq
    cases b <;> cases e <;> simp [Bool.toNat] at eq <;> first | exact congrArg (fun h => Sum.inr (h,_)) (Fin.ext eq) | omega

abbrev seatOrder (r k : ℕ) : LinearOrder (Seat r k) := LinearOrder.lift' number number_inj

def encode {r k : ℕ} (s : Fin k → Bool) : Key r k s → Plane (Seat r k)
  | .inl (.inl p) => (.inl p.val.1,.inl p.val.2,0)
  | .inl (.inr (i,j,b,t)) => (.inl i,.inr (j,b),-(t.val:ℤ))
  | .inr (.inl (p,b,t)) => (.inr (p.val.1,b),.inr (p.val.2,b),(t.val:ℤ)-1)
  | .inr (.inr ⟨i,t⟩) => (.inr (i,false),.inr (i,true),if s i then 0 else 2*(t.val:ℤ)-1)

lemma increasing {r k : ℕ} (s : Fin k → Bool) (a : Key r k s) :
    number (left (encode s a)) < number (right (encode s a)) := by
  rcases a with (p|⟨i,j,b,t⟩)|(⟨p,b,t⟩|⟨i,t⟩)
  · exact p.property
  · change i.val<r+2*j.val+b.toNat; have := i.isLt; omega
  · change r+2*p.val.1.val+b.toNat<r+2*p.val.2.val+b.toNat
    have e : p.val.1.val<p.val.2.val := p.property; omega
  · simp [encode,number,left,right,Bool.toNat]

private lemma self_eq {k : ℕ} (s : Fin k → Bool) (i : Fin k) (t u : Fin (if s i then 1 else 2))
    (h : (if s i then (0:ℤ) else 2*(t.val:ℤ)-1)=(if s i then 0 else 2*(u.val:ℤ)-1)) : t=u := by
  apply Fin.ext
  by_cases e : s i=true
  · have ht := t.isLt; have hu := u.isLt; simp [e] at ht hu; omega
  · simp [e] at h; omega

lemma injective {r k : ℕ} (s : Fin k → Bool) : Function.Injective (encode (r:=r) s) := by
  rintro ((p|⟨i,j,b,t⟩)|(⟨p,b,t⟩|⟨i,t⟩)) ((q|⟨i',j',b',t'⟩)|(⟨q,b',t'⟩|⟨i',t'⟩)) h <;>
    simp only [encode,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,
      and_self, false_and, and_false, and_true, neg_inj,sub_left_inj,Int.natCast_inj] at h ⊢
  all_goals try contradiction
  · exact Subtype.ext (Prod.ext h.1 h.2)
  · exact ⟨h.1,h.2.1.1,h.2.1.2,Fin.ext h.2.2⟩
  · obtain ⟨⟨a,bb⟩,⟨c,_⟩,ht⟩ := h
    exact ⟨Subtype.ext (Prod.ext a c),bb,Fin.ext ht⟩
  · obtain ⟨⟨a,bb⟩,⟨c,dd⟩,_⟩ := h
    exact False.elim (p.property.ne (a.trans c.symm))
  · obtain ⟨⟨a,bb⟩,⟨c,dd⟩,_⟩ := h
    exact False.elim (q.property.ne (a.symm.trans c))
  · obtain ⟨eq,_,rest⟩ := h
    subst i'; exact Sigma.ext rfl (heq_of_eq (self_eq s i t t' rest))

private def pairEquiv (m : ℕ) : Pair m ≃ ((j : Fin m) × Fin j.val) where
  toFun p := ⟨p.val.2,⟨p.val.1.val,p.property⟩⟩
  invFun p := ⟨(⟨p.2.val,p.2.isLt.trans p.1.isLt⟩,p.1),p.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma card_pair (m : ℕ) : Fintype.card (Pair m)=m.choose 2 := by
  rw [Fintype.card_congr (pairEquiv m),Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc,Nat.choose_succ_succ, Nat.choose_one_right]
    simpa [Nat.add_comm] using congrArg (fun z => z+m) ih

lemma card_keys {r k : ℕ} (s : Fin k → Bool) : Fintype.card (Key r k s) =
    r.choose 2+4*r*k+6*k.choose 2+k+(univ.filter (fun i => s i=false)).card := by
  classical
  have own : Fintype.card (Own s) = k+(univ.filter (fun i => s i=false)).card := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have val (i : Fin k) : (if s i then 1 else 2 : ℕ)=1+(if s i=false then 1 else 0) := by cases s i <;> decide
    simp_rw [val]; simp [sum_add_distrib]
  simp only [Key,Link,Same,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,card_pair,own]
  ring

end SeatingUnitPlanes
end

section

open Finset SeatingPlacement SeatingRods SeatingCanonicalPlanes SeatingUnitPlanes

namespace SeatingUnitFootprints

abbrev Width (k : ℕ) : Fin k → ℕ := fun _ => 1
abbrev Vertex (r k : ℕ) := Index (Fin r) (Fin k) (Width k)

variable {r k : ℕ}
def atLayer (s : Fin k → Bool) (b : Bool) (i : Vertex r k) :=
  if b then imagePt (Fin r) (Width k) s i else domain (Fin r) (Width k) i

def foot (b : Bool) : Seat r k → ℤ → Prop
  | .inl _,z => z=0
  | .inr (_,e),z => e=b ∧ 0≤z ∧ z≤1

private lemma int2 (t : Fin 2) : (0:ℤ)≤t.val ∧ (t.val:ℤ)≤1 := by
  have low := t.isLt; omega

lemma covers (s : Fin k → Bool) (b : Bool) (i : Vertex r k) :
    foot b (atLayer s b i).coordinate (atLayer s b i).offset := by
  rcases i with i|⟨i,t⟩
  · cases b <;> rfl
  · have e := int2 t
    cases b <;> cases h : s i <;> simp [atLayer,domain,imagePt,foot,Width,h] <;> omega

lemma realizes (s : Fin k → Bool) (b : Bool) (x : Seat r k) (z : ℤ) (h : foot b x z) :
    ∃ i : Vertex r k,atLayer s b i=⟨x,z⟩ := by
  rcases x with i|⟨i,e⟩
  · change z=0 at h; subst z; exact ⟨.inl i,by cases b <;> rfl⟩
  · obtain ⟨rfl,lo,hi⟩ := h
    have t : z.toNat<2 := by omega
    have u : (1-z).toNat<2 := by omega
    cases e
    · exact ⟨.inr ⟨i,⟨z.toNat,t⟩⟩,by simp [atLayer,domain,Int.toNat_of_nonneg lo]⟩
    · by_cases pos : s i=true
      · exact ⟨.inr ⟨i,⟨z.toNat,t⟩⟩,by simp [atLayer,imagePt,pos,Int.toNat_of_nonneg lo]⟩
      · refine ⟨.inr ⟨i,⟨(1-z).toNat,u⟩⟩,?_⟩
        simp [atLayer,imagePt,pos,Width,Int.toNat_of_nonneg (by omega : 0≤1-z)]

lemma ordered_layer (s : Fin k → Bool) (b : Bool) {x y : Seat r k} {u v : ℤ}
    (lt : number x<number y) (hx : foot b x u) (hy : foot b y v) :
    ∃ a : Key r k s,encode s a=(x,y,u-v) := by
  rcases x with i|⟨i,e⟩ <;> rcases y with j|⟨j,f⟩
  · refine ⟨.inl (.inl ⟨(i,j),lt⟩),?_⟩
    change u=0 at hx; change v=0 at hy; simp [encode,hx,hy]
  · change u=0 at hx
    obtain ⟨eq,lo,hi⟩ := hy
    refine ⟨.inl (.inr (i,j,f,⟨v.toNat,by omega⟩)),?_⟩
    simp [encode,hx,Int.toNat_of_nonneg lo]
  · have z := j.isLt; change r+2*i.val+e.toNat<j.val at lt; omega
  · obtain ⟨rfl,ulo,uhi⟩ := hx; obtain ⟨rfl,vlo,vhi⟩ := hy
    change r+2*i.val+f.toNat<r+2*j.val+f.toNat at lt
    have ij : i<j := by change i.val<j.val; omega
    let t : Fin 3 := ⟨(u-v+1).toNat,by omega⟩
    refine ⟨.inr (.inl (⟨(i,j),ij⟩,f,t)),?_⟩
    simp [encode,t,Int.toNat_of_nonneg (by omega : 0≤u-v+1)]

lemma canonical_layer (s : Fin k → Bool) (b : Bool) {x y : Seat r k} {u v : ℤ}
    (ne : x≠y) (hx : foot b x u) (hy : foot b y v) :
    ∃ a : Key r k s,encode s a=@canon _ (seatOrder r k) x y (u-v) := by
  have diff : number x≠number y := fun eq => ne (number_inj eq)
  rcases lt_or_gt_of_ne diff with h|h
  · have eq : @canon _ (seatOrder r k) x y (u-v)=(x,y,u-v) := by
      change (if number x≤number y then (x,y,u-v) else (y,x,-(u-v)))=_
      rw [if_pos h.le]
    rw [eq]; exact ordered_layer s b h hx hy
  · have eq : @canon _ (seatOrder r k) x y (u-v)=(y,x,v-u) := by
      change (if number x≤number y then (x,y,u-v) else (y,x,-(u-v)))=_
      rw [if_neg (not_le.mpr h)]; congr 2 <;> abel
    rw [eq]; exact ordered_layer s b h hy hx

end SeatingUnitFootprints
end

section

open Finset SeatingPlacement SeatingRods SeatingCanonicalPlanes SeatingUnitPlanes SeatingUnitFootprints
open SeatingAffineGraph SeatingRationalProfiles SeatingDenominatorJets SeatingLeadingTerm
open scoped Classical

namespace SeatingUnitArrangement

variable {r k : ℕ}

noncomputable abbrev unitPattern (r : ℕ) (s : Fin k → Bool) := pattern (Fin r) (Width k) s
noncomputable def constraints (r : ℕ) (s : Fin k → Bool) : Finset (Plane (Seat r k)) :=
  let P := unitPattern r s
  @planes _ _ (seatOrder r k) (source P) (target P) (offset P) univ

lemma ordered_canon {x y : Seat r k} (h : number x<number y) (a : ℤ) :
    @canon _ (seatOrder r k) x y a=(x,y,a) := by
  change (if number x≤number y then (x,y,a) else (y,x,-a))=_; rw [if_pos h.le]

lemma mem_constraints (s : Fin k → Bool) (h : Plane (Seat r k)) : h∈constraints r s ↔
    ∃ e : Event (unitPattern r s),source (unitPattern r s) e≠target (unitPattern r s) e ∧
      @canon _ (seatOrder r k) (source (unitPattern r s) e) (target (unitPattern r s) e) (offset (unitPattern r s) e)=h := by
  unfold constraints
  rw [@mem_planes _ _ (seatOrder r k)]
  simp

lemma raw_member (s : Fin k → Bool) (e : Event (unitPattern r s))
    (ne : source (unitPattern r s) e≠target (unitPattern r s) e) :
    @canon _ (seatOrder r k) (source (unitPattern r s) e) (target (unitPattern r s) e)
      (offset (unitPattern r s) e) ∈ constraints r s :=
  (mem_constraints s _).mpr ⟨e,ne,rfl⟩

lemma same_layer_member (s : Fin k → Bool) (b : Bool) {x y : Seat r k} {u v : ℤ}
    (lt : number x<number y) (hx : foot b x u) (hy : foot b y v) : (x,y,u-v) ∈ constraints r s := by
  obtain ⟨i,hi⟩ := realizes s b x u hx
  obtain ⟨j,hj⟩ := realizes s b y v hy
  have ne : x≠y := fun e => lt.ne (congrArg number e)
  have diff : (atLayer s b i).coordinate≠(atLayer s b j).coordinate := by simpa only [hi,hj] using ne
  have ij : i≠j := fun e => diff (congrArg (fun t : Vertex r k => (atLayer s b t).coordinate) e)
  have raw : @canon _ (seatOrder r k) (atLayer s b i).coordinate (atLayer s b j).coordinate
      ((atLayer s b i).offset-(atLayer s b j).offset)∈constraints r s := by
    cases b
    · exact raw_member s (.inl (.inl ⟨(i,j),ij⟩)) diff
    · exact raw_member s (.inl (.inr ⟨(i,j),ij⟩)) diff
  simpa only [hi,hj,ordered_canon lt] using raw

private lemma self_order (i : Fin k) : @number r k (.inr (i,false))<@number r k (.inr (i,true)) := by
  simp [number,Bool.toNat]

lemma own_member (s : Fin k → Bool) (i : Fin k) (t : Fin 2) :
    (Sum.inr (i,false),Sum.inr (i,true), (if s i then (0:ℤ) else 2*(t.val:ℤ)-1))∈constraints r s := by
  let idx : Vertex r k := .inr ⟨i,t⟩
  have moving : idx∈(unitPattern r s).moving := by simp [idx,unitPattern,pattern]
  let e : Event (unitPattern r s) := .inr ⟨idx,moving⟩
  have ne : source (unitPattern r s) e≠target (unitPattern r s) e := by
    change (Sum.inr (i,false) : Seat r k)≠Sum.inr (i,true); simp
  have h := raw_member s e ne
  change @canon _ (seatOrder r k) (.inr (i,false)) (.inr (i,true))
    ((t.val:ℤ)-(if s i then (t.val:ℤ) else 1-t.val))∈constraints r s at h
  rw [ordered_canon (self_order (r:=r) i)] at h
  have eq : ((t.val:ℤ)-(if s i then (t.val:ℤ) else 1-t.val))=(if s i then 0 else 2*(t.val:ℤ)-1) := by
    cases s i <;> simp <;> ring
  rwa [eq] at h

lemma all_keys (s : Fin k → Bool) (a : Key r k s) : encode s a∈constraints r s := by
  have h := increasing s a
  rcases a with (p|⟨i,j,b,t⟩)|(⟨p,b,t⟩|⟨i,t⟩)
  · simpa [encode] using same_layer_member s false (x:=.inl p.val.1) (y:=.inl p.val.2) (u:=0) (v:=0) h rfl rfl
  · have inR : foot b (Sum.inr (j,b) : Seat r k) (t.val:ℤ) := ⟨rfl,by positivity,by have := t.isLt; omega⟩
    simpa [encode] using same_layer_member s b (x:=.inl i) (y:=.inr (j,b)) (u:=0) h rfl inR
  · have one (u v : ℤ) (u0 : 0≤u) (u1 : u≤1) (v0 : 0≤v) (v1 : v≤1) :=
      same_layer_member s b (x:=.inr (p.val.1,b)) (y:=.inr (p.val.2,b)) h ⟨rfl,u0,u1⟩ ⟨rfl,v0,v1⟩
    fin_cases t
    · norm_num [encode] at *; exact_mod_cast one 0 1 (by decide) (by decide) (by decide) (by decide)
    · simpa [encode] using one 0 0 (by decide) (by decide) (by decide) (by decide)
    · simpa [encode] using one 1 0 (by decide) (by decide) (by decide) (by decide)
  · have sz := t.isLt
    have hi : t.val<2 := by split at sz <;> omega
    exact own_member s i ⟨t.val,hi⟩

lemma every_raw (s : Fin k → Bool) (e : Event (unitPattern r s))
    (ne : source (unitPattern r s) e≠target (unitPattern r s) e) :
    ∃ a : Key r k s, encode s a=@canon _ (seatOrder r k) (source (unitPattern r s) e) (target (unitPattern r s) e)
      (offset (unitPattern r s) e) := by
  rcases e with (ij|ij)|⟨i,hi⟩
  · exact canonical_layer s false ne (covers s false ij.val.1) (covers s false ij.val.2)
  · exact canonical_layer s true ne (covers s true ij.val.1) (covers s true ij.val.2)
  · rcases i with f|⟨i,t⟩
    · simp [unitPattern,pattern] at hi
    · change ∃ a,encode s a=@canon _ (seatOrder r k) (.inr (i,false)) (.inr (i,true))
        ((t.val:ℤ)-(if s i then (t.val:ℤ) else 1-(t.val:ℤ)))
      rw [ordered_canon (self_order (r:=r) i)]
      by_cases pos : s i=true
      · exact ⟨.inr (.inr ⟨i,⟨0,by simp [pos]⟩⟩),by simp [encode,pos]⟩
      · exact ⟨.inr (.inr ⟨i,⟨t.val,by simpa [pos,Width] using t.isLt⟩⟩),by simp [encode,pos]; ring⟩

theorem constraints_eq (s : Fin k → Bool) : constraints r s=univ.image (encode (r:=r) s) := by
  ext h; constructor
  · intro m
    obtain ⟨e,he,rfl⟩ := (mem_constraints s h).mp m
    obtain ⟨a,eq⟩ := every_raw s e he
    exact mem_image.mpr ⟨a,mem_univ _,eq⟩
  · rintro h; obtain ⟨a,_,rfl⟩ := mem_image.mp h; exact all_keys s a

theorem constraints_card (s : Fin k → Bool) : (constraints r s).card=
    r.choose 2+4*r*k+6*k.choose 2+k+(univ.filter (fun i => s i=false)).card := by
  rw [constraints_eq,card_image_of_injective _ (injective s),card_univ,card_keys]

end SeatingUnitArrangement
end

section

open Finset SeatingPlacement SeatingCanonicalPlanes SeatingAffineGraph SeatingRationalProfiles
open SeatingRods SeatingLeadingTerm SeatingUnitPlanes SeatingUnitFootprints SeatingUnitArrangement SeatingDenominatorJets
open scoped Classical

namespace SeatingFirstJet

lemma normalized_one {V E : Type*} [Fintype V] [LinearOrder V] (s t : E → V) (a : E → ℤ)
    (T : Finset E) (properP : ∀ e∈T,s e≠t e ∨ a e≠0) :
    normalized (characteristic s t a T) (Fintype.card V) 1 = -((planes s t a T).card:ℝ) := by
  classical
  by_cases pos : 0<Fintype.card V
  · rw [normalized,if_pos (show 1≤Fintype.card V by omega),polynomial_eq s t a T properP,codim_one _ (sorted s t a T) pos]
    norm_num
  · have empty : planes s t a T=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro h _; exact pos (Fintype.card_pos_iff.mpr ⟨left h⟩)
    simp [normalized,show ¬1≤Fintype.card V by omega,empty]

lemma pattern_one {D V : Type*} [Fintype D] [Fintype V] [LinearOrder V] (P : Pattern D V)
    (good : ∀ e,source P e≠target P e ∨ offset P e≠0) :
    jet P 1=first (Fintype.card D)-(planes (source P) (target P) (offset P) univ).card := by
  classical
  let a := normalized (polynomial P) (Fintype.card V)
  have az : a 0=1 := by
    have leading := pattern_leading P good
    rw [jet,divided_zero] at leading
    exact leading
  have ao : a 1= -((planes (source P) (target P) (offset P) univ).card:ℝ) :=
    normalized_one _ _ _ _ (fun e _ => good e)
  have term := (three a (Fintype.card D)).2.1
  change SeatingProfileSeries.divided a (Fintype.card D) 1 = _
  rw [term,az,ao]; ring

lemma choose_two (m : ℕ) : (m.choose 2:ℝ)=(m:ℝ)*((m:ℝ)-1)/2 := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,Nat.cast_succ,ih]; ring

noncomputable def negative {k : ℕ} (s : Fin k → Bool) : ℕ := (univ.filter fun i => s i=false).card

set_option maxHeartbeats 1200000 in
theorem unit_jet (r k : ℕ) (s : Fin k → Bool) : jet (unitPattern r s) 1 =
    -2*(r:ℝ)*k-(k:ℝ)^2+k-negative s := by
  let P := unitPattern r s
  have eq := @pattern_one (Vertex r k) (Seat r k) _ _ (seatOrder r k) P (proper (Width k) s)
  have same (T : Finset (Event P)) (mem : ∀ e,e∈T) :
      @planes _ _ (seatOrder r k) (source P) (target P) (offset P) T=constraints r s := by
    ext z; rw [@mem_planes _ _ (seatOrder r k),mem_constraints]
    exact ⟨fun ⟨e,_,ne,ev⟩ => ⟨e,ne,ev⟩,fun ⟨e,ne,ev⟩ => ⟨e,mem e,ne,ev⟩⟩
  rw [same] at eq
  case mem => simp only [mem_univ,implies_true]
  have sz : Fintype.card (Vertex r k)=r+2*k := by
    rw [index_card]; simp [Width]; omega
  rw [eq,sz,constraints_card]
  unfold first negative
  push_cast
  rw [choose_two,choose_two]; ring

def flip (k : ℕ) : (Fin k → Bool) ≃ (Fin k → Bool) where
  toFun s i := !(s i)
  invFun s i := !(s i)
  left_inv s := funext fun i => Bool.not_not (s i)
  right_inv s := funext fun i => Bool.not_not (s i)

lemma complement (k : ℕ) (s : Fin k → Bool) : negative s+negative (flip k s)=k := by
  unfold negative
  have eq : (univ.filter fun i => flip k s i=false) = univ.filter (fun i => ¬s i=false) := by
    ext i; simp only [mem_filter,mem_univ,true_and]; change (!(s i))=false ↔ ¬s i=false
    cases s i <;> decide
  rw [eq,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]

theorem total_negative (k : ℕ) : 2*(∑ s : Fin k→Bool, (negative s:ℝ))=(2:ℝ)^k*k := by
  have flipEq : (∑ s : Fin k→Bool,(negative s:ℝ))=∑ s : Fin k→Bool,(negative (flip k s):ℝ) := by
    symm; apply Fintype.sum_equiv (flip k); intro s; rfl
  calc
    _ = (∑ s : Fin k→Bool,(negative s:ℝ))+(∑ s : Fin k→Bool,(negative (flip k s):ℝ)) := by rw [←flipEq]; ring
    _ = ∑ _ : Fin k→Bool,(k:ℝ) := by
      rw [←sum_add_distrib]; apply sum_congr rfl; intro s _; exact_mod_cast complement k s
    _ = _ := by simp

end SeatingFirstJet
end

section

open Finset SeatingFactorialRectangle SeatingLeadingTerm

namespace SeatingPoisson

lemma choose_shift (z : ℝ) (i n : ℕ) : term z (n+i)*((n+i).choose i:ℝ)=term z i*term z n := by
  have fac : (((n+i).choose i:ℕ):ℝ)*n.factorial*i.factorial = (n+i).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n i
  unfold term
  rw [pow_add]
  field_simp
  linear_combination z^n*z^i*fac

lemma choose_summable (z : ℝ) (i : ℕ) : Summable (fun n : ℕ => term z n*(n.choose i:ℝ)) := by
  apply (summable_nat_add_iff i).mp
  simpa only [choose_shift] using (term_summable z).mul_left (term z i)

/-- The exponential generating function of a binomial-basis monomial, including negative
arguments. This evaluates all signed Poisson moments used in the coefficient calculations. -/
theorem choose_sum (z : ℝ) (i : ℕ) : (∑' n : ℕ,term z n*(n.choose i:ℝ)) = term z i * Real.exp z := by
  have part := (choose_summable z i).sum_add_tsum_nat_add i
  have low : (∑ n∈range i,term z n*(n.choose i:ℝ))=0 := by
    apply sum_eq_zero; intro n hn; simp [Nat.choose_eq_zero_of_lt (mem_range.mp hn)]
  rw [←part,low,zero_add]
  simp_rw [choose_shift,tsum_mul_left,exp_series]

/-- Exponential transform of a finite polynomial given directly in the binomial basis. -/
theorem finite_sum (z : ℝ) (I : Finset ℕ) (b : ℕ → ℝ) :
    (∑' n : ℕ,term z n*(∑ i∈I,b i*(n.choose i:ℝ))) =
      (∑ i∈I,b i*term z i)*Real.exp z := by
  have eq (n : ℕ) : term z n*(∑ i∈I,b i*(n.choose i:ℝ)) = ∑ i∈I,b i*(term z n*(n.choose i:ℝ)) := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  simp_rw [eq]
  rw [Summable.tsum_finsetSum (fun i (_ : i∈I) => (choose_summable z i).mul_left (b i))]
  simp_rw [tsum_mul_left,choose_sum,Finset.sum_mul,mul_assoc]

lemma shifted_choose (c d : ℕ) : ((c+d-1).choose d:ℝ) =
    ∑ j∈range (d+1), ((d-1).choose (d-j):ℝ)*(c.choose j:ℝ) := by
  cases d with
  | zero => simp
  | succ d =>
    rw [show c+(d+1)-1=c+d by omega,Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Nat.cast_sum]
    apply sum_congr rfl; intro j _; simp [mul_comm]

/-- Transform of the number of width lists at any prescribed excess. -/
theorem excess_moment (z : ℝ) (d : ℕ) :
    (∑' c : ℕ,term z c*((c+d-1).choose d:ℝ)) =
      (∑ j∈range (d+1),((d-1).choose (d-j):ℝ)*term z j)*Real.exp z := by
  simp_rw [shifted_choose]; exact finite_sum z _ _

end SeatingPoisson
end

section

open Finset SeatingRods SeatingTagged SeatingPlacement SeatingWidthCounts SeatingLayerAverage SeatingLayerEstimates
open SeatingUnitFootprints SeatingUnitArrangement SeatingFirstJet SeatingLeadingTerm SeatingFactorialRectangle SeatingPoisson
open scoped Classical

namespace SeatingFirstLayer

lemma unit_widths (k : ℕ) : allowed (Fin k) k={Width k} := by
  classical
  have h : (allowed (Fin k) k).card=1 := by simp [widths k k le_rfl]
  obtain ⟨v,eq⟩ := Finset.card_eq_one.mp h
  have w : Width k∈allowed (Fin k) k := (allowed_iff _).mpr ⟨fun _ => Nat.zero_lt_one,by simp [Width]⟩
  rw [eq,mem_singleton] at w
  rw [eq,w]

/-- Averaging over the orientations of unit runs costs half a forbidden diagonal per run. -/
lemma unit_layer (r k : ℕ) : coeff r k k 1 = weight r k * (-2*(r:ℝ)*k-(k:ℝ)^2+k/2) := by
  let v : ℝ := -2*(r:ℝ)*k-(k:ℝ)^2+k
  have one (s : Fin k → Bool) : atom r k k (Width k,s) 1=v-negative s := by
    simpa only [atom,SeatingShiftedJets.shifted,Nat.sub_self,Nat.zero_le,if_true,Nat.sub_zero,v,unitPattern] using unit_jet r k s
  unfold coeff avg family
  rw [unit_widths,sum_product,sum_singleton]
  simp_rw [one,Finset.sum_sub_distrib]
  have neg := total_negative k
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,nsmul_eq_mul]
  unfold weight
  have eq : (2:ℝ)^k*v-(∑ s : Fin k → Bool,(negative s:ℝ))=2^k*(-2*(r:ℝ)*k-(k:ℝ)^2+k/2) := by
    dsimp [v]; linarith only [neg]
  rw [eq]; ring

noncomputable def ordinary (k r : ℕ) := (-1:ℝ)^(k+r)*coeff r k k 1

lemma ordinary_row (k r : ℕ) : ordinary k r = term (-2) k*term (-1) r*(-2*(r:ℝ)*k-(k:ℝ)^2+k/2) := by
  unfold ordinary
  rw [unit_layer]
  unfold weight term; rw [pow_add,show (-2:ℝ)=(-1)*2 by norm_num,mul_pow]; ring

lemma linear_sum (z b c : ℝ) : (∑' n : ℕ,term z n*(b*n+c))=(b*z+c)*Real.exp z := by
  have m : Summable (fun n : ℕ => term z n*(n:ℝ)) := by simpa using choose_summable z 1
  have h : (∑' n : ℕ,term z n*(n:ℝ))=z*Real.exp z := by simpa [term] using choose_sum z 1
  have eq (n : ℕ) : term z n*(b*n+c)=b*(term z n*(n:ℝ))+c*term z n := by ring
  simp_rw [eq]
  rw [Summable.tsum_add (m.mul_left b) ((term_summable z).mul_left c),tsum_mul_left,tsum_mul_left,h,exp_series]; ring

lemma ordinary_inner (k : ℕ) : (∑' r : ℕ,ordinary k r)=Real.exp (-1)*
    (term (-2) k*((3/2:ℝ)*k-2*(k.choose 2:ℝ))) := by
  have form (r : ℕ) : ordinary k r=term (-2) k*(term (-1) r*((-2*(k:ℝ))*r+(-(k:ℝ)^2+k/2))) := by
    rw [ordinary_row]; ring
  simp_rw [form,tsum_mul_left,linear_sum]
  rw [choose_two]; ring

lemma two_moments (z : ℝ) : Summable (fun k : ℕ => term z k*((3/2:ℝ)*k-2*(k.choose 2:ℝ))) ∧
    (∑' k : ℕ,term z k*((3/2:ℝ)*k-2*(k.choose 2:ℝ)))=((3/2:ℝ)*z-z^2)*Real.exp z := by
  have m : Summable (fun n : ℕ => term z n*(n:ℝ)) := by simpa using choose_summable z 1
  have h : (∑' n : ℕ,term z n*(n:ℝ))=z*Real.exp z := by simpa [term] using choose_sum z 1
  have eq (k : ℕ) : term z k*((3/2:ℝ)*k-2*(k.choose 2:ℝ))=(3/2:ℝ)*(term z k*(k:ℝ))-2*(term z k*(k.choose 2:ℝ)) := by ring
  simp_rw [eq]
  have f := m.mul_left (3/2:ℝ)
  have g := (choose_summable z 2).mul_left 2
  refine ⟨f.sub g,?_⟩
  rw [Summable.tsum_sub f g,tsum_mul_left,tsum_mul_left,h,choose_sum]
  norm_num [term,Nat.factorial]; ring

theorem ordinary_total : Real.exp 3*total ordinary= -7 := by
  unfold total; simp_rw [ordinary_inner]; rw [tsum_mul_left,(two_moments (-2)).2]
  have e : Real.exp 3*(Real.exp (-1)*Real.exp (-2))=1 := by rw [←Real.exp_add,←Real.exp_add]; norm_num
  linear_combination (-7)*e

end SeatingFirstLayer
end

section

open Finset SeatingPoisson SeatingLeadingTerm SeatingFactorialRectangle SeatingLayerEstimates

namespace SeatingDefectTerms

/-- In the coefficient of n^(-d), take just the profiles with excess exactly d. For these
profiles no subleading placement or falling-factorial terms enter. -/
noncomputable def pure (d : ℕ) := Real.exp 3 *
  ∑' c : ℕ, ∑' r : ℕ, (-1:ℝ)^(c+d+r) * coeff r (c+d) c d

lemma pure_row (c d r : ℕ) : (-1:ℝ)^(c+d+r)*coeff r (c+d) c d =
    (-1:ℝ)^d * (term (-2) c * ((c+d-1).choose d:ℝ)) * term (-1) r := by
  have h := first_layer r (c+d) c (Nat.le_add_right ..)
  rw [Nat.add_sub_cancel_left] at h
  rw [h,show (-2:ℝ)=(-1)*2 by norm_num]
  unfold term; rw [mul_pow,pow_add,pow_add]; ring

theorem pure_formula (d : ℕ) : pure d = (-1:ℝ)^d*
    ∑ j∈range (d+1), ((d-1).choose (d-j):ℝ)*term (-2) j := by
  unfold pure
  simp_rw [pure_row,tsum_mul_left,exp_series,tsum_mul_right,tsum_mul_left,excess_moment]
  have ex : Real.exp 3*(Real.exp (-2)*Real.exp (-1))=1 := by rw [←Real.exp_add,←Real.exp_add]; norm_num
  linear_combination ((-1:ℝ)^d*(∑ j∈range (d+1),((d-1).choose (d-j):ℝ)*term (-2) j))*ex

theorem first_four : pure 0 = 1 ∧ pure 1 = 2 ∧ pure 2 = 0 ∧ pure 3 = -(2/3) := by
  simp_rw [pure_formula]
  norm_num [term,Finset.sum_range_succ,Nat.choose, Nat.factorial]

end SeatingDefectTerms
end

section

open Finset SeatingDegreeJets SeatingLayerEstimates SeatingFirstLayer SeatingDefectTerms SeatingLeadingTerm
open SeatingFactorialRectangle SeatingPoisson

namespace SeatingFirstCorrection

noncomputable def long : ℕ → ℕ → ℝ
  | 0,_ => 0
  | k+1,r => (-1:ℝ)^(k+1+r)*coeff r (k+1) k 1

lemma split_row (k r : ℕ) : rowCoeff k r 1=ordinary k r+long k r := by
  cases k with
  | zero => simp [rowCoeff,ordinary,long]
  | succ k =>
    have rest : ∑ c∈range k,coeff r (k+1) c 1=0 := by
      apply sum_eq_zero; intro c hc
      have lt:=mem_range.mp hc
      exact layer_vanish r (k+1) c 1 (by omega)
    simp only [rowCoeff,ordinary,long,sum_range_succ,rest,zero_add]
    ring

lemma long_succ (k r : ℕ) : long (k+1) r=(-1:ℝ)*(term (-2) k*(k:ℝ))*term (-1) r := by
  simpa [long] using pure_row k 1 r

lemma long_row_summable (k : ℕ) : Summable (long k) := by
  cases k with
  | zero => exact summable_zero
  | succ k => simpa only [funext (long_succ k)] using (term_summable (-1)).mul_left ((-1:ℝ)*(term (-2) k*(k:ℝ)))

lemma ordinary_row_summable (k : ℕ) : Summable (ordinary k) := by
  have whole : Summable (fun r => rowCoeff k r 1) :=
    ((term_summable (base 1)).mul_left ((16:ℝ)^1*term (base 1) k)).of_norm_bounded
      (fun r => by rw [Real.norm_eq_abs]; exact SeatingDegreeJets.coefficient k r 1)
  apply (whole.sub (long_row_summable k)).congr
  intro r; simp [split_row]

lemma long_inner (k : ℕ) : (∑' r : ℕ,long (k+1) r)=((-1:ℝ)*(term (-2) k*(k:ℝ)))*Real.exp (-1) := by
  simp_rw [long_succ,tsum_mul_left,exp_series]

lemma long_cols : Summable (fun k => ∑' r : ℕ,long k r) := by
  apply (summable_nat_add_iff 1).mp
  simp_rw [long_inner]
  have t : Summable (fun k : ℕ => term (-2) k*(k:ℝ)) := by simpa using choose_summable (-2) 1
  exact (t.mul_left (-1)).mul_right _

lemma long_total : Real.exp 3*total long=2 := by
  have part := long_cols.sum_add_tsum_nat_add 1
  change (∑ k∈range 1,∑' r : ℕ,long k r)+(∑' k : ℕ,∑' r : ℕ,long (k+1) r)=total long at part
  simp only [sum_range_one,long,tsum_zero,zero_add] at part
  have result := first_four.2.1
  unfold SeatingDefectTerms.pure at result
  rw [←part]
  exact result

/-- The leading correction to the genuine normalized catalogue probability. The two
contributions are −7 from isolated marked edges and +2 from a single two-edge run. -/
theorem first : SeatingAllOrders.coefficient 1= -5 := by
  have ordinary_cols : Summable (fun k => ∑' r : ℕ,ordinary k r) := by
    simp_rw [ordinary_inner]; exact (two_moments (-2)).1.mul_left _
  have eq : total (fun k r => rowCoeff k r 1)=total ordinary+total long := by
    unfold total
    simp_rw [split_row,fun k => Summable.tsum_add (ordinary_row_summable k) (long_row_summable k)]
    exact Summable.tsum_add ordinary_cols long_cols
  unfold SeatingAllOrders.coefficient SeatingRectangleJets.coefficient
  rw [eq,mul_add,ordinary_total,long_total]; norm_num

end SeatingFirstCorrection
end

section

open Finset Filter OMA.S_oeis_a393831
open scoped Topology

namespace SeatingTwoTerms

/-- The first correction is expressed directly in terms of the count in the official
catalogue. The prior desk result for this coefficient is note 462170. -/
theorem probability : Tendsto (fun n : ℕ => (n:ℝ)*(Real.exp 3*((count n:ℝ)/n.factorial)-
    (1-5/(n:ℝ)))) atTop (𝓝 0) := by
  have h := SeatingAllOrders.normalized 1
  apply h.congr
  intro n
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,Nat.reduceAdd,
    SeatingLeadingTerm.leading,SeatingFirstCorrection.first,pow_zero,pow_one,div_one,zero_add]; ring

end SeatingTwoTerms
end

section

open Finset SeatingAffineGraph
open scoped Classical

namespace SeatingRankSupport

variable {V E : Type*} [Fintype V] [Fintype E]

noncomputable def touched (s t : E → V) : Finset V := univ.image s ∪ univ.image t

omit [Fintype V] in
private lemma companion (s t : E → V) (ne : ∀ e,s e≠t e) {x : V} (hx : x∈touched s t) :
    ∃ y : V,y≠x ∧ cls s t y=cls s t x := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨e,_,rfl⟩ := mem_image.mp h; exact ⟨t e,(ne e).symm,(same_component s t e).symm⟩
  · obtain ⟨e,_,rfl⟩ := mem_image.mp h; exact ⟨s e,ne e,same_component s t e⟩

/-- A difference graph of rank h without self-loops involves at most 2h coordinates.
This is uniform over parallel edges and does not require acyclicity. -/
theorem touched_bound (s t : E → V) (ne : ∀ e,s e≠t e) :
    (touched s t).card ≤ 2*(Fintype.card V-Nat.card (Component s t)) := by
  classical
  let C := Component s t
  let : Fintype C := Fintype.ofFinite C
  let all (z : C) := univ.filter (fun x : V => cls s t x=z)
  let used (z : C) := (touched s t).filter (fun x => cls s t x=z)
  have each (z : C) : (used z).card+2 ≤ 2*(all z).card := by
    obtain ⟨v,eq⟩ := Quot.exists_rep z
    have one : v∈all z := mem_filter.mpr ⟨mem_univ _,eq⟩
    rcases (used z).eq_empty_or_nonempty with empty|⟨x,hx⟩
    · have pos := card_pos.mpr ⟨v,one⟩; simp only [empty,card_empty,zero_add]; omega
    · have xA : x∈all z := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
      obtain ⟨y,diff,eqy⟩ := companion s t ne ((mem_filter.mp hx).1)
      have yA : y∈all z := mem_filter.mpr ⟨mem_univ _,eqy.trans (mem_filter.mp hx).2⟩
      have pair := one_lt_card.mpr ⟨y,yA,x,xA,diff⟩
      have sub : used z⊆all z := fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
      have lim := card_le_card sub; omega
  have e1 := card_eq_sum_card_fiberwise (s:=touched s t) (t:=(univ : Finset C)) (f:=cls s t) (fun _ _ => mem_univ _)
  have e2 := card_eq_sum_card_fiberwise (s:=(univ : Finset V)) (t:=(univ : Finset C)) (f:=cls s t) (fun _ _ => mem_univ _)
  have lim := sum_le_sum (s:=(univ : Finset C)) (fun z _ => each z)
  change (touched s t).card=∑ z : C,(used z).card at e1
  change (univ : Finset V).card=∑ z : C,(all z).card at e2
  rw [sum_add_distrib,←e1,←mul_sum,←e2] at lim
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at lim
  change (touched s t).card≤2*(Fintype.card V-Nat.card C)
  rw [Nat.card_eq_fintype_card]; omega

/-- A consistent subsystem of a proper arrangement has no active self-loops. -/
theorem consistent_bound (s t : E → V) (a : E → ℤ) (properP : ∀ e,s e≠t e ∨ a e≠0)
    (base : Solution s t a) : (touched s t).card ≤ 2*(Fintype.card V-Nat.card (Component s t)) := by
  apply touched_bound
  intro e eq
  have b := base.property e
  rw [eq,sub_self] at b
  exact (properP e).resolve_left (not_not.mpr eq) b.symm

end SeatingRankSupport
end

section

open Finset Polynomial SeatingAffineGraph SeatingRationalProfiles SeatingRankSupport
open scoped Classical

namespace SeatingLocalSupports

variable {V E O : Type*} [Fintype V]

noncomputable def summand (s t : E → V) (a : E → ℤ) (Q : Finset E) (h : ℕ) : ℝ :=
  if h≤Fintype.card V ∧ Nonempty (Solution (subSrc s Q) (subSrc t Q) (subOff a Q)) ∧
      Nat.card (Component (subSrc s Q) (subSrc t Q))=Fintype.card V-h then (-1:ℝ)^Q.card else 0

/-- Expand the normalized numerator coefficient over the consistent edge subsets of rank h. -/
lemma sum_rank (s t : E → V) (a : E → ℤ) (T : Finset E) (h : ℕ) :
    normalized (characteristic s t a T) (Fintype.card V) h = ∑ Q∈T.powerset,summand s t a Q h := by
  classical
  by_cases low : h≤Fintype.card V
  · rw [normalized,if_pos low,characteristic,finsetSum_coeff,Int.cast_sum]
    apply sum_congr rfl; intro Q _
    by_cases ok : Nonempty (Solution (subSrc s Q) (subSrc t Q) (subOff a Q))
    · by_cases rank : Nat.card (Component (subSrc s Q) (subSrc t Q))=Fintype.card V-h
      · rw [if_pos ok,coeff_C_mul_X_pow]; simp [summand,low,ok,rank]
      · rw [if_pos ok,coeff_C_mul_X_pow]; simp [summand,low,ok,rank,Ne.symm rank]
    · simp [summand,ok]
  · simp [normalized,low,summand]

noncomputable def support (owner : V → Option O) (s t : E → V) (Q : Finset E) : Finset O :=
  (touched (subSrc s Q) (subSrc t Q)).biUnion (fun v => (owner v).toFinset)

lemma support_le (owner : V → Option O) (s t : E → V) (Q : Finset E) :
    (support owner s t Q).card≤(touched (subSrc s Q) (subSrc t Q)).card := by
  have small (v : V) : (owner v).toFinset.card≤1 := by cases owner v <;> simp
  simpa only [support,mul_one] using card_biUnion_le_card_mul (touched (subSrc s Q) (subSrc t Q))
    (fun v => (owner v).toFinset) 1 (fun v _ => small v)

theorem size_of_nonzero (owner : V → Option O) (s t : E → V) (a : E → ℤ) (Q : Finset E) (h : ℕ)
    (properP : ∀ e∈Q,s e≠t e ∨ a e≠0) (nz : summand s t a Q h≠0) : (support owner s t Q).card≤2*h := by
  unfold summand at nz
  split at nz
  · rename_i cond
    obtain ⟨low,⟨base⟩,rank⟩ := cond
    have lim := consistent_bound (subSrc s Q) (subSrc t Q) (subOff a Q) (fun e => properP e.val e.property) base
    rw [rank, Nat.sub_sub_self low] at lim
    exact (support_le owner s t Q).trans lim
  · contradiction

noncomputable def gated (owner : V → Option O) (s t : E → V) (T : Finset E) (U : Finset O) :=
  T.filter (fun e => (owner (s e)).toFinset⊆U ∧ (owner (t e)).toFinset⊆U)

omit [Fintype V] in
lemma support_subset (owner : V → Option O) (s t : E → V) (Q : Finset E) (U : Finset O) :
    support owner s t Q⊆U ↔ ∀ e∈Q,(owner (s e)).toFinset⊆U ∧ (owner (t e)).toFinset⊆U := by
  classical
  rw [support,biUnion_subset]
  simp only [touched,forall_mem_union,Finset.forall_mem_image,mem_univ,true_implies,subSrc,Subtype.forall]
  constructor
  · rintro ⟨a,b⟩ e he; exact ⟨a e he,b e he⟩
  · intro h; exact ⟨fun e he => (h e he).1,fun e he => (h e he).2⟩

lemma gated_powerset (owner : V → Option O) (s t : E → V) (T : Finset E) (U : Finset O) :
    (gated owner s t T U).powerset=T.powerset.filter (fun Q => support owner s t Q⊆U) := by
  classical
  ext Q; simp only [mem_powerset,mem_filter,support_subset,gated]
  constructor
  · intro sub; exact ⟨fun e he => (mem_filter.mp (sub he)).1,fun e he => (mem_filter.mp (sub he)).2⟩
  · rintro ⟨sub,allowed⟩ e he; exact mem_filter.mpr ⟨sub he,allowed e he⟩

noncomputable def exact (owner : V → Option O) (s t : E → V) (a : E → ℤ) (T : Finset E) (h : ℕ) (U : Finset O) : ℝ :=
  ∑ Q∈T.powerset, if support owner s t Q=U then summand s t a Q h else 0

/-- For every subset of the optional labels, the rank-h coefficient is the sum of terms
supported on at most 2h labels. This is the finite support principle for interpolation. -/
theorem local_expansion (owner : V → Option O) (s t : E → V) (a : E → ℤ) (T : Finset E) (U : Finset O) (h : ℕ)
    (properP : ∀ e∈T,s e≠t e ∨ a e≠0) :
    normalized (characteristic s t a (gated owner s t T U)) (Fintype.card V) h =
      ∑ Z∈U.powerset.filter (fun Z => Z.card≤2*h),exact owner s t a T h Z := by
  classical
  rw [sum_rank,gated_powerset,sum_filter]
  unfold exact; rw [sum_comm]
  apply sum_congr rfl; intro Q hQ
  by_cases nz : summand s t a Q h=0
  · simp [nz]
  · have bound := size_of_nonzero owner s t a Q h (fun e he => properP e ((mem_powerset.mp hQ) he)) nz
    by_cases sub : support owner s t Q⊆U <;> simp [sub,bound]

end SeatingLocalSupports
end

section

open Finset SeatingLocalSupports SeatingAffineGraph SeatingRationalProfiles
open scoped Classical

namespace SeatingSubsetDifferences

variable {O : Type*} [DecidableEq O]

noncomputable def difference (f : Finset O → ℝ) (U : Finset O) := ∑ X∈U.powerset,(-1:ℝ)^(U.card-X.card)*f X

private lemma complement_sum (S U : Finset O) (su : S⊆U) :
    (∑ X∈U.powerset,if S⊆X then (-1:ℝ)^(U.card-X.card) else 0)=if S=U then 1 else 0 := by
  classical
  rw [←sum_filter]
  have reindex : (∑ X∈U.powerset.filter (fun X => S⊆X),(-1:ℝ)^(U.card-X.card))=
      ∑ Y∈(U\S).powerset,(-1:ℝ)^Y.card := by
    apply sum_bij' (fun X _ => U\X) (fun Y _ => U\Y)
    · intro X hX
      exact mem_powerset.mpr (sdiff_subset_sdiff_right U (mem_filter.mp hX).2)
    · intro Y hY
      have sub := mem_powerset.mp hY
      apply mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,?_⟩
      intro x hx
      exact mem_sdiff.mpr ⟨su hx,fun hy => (mem_sdiff.mp (sub hy)).2 hx⟩
    · intro X hX; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hX).1)
    · intro Y hY; exact Finset.sdiff_sdiff_eq_self ((mem_powerset.mp hY).trans sdiff_subset)
    · intro X hX; rw [card_sdiff_of_subset (mem_powerset.mp (mem_filter.mp hX).1)]
  rw [reindex]
  have all := Finset.sum_powerset_neg_one_pow_card (x:=U\S)
  by_cases eq : S=U
  · subst S; simp
  · have ne : U\S≠∅ := fun e => eq (Finset.Subset.antisymm su (Finset.sdiff_eq_empty_iff_subset.mp e))
    rw [if_neg eq,if_neg ne] at *
    exact_mod_cast all

/-- Boolean-lattice inversion recovers the contribution with exactly the chosen support. -/
theorem invert (w : Finset O → ℝ) (U : Finset O) : difference (fun X => ∑ S∈X.powerset,w S) U=w U := by
  unfold difference
  have extend (X : Finset O) (hx : X∈U.powerset) : (∑ S∈X.powerset,w S) =
      ∑ S∈U.powerset, if S⊆X then w S else 0 := by
    rw [←sum_filter]
    apply sum_congr _ fun _ _ => rfl
    ext S; simp only [mem_powerset,mem_filter]; exact ⟨fun h => ⟨h.trans (mem_powerset.mp hx),h⟩,And.right⟩
  calc
    _ = ∑ X∈U.powerset, ∑ S∈U.powerset,(if S⊆X then (-1:ℝ)^(U.card-X.card) else 0)*w S := by
      apply sum_congr rfl; intro X hx; dsimp only; rw [extend X hx,mul_sum]
      apply sum_congr rfl; intro S _; split <;> simp_all
    _ = ∑ S∈U.powerset,(if S=U then (1:ℝ) else 0)*w S := by
      rw [sum_comm]; apply sum_congr rfl; intro S hS; rw [←sum_mul,complement_sum S U (mem_powerset.mp hS)]
    _ = _ := by simp [ite_mul]

variable {V E : Type*} [Fintype V]

/-- The finite differences of the normalized numerator vanish beyond 2h optional objects.
For each smaller support the same inversion calculates the coefficient from subprofiles. -/
theorem extract (owner : V → Option O) (s t : E → V) (a : E → ℤ) (T : Finset E) (h : ℕ)
    (properP : ∀ e∈T,s e≠t e ∨ a e≠0) (U : Finset O) :
    difference (fun X => normalized (characteristic s t a (gated owner s t T X)) (Fintype.card V) h) U=
      if U.card≤2*h then exact owner s t a T h U else 0 := by
  let w (Z : Finset O) := if Z.card≤2*h then exact owner s t a T h Z else 0
  have eq (X : Finset O) : normalized (characteristic s t a (gated owner s t T X)) (Fintype.card V) h =
      ∑ Z∈X.powerset,w Z := by rw [local_expansion owner s t a T X h properP,sum_filter]
  simp_rw [eq]
  exact invert w U

end SeatingSubsetDifferences
end

section

open Finset Polynomial Filter SeatingAffineGraph SeatingRationalProfiles
open scoped Classical

namespace SeatingIsolatedCoordinates

variable {V W E : Type*} [Fintype V] [Fintype W]

noncomputable def split (e : V ↪ W) (A : Type*) : (W → A) ≃ (V → A) × ({w : W // w∉Set.range e} → A) where
  toFun f := (fun v => f (e v),fun w => f w.val)
  invFun p w := if h : w∈Set.range e then p.1 h.choose else p.2 ⟨w,h⟩
  left_inv f := by
    funext w
    change (if h : w∈Set.range e then f (e h.choose) else f w)=f w
    split
    · rename_i h; exact congrArg f h.choose_spec
    · rfl
  right_inv := by
    rintro ⟨f,g⟩; apply Prod.ext
    · funext v; simp only [dif_pos (Set.mem_range_self v)]; congr; apply e.injective; exact (Set.mem_range_self v).choose_spec
    · funext w; simp only [dif_neg w.property]

noncomputable def avoidedEquiv (e : V ↪ W) (s t : E → V) (a : E → ℤ) (T : Finset E) {n : ℕ} [NeZero n] :
    ↥(avoided (n:=n) (e ∘ s) (e ∘ t) a T) ≃ ↥(avoided (n:=n) s t a T) × ({w : W // w∉Set.range e} → ZMod n) where
  toFun f := (⟨(split e (ZMod n) f.val).1,(mem_avoided ..).mpr ((mem_avoided (e ∘ s) (e ∘ t) a T f.val).mp f.property)⟩,
    (split e (ZMod n) f.val).2)
  invFun p := ⟨(split e (ZMod n)).symm (p.1.val,p.2),by
    apply (mem_avoided ..).mpr
    have inv := (split e (ZMod n)).apply_symm_apply (p.1.val,p.2)
    have eq (v : V) : ((split e (ZMod n)).symm (p.1.val,p.2)) (e v)=p.1.val v :=
      congrArg (fun z => z.1 v) inv
    intro i hi; simpa only [Function.comp_apply,eq] using (mem_avoided ..).mp p.1.property i hi⟩
  left_inv f := Subtype.ext ((split e (ZMod n)).symm_apply_apply _)
  right_inv p := by
    have inv := (split e (ZMod n)).apply_symm_apply (p.1.val,p.2)
    let A := (V → ZMod n) × ({w : W // w∉Set.range e} → ZMod n)
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun z : A => z.1) inv)
    · exact congrArg (fun z : A => z.2) inv

lemma complement_card (e : V ↪ W) : Fintype.card {w : W // w∉Set.range e}=Fintype.card W-Fintype.card V := by
  classical
  rw [Fintype.card_subtype_compl]
  rw [←Fintype.card_congr (Equiv.ofInjective e e.injective)]

/-- Unused coordinates factor off as powers of X, uniformly in all integral offsets. -/
theorem polynomial (e : V ↪ W) (s t : E → V) (a : E → ℤ) (T : Finset E) :
    characteristic (e ∘ s) (e ∘ t) a T = characteristic s t a T * X^(Fintype.card W-Fintype.card V) := by
  apply polynomial_ext_eventual
  filter_upwards [eventual_eval (e ∘ s) (e ∘ t) a T,eventual_eval s t a T] with n big small
  rw [eval_mul,eval_pow,eval_X,big,small]
  have card := Fintype.card_congr (avoidedEquiv (n:=n+1) e s t a T)
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,ZMod.card,complement_card] at card
  exact_mod_cast card

/-- The coefficients indexed by codimension are invariant when labels gain unused coordinates. -/
theorem normalized_eq (e : V ↪ W) (s t : E → V) (a : E → ℤ) (T : Finset E) (h : ℕ) :
    normalized (characteristic (e ∘ s) (e ∘ t) a T) (Fintype.card W) h =
      normalized (characteristic s t a T) (Fintype.card V) h := by
  have dim := Fintype.card_le_of_injective e e.injective
  rw [polynomial]
  unfold normalized
  by_cases inV : h≤Fintype.card V
  · rw [if_pos inV,if_pos (inV.trans dim),show Fintype.card W-h=(Fintype.card V-h)+(Fintype.card W-Fintype.card V) by omega,
      Polynomial.coeff_mul_X_pow]
  · rw [if_neg inV]
    by_cases inW : h≤Fintype.card W
    · rw [if_pos inW,Polynomial.coeff_mul_X_pow',if_neg (by omega)]; simp
    · rw [if_neg inW]

end SeatingIsolatedCoordinates
end

section

open Finset Polynomial Filter SeatingPlacement SeatingAffineGraph SeatingRationalProfiles SeatingLocalSupports
open scoped Classical

namespace SeatingPatternRestriction

variable {D V D' V' O : Type*}

def liftPoint (e : V' ↪ V) (u : Point V') : Point V := ⟨e u.coordinate,u.offset⟩

structure Maps (P : Pattern D V) (Q : Pattern D' V') (e : V' ↪ V) (d : D' ↪ D) : Prop where
  domain : ∀ i,P.domain (d i)=liftPoint e (Q.domain i)
  image : ∀ i,P.image (d i)=liftPoint e (Q.image i)
  moving : ∀ i,d i∈P.moving ↔ i∈Q.moving

variable {P : Pattern D V} {Q : Pattern D' V'} {e : V' ↪ V} {d : D' ↪ D}

def liftPair (d : D' ↪ D) (ij : Distinct D') : Distinct D :=
  ⟨(d ij.val.1,d ij.val.2),fun eq => ij.property (d.injective eq)⟩

def liftEvent (m : Maps P Q e d) : Event Q → Event P
  | .inl (.inl ij) => .inl (.inl (liftPair d ij))
  | .inl (.inr ij) => .inl (.inr (liftPair d ij))
  | .inr i => .inr ⟨d i.val,(m.moving _).mpr i.property⟩

lemma ends_map (m : Maps P Q e d) (e' : Event Q) :
    ends P (liftEvent m e')=(liftPoint e (ends Q e').1,liftPoint e (ends Q e').2) := by
  rcases e' with (g|g)|i <;> simp [liftEvent,ends,liftPair,m.domain,m.image]

lemma source_map (m : Maps P Q e d) : source P ∘ liftEvent m=e ∘ source Q := by
  funext g; simp [Function.comp_apply,source,ends_map,liftPoint]
lemma target_map (m : Maps P Q e d) : target P ∘ liftEvent m=e ∘ target Q := by
  funext g; simp [Function.comp_apply,target,ends_map,liftPoint]
lemma offset_map (m : Maps P Q e d) : offset P ∘ liftEvent m=offset Q := by
  funext g; simp [Function.comp_apply,offset,ends_map,liftPoint]

lemma characteristic_image {A B : Type*} [Fintype V] (s t : A → V) (a : A → ℤ) (T : Finset B) (f : B → A) :
    characteristic s t a (T.image f)=characteristic (s∘f) (t∘f) (a∘f) T := by
  apply polynomial_ext_eventual
  filter_upwards [eventual_eval s t a (T.image f), eventual_eval (s∘f) (t∘f) (a∘f) T] with n h h'
  rw [h,h']; congr 2; ext x; simp [Function.comp_apply]

lemma characteristic_transport {A B : Type*} [Fintype V] (s t : A → V) (a : A → ℤ)
    (G : Finset A) (T : Finset B) (f : B → A) (covers : ∀ x,x∈G ↔ ∃ b∈T,f b=x) :
    characteristic s t a G=characteristic (s∘f) (t∘f) (a∘f) T := by
  have same : G=T.image f := by ext x; exact (covers x).trans mem_image.symm
  rw [same,characteristic_image]

open scoped Classical in
lemma image_gated [Fintype D] [Fintype D'] (m : Maps P Q e d) (owner : V → Option O) (U : Finset O)
    (dom : ∀ i,(owner (P.domain i).coordinate).toFinset⊆U ↔ i∈Set.range d)
    (img : ∀ i,(owner (P.image i).coordinate).toFinset⊆U ↔ i∈Set.range d) :
    gated owner (source P) (target P) univ U=univ.image (liftEvent m) := by
  classical
  ext g; simp only [gated,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rcases g with (ij|ij)|i
    · rintro ⟨hx,hy⟩
      obtain ⟨x,ex⟩ := (dom ij.val.1).mp hx; obtain ⟨y,ey⟩ := (dom ij.val.2).mp hy
      have ne : x≠y := fun eq => ij.property (ex.symm.trans ((congrArg d eq).trans ey))
      exact ⟨.inl (.inl ⟨(x,y),ne⟩),congrArg (fun z : Distinct D => Sum.inl (Sum.inl z)) (Subtype.ext (Prod.ext ex ey))⟩
    · rintro ⟨hx,hy⟩
      obtain ⟨x,ex⟩ := (img ij.val.1).mp hx; obtain ⟨y,ey⟩ := (img ij.val.2).mp hy
      have ne : x≠y := fun eq => ij.property (ex.symm.trans ((congrArg d eq).trans ey))
      exact ⟨.inl (.inr ⟨(x,y),ne⟩),congrArg (fun z : Distinct D => Sum.inl (Sum.inr z)) (Subtype.ext (Prod.ext ex ey))⟩
    · rintro ⟨hx,_⟩
      obtain ⟨x,ex⟩ := (dom i.val).mp hx
      have move : x∈Q.moving := (m.moving x).mp (ex ▸ i.property)
      exact ⟨.inr ⟨x,move⟩,congrArg Sum.inr (Subtype.ext ex)⟩
  · rintro ⟨((ij|ij)|i),rfl⟩
    · exact ⟨(dom _).mpr ⟨_,rfl⟩,(dom _).mpr ⟨_,rfl⟩⟩
    · exact ⟨(img _).mpr ⟨_,rfl⟩,(img _).mpr ⟨_,rfl⟩⟩
    · exact ⟨(dom _).mpr ⟨_,rfl⟩,(img _).mpr ⟨_,rfl⟩⟩

noncomputable def gatedCoeff [Fintype D] [Fintype V] (P : Pattern D V) (owner : V → Option O) (U : Finset O) (j : ℕ) :=
  normalized (characteristic (source P) (target P) (offset P) (gated owner (source P) (target P) univ U)) (Fintype.card V) j

noncomputable def numCoeff [Fintype D] [Fintype V] (P : Pattern D V) (j : ℕ) :=
  normalized (SeatingPlacement.polynomial P) (Fintype.card V) j

lemma gated_expansion [Fintype D] [Fintype V] (P : Pattern D V) (owner : V → Option O) (j : ℕ)
    (properP : ∀ g,source P g≠target P g ∨ offset P g≠0) (U : Finset O) :
    gatedCoeff P owner U j=∑ S∈U.powerset.filter (fun S => S.card≤2*j),
      SeatingLocalSupports.exact owner (source P) (target P) (offset P) univ j S :=
  local_expansion owner (source P) (target P) (offset P) univ U j (fun g _ => properP g)

lemma gated_vanish [Fintype D] [Fintype V] (P : Pattern D V) (owner : V → Option O) (j : ℕ)
    (properP : ∀ g,source P g≠target P g ∨ offset P g≠0) (U : Finset O) (large : 2*j<U.card) :
    SeatingSubsetDifferences.difference (fun X => gatedCoeff P owner X j) U=0 := by
  unfold gatedCoeff
  rw [SeatingSubsetDifferences.extract owner (source P) (target P) (offset P) univ j (fun g _ => properP g) U,
    if_neg (Nat.not_le.mpr large)]

lemma ungated [Fintype D] [Fintype V] (P : Pattern D V) (j : ℕ) :
    gatedCoeff P (fun _ => (none : Option Unit)) ∅ j=numCoeff P j := by
  unfold gatedCoeff numCoeff SeatingPlacement.polynomial
  have full : gated (fun _ => (none : Option Unit)) (source P) (target P) univ ∅=univ := by
    ext g; simp [gated]
  rw [full]

/-- Omitting objects from a pattern is exactly the restriction used by the finite difference
calculation. The unreferenced coordinates only multiply the characteristic polynomial by X. -/
theorem restricted_coefficient [Fintype D] [Fintype D'] [Fintype V] [Fintype V']
    (m : Maps P Q e d) (owner : V → Option O) (U : Finset O)
    (dom : ∀ i,(owner (P.domain i).coordinate).toFinset⊆U ↔ i∈Set.range d)
    (img : ∀ i,(owner (P.image i).coordinate).toFinset⊆U ↔ i∈Set.range d) (j : ℕ) :
    gatedCoeff P owner U j=numCoeff Q j := by
  unfold gatedCoeff numCoeff
  classical
  let T : Finset (Event Q) := univ
  let G := gated owner (source P) (target P) univ U
  have covered (x : Event P) : x∈G ↔ ∃ b∈T,liftEvent m b=x := by
    dsimp only [G,T]
    rw [image_gated m owner U dom img]
    exact mem_image
  have eq := characteristic_transport (source P) (target P) (offset P) G T (liftEvent m) covered
  rw [source_map m,target_map m,offset_map m] at eq
  change normalized (characteristic (source P) (target P) (offset P) G) _ _=_
  rw [eq,SeatingIsolatedCoordinates.normalized_eq]
  apply congrArg (fun f => normalized f (Fintype.card V') j)
  unfold SeatingPlacement.polynomial
  apply congrArg (characteristic (source Q) (target Q) (offset Q))
  ext x
  simp [T]

theorem map_surjective [Fintype D] [Fintype D'] [Fintype V] [Fintype V']
    (m : Maps P Q e d) (onto : Function.Surjective d) (j : ℕ) : numCoeff P j=numCoeff Q j := by
  rw [←ungated P j]
  apply restricted_coefficient m (fun _ => (none : Option Unit)) ∅ _ _ j <;>
    intro i <;> exact iff_of_true (by simp) (onto i)

end SeatingPatternRestriction
end

section

open Finset SeatingPlacement SeatingRods SeatingPatternRestriction SeatingLocalSupports SeatingRationalProfiles
open scoped Classical

namespace SeatingRodSubset

variable {F R G S O : Type*}

def coordMap (f : G ↪ F) (g : S ↪ R) : Coord G S ↪ Coord F R :=
  f.sumMap (g.prodMap (Function.Embedding.refl _))

def indexMap (f : G ↪ F) (g : S ↪ R) (w : R → ℕ) : Index G S (w ∘ g) ↪ Index F R w :=
  f.sumMap (g.sigmaMap fun _ => Function.Embedding.refl _)

lemma maps [Fintype F] [Fintype R] [Fintype G] [Fintype S]
    (f : G ↪ F) (g : S ↪ R) (w : R → ℕ) (s : R → Bool) :
    Maps (pattern F w s) (pattern G (w ∘ g) (s ∘ g)) (coordMap f g) (indexMap f g w) := by
  constructor
  · rintro (i|⟨j,t⟩) <;> rfl
  · rintro (i|⟨j,t⟩) <;> rfl
  · rintro (i|⟨j,t⟩) <;> simp [pattern,indexMap,Function.Embedding.sumMap,Function.Embedding.sigmaMap]

def owner (f : F → Option O) (g : R → Option O) : Coord F R → Option O
  | .inl i => f i
  | .inr (j,_) => g j

abbrev Kept (f : F → Option O) (U : Finset O) := {i : F // (f i).toFinset ⊆ U}

def inclusion (f : F → Option O) (U : Finset O) : Kept f U ↪ F :=
  ⟨Subtype.val,Subtype.val_injective⟩

def tag (f : F → Option O) (g : R → Option O) (w : R → ℕ) : Index F R w → Option O
  | .inl i => f i
  | .inr ⟨j,_⟩ => g j

lemma kept_iff (f : F → Option O) (g : R → Option O) (w : R → ℕ) (U : Finset O) (i : Index F R w) :
    (tag f g w i).toFinset ⊆ U ↔ i∈Set.range (indexMap (inclusion f U) (inclusion g U) w) := by
  constructor
  · rcases i with x|⟨y,t⟩
    · intro h; exact ⟨.inl ⟨x,h⟩,rfl⟩
    · intro h; exact ⟨.inr ⟨⟨y,h⟩,t⟩,rfl⟩
  · rintro ⟨(x|⟨y,t⟩),rfl⟩
    · exact x.property
    · exact y.property

variable [Fintype F] [Fintype R]

noncomputable def restricted (f : F → Option O) (g : R → Option O) (U : Finset O)
    (w : R → ℕ) (s : R → Bool) (h : ℕ) :=
  numCoeff (pattern (Kept f U) (w ∘ inclusion g U) (s ∘ inclusion g U)) h

lemma restriction (f : F → Option O) (g : R → Option O) (U : Finset O)
    (w : R → ℕ) (s : R → Bool) (h : ℕ) :
    gatedCoeff (pattern F w s) (owner f g) U h = restricted f g U w s h := by
  unfold restricted
  refine restricted_coefficient (maps (inclusion f U) (inclusion g U) w s) (owner f g) U ?_ ?_ h
  · rintro (i|⟨j,t⟩)
    · exact kept_iff f g w U (.inl i)
    · exact kept_iff f g w U (.inr ⟨j,t⟩)
  · rintro (i|⟨j,t⟩)
    · exact kept_iff f g w U (.inl i)
    · exact kept_iff f g w U (.inr ⟨j,t⟩)

/-- For rods of arbitrary widths and arbitrary choices of optional or permanently included
labels, the finite difference in more than twice the order is exactly zero. -/
theorem vanish (f : F → Option O) (g : R → Option O) (U : Finset O)
    (w : R → ℕ) (s : R → Bool) (h : ℕ) (large : 2*h<U.card) :
    SeatingSubsetDifferences.difference (fun X => restricted f g X w s h) U=0 := by
  have eq := funext (fun X => (restriction f g X w s h).symm)
  rw [eq,gated_vanish _ _ h (proper w s) U large]

end SeatingRodSubset
end

section

open Finset SeatingSubsetDifferences
open scoped Classical

namespace SeatingBooleanDegree

variable {O : Type*}

noncomputable def mark (S : Finset O) (X : Finset O) : ℝ := if S⊆X then 1 else 0
noncomputable def space (O : Type*) (m : ℕ) : Submodule ℝ (Finset O → ℝ) :=
  Submodule.span ℝ { f | ∃ S : Finset O, S.card ≤ m ∧ f=mark S }

lemma generator (S : Finset O) (m : ℕ) (small : S.card ≤ m) : mark S∈space O m :=
  Submodule.subset_span ⟨_,small,rfl⟩

lemma mono {m n : ℕ} (h : m ≤ n) : space O m ≤ space O n := by
  apply Submodule.span_le.mpr
  rintro a ⟨S,hs,rfl⟩; exact generator S n (hs.trans h)

lemma const_mem (c : ℝ) (m : ℕ) : (fun _ : Finset O => c)∈space O m := by
  have eq : (fun _ : Finset O => c)=c • mark ∅ := by ext X; simp [mark]
  rw [eq]; exact (space O m).smul_mem _ (generator ∅ m (by simp))

lemma mark_mul (S T : Finset O) : mark S*mark T=mark (S∪T) := by
  ext X
  simp only [Pi.mul_apply,mark,union_subset_iff]
  split <;> split <;> simp_all

lemma product {f g : Finset O → ℝ} {m n : ℕ} (hf : f∈space O m) (hg : g∈space O n) :
    f*g∈space O (m+n) := by
  unfold space at hf hg
  induction hf,hg using Submodule.span_induction₂ with
  | mem_mem u v hu hv =>
    rcases hu with ⟨S,hs,rfl⟩; rcases hv with ⟨T,ht,rfl⟩
    rw [mark_mul]; exact generator _ _ ((card_union_le S T).trans (Nat.add_le_add hs ht))
  | zero_left v hv => simp
  | zero_right u hu => simp
  | add_left x y z hx hy hz xz yz => simpa only [add_mul] using (space O _).add_mem xz yz
  | add_right x y z hx hy hz xy xz => simpa only [mul_add] using (space O _).add_mem xy xz
  | smul_left r x y hx hy h => simpa only [smul_mul_assoc] using (space O _).smul_mem r h
  | smul_right r x y hx hy h => simpa only [mul_smul_comm] using (space O _).smul_mem r h

lemma power {f : Finset O → ℝ} {m : ℕ} (hf : f∈space O m) (j : ℕ) : f^j∈space O (m*j) := by
  induction j with
  | zero => exact const_mem 1 _
  | succ j ih => rw [pow_succ,Nat.mul_succ]; exact product ih hf

lemma from_expansion [Fintype O] (f w : Finset O → ℝ) (m : ℕ)
    (expand : ∀ X,f X=∑ S∈X.powerset.filter (fun S => S.card ≤ m),w S) : f∈space O m := by
  classical
  let I := (univ : Finset O).powerset.filter (fun S => S.card ≤ m)
  have eq : f=∑ S∈I,w S • mark S := by
    funext X; rw [expand]; simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mark,mul_ite,mul_one,mul_zero]
    rw [←sum_filter]
    apply sum_congr _ fun _ _ => rfl
    ext S; simp [I,and_comm]
  rw [eq]
  exact Submodule.sum_mem _ fun S hS => (space O m).smul_mem _ (generator _ _ (mem_filter.mp hS).2)

lemma diff_mark (S X : Finset O) : difference (mark S) X=if S=X then 1 else 0 := by
  classical
  have eq : mark S=(fun U => ∑ T∈U.powerset,if S=T then (1:ℝ) else 0) := by funext U; simp [mark]
  rw [eq,invert]

lemma diff_zero {m : ℕ} {f : Finset O → ℝ} (hf : f∈space O m) (X : Finset O) (large : m<X.card) :
    difference f X=0 := by
  unfold space at hf
  induction hf using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨S,h,rfl⟩
    rw [diff_mark,if_neg (fun eq => by subst S; omega)]
  | zero => simp [difference]
  | add f g hf hg a b => simpa only [difference,Pi.add_apply,mul_add,sum_add_distrib,zero_add] using congrArg₂ HAdd.hAdd a b
  | smul c f hf a =>
    unfold difference at *
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,←mul_sum,a,mul_zero]

end SeatingBooleanDegree
end

section

open Finset SeatingRods SeatingRodSubset SeatingBooleanDegree SeatingPlacement SeatingPatternRestriction
open scoped Classical

namespace SeatingVertexDegree

variable {F R O : Type*} [Fintype F] [Fintype R]

noncomputable def vertices (f : F → Option O) (g : R → Option O) (w : R → ℕ) (U : Finset O) :=
  Fintype.card (Index (Kept f U) (Kept g U) (w ∘ inclusion g U))

lemma as_filter (f : F → Option O) (g : R → Option O) (w : R → ℕ) (U : Finset O) :
    vertices f g w U=(univ.filter (fun i : Index F R w => (tag f g w i).toFinset⊆U)).card := by
  classical
  unfold vertices
  rw [←Finset.card_univ]
  let e := indexMap (inclusion f U) (inclusion g U) w
  apply card_bij (fun i _ => e i)
  · intro i _; exact mem_filter.mpr ⟨mem_univ _,(kept_iff f g w U (e i)).mpr ⟨i,rfl⟩⟩
  · intro i _ j _ h; exact e.injective h
  · intro i hi
    obtain ⟨j,h⟩ := (kept_iff f g w U i).mp (mem_filter.mp hi).2
    exact ⟨j,mem_univ _,h⟩

theorem vertices_mem (f : F → Option O) (g : R → Option O) (w : R → ℕ) :
    (fun X => (vertices f g w X:ℝ))∈space O 1 := by
  have eq : (fun X => (vertices f g w X:ℝ))=∑ i : Index F R w,mark ((tag f g w i).toFinset) := by
    funext X; rw [as_filter]; simp [mark]
  rw [eq]
  apply Submodule.sum_mem
  intro i _
  apply generator
  cases tag f g w i <;> simp

lemma gate_mem {D V : Type*} [Fintype D] [Fintype V] [Fintype O]
    (P : Pattern D V) (o : V → Option O) (j : ℕ) (h : ∀ a,source P a≠target P a ∨ offset P a≠0) :
    (fun X => gatedCoeff P o X j)∈space O (2*j) :=
  from_expansion _ _ _ (gated_expansion P o j h)

theorem numerator_mem [Fintype O] (f : F → Option O) (g : R → Option O) (w : R → ℕ) (s : R → Bool) (h : ℕ) :
    (fun X => restricted f g X w s h)∈space O (2*h) := by
  rw [funext (fun X => (restriction f g X w s h).symm)]
  exact gate_mem _ _ _ (proper w s)

end SeatingVertexDegree
end

section

open Finset Polynomial SeatingBooleanDegree SeatingDenominatorJets
open scoped Classical

namespace SeatingBooleanPolynomials

variable {O : Type*}

lemma eval_mem (v : Finset O → ℝ) (hv : v∈space O 1) (p : ℝ[X]) (n : ℕ) (degree : p.natDegree ≤ n) :
    (fun U => p.eval (v U))∈space O n := by
  have eq : (fun U => p.eval (v U))=∑ i∈range (n+1),p.coeff i • v^i := by
    ext U; simpa only [Finset.sum_apply,Pi.smul_apply,Pi.pow_apply,smul_eq_mul] using
      eval_eq_sum_range' (show p.natDegree<n+1 by omega) (v U)
  rw [eq]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  apply SeatingBooleanDegree.mono (show i≤n by simpa only [mem_range,Nat.lt_succ_iff] using hi)
  simpa only [one_mul] using power hv i

noncomputable def p1 : ℝ[X] := C (1/2:ℝ) * X*(X-1)
noncomputable def p2 : ℝ[X] := C (1/24:ℝ)*X*(X-1)*(X+1)*(3*X-2)
noncomputable def p3 : ℝ[X] := C (1/48:ℝ)*X^2*(X-1)^2*(X+1)*(X+2)

lemma denominators (v : Finset O → ℝ) (hv : v∈space O 1) :
    (fun U => first (v U))∈space O 2 ∧ (fun U => second (v U))∈space O 4 ∧
    (fun U => third (v U))∈space O 6 := by
  have h1 := eval_mem v hv p1 2 (by unfold p1; compute_degree)
  have h2 := eval_mem v hv p2 4 (by unfold p2; compute_degree)
  have h3 := eval_mem v hv p3 6 (by unfold p3; compute_degree)
  refine ⟨?_,?_,?_⟩
  · convert h1 using 1; ext U; simp [p1,first]; ring
  · convert h2 using 1; ext U; simp [p2,second]; ring
  · convert h3 using 1; ext U; simp [p3,third]; ring

/-- A numerator coefficient at order h has support at most 2h. Dividing by the falling
factorial preserves the same support bound through order three. -/
theorem divided_mem (a : ℕ → Finset O → ℝ) (v : Finset O → ℕ)
    (ha : ∀ h,a h∈space O (2*h)) (hv : (fun U => (v U:ℝ))∈space O 1) (j : ℕ) (hj : j≤3) :
    (fun U => SeatingProfileSeries.divided (fun i => a i U) (v U) j)∈space O (2*j) := by
  let D1 (U : Finset O) := first (v U)
  let D2 (U : Finset O) := second (v U)
  let D3 (U : Finset O) := third (v U)
  obtain ⟨h1,h2,h3⟩ := denominators _ hv
  have d1 : D1∈space O 2 := h1
  have d2 : D2∈space O 4 := h2
  have d3 : D3∈space O 6 := h3
  have t (U : Finset O) := three (fun i => a i U) (v U)
  interval_cases j
  · rw [funext (fun U => (t U).1)]; exact ha 0
  · rw [funext (fun U => (t U).2.1)]
    change a 1+D1*a 0∈space O 2
    exact (space O 2).add_mem (ha 1) (product (m:=2) (n:=0) d1 (ha 0))
  · rw [funext (fun U => (t U).2.2.1)]
    change a 2+D1*a 1+D2*a 0∈space O 4
    exact (space O 4).add_mem ((space O 4).add_mem (ha 2) (product (m:=2) (n:=2) d1 (ha 1))) (product (m:=4) (n:=0) d2 (ha 0))
  · rw [funext (fun U => (t U).2.2.2)]
    change a 3+D1*a 2+D2*a 1+D3*a 0∈space O 6
    exact (space O 6).add_mem ((space O 6).add_mem ((space O 6).add_mem (ha 3) (product (m:=2) (n:=4) d1 (ha 2)))
      (product (m:=4) (n:=2) d2 (ha 1))) (product (m:=6) (n:=0) d3 (ha 0))

end SeatingBooleanPolynomials
end

section

open Finset SeatingPlacement SeatingRods SeatingRodSubset SeatingBooleanDegree SeatingVertexDegree SeatingBooleanPolynomials
open scoped Classical

namespace SeatingSubprofileDegree

variable {F R O : Type*} [Fintype F] [Fintype R] [Fintype O]

noncomputable def signed (F R : Type*) [Fintype F] [Fintype R] (w : R → ℕ) (s : R → Bool) (j : ℕ) :=
  jet (pattern F w s) j

lemma signed_irrel (F R : Type*) {I I' : Fintype F} {J J' : Fintype R} {w w' : R → ℕ} {s s' : R → Bool}
    (hw : w=w') (hs : s=s') (j : ℕ) :
    @signed F R I J w s j=@signed F R I' J' w' s' j := by
  cases Subsingleton.elim I I'
  cases Subsingleton.elim J J'
  subst w'; subst s'; rfl

noncomputable def subJet (f : F → Option O) (g : R → Option O) (w : R → ℕ) (s : R → Bool)
    (j : ℕ) (X : Finset O) := signed (Kept f X) (Kept g X) (w ∘ inclusion g X) (s ∘ inclusion g X) j

theorem jet_mem (f : F → Option O) (g : R → Option O) (w : R → ℕ) (s : R → Bool) (j : ℕ) (hj : j≤3) :
    subJet f g w s j∈space O (2*j) := by
  exact divided_mem (fun h X => restricted f g X w s h) (vertices f g w)
    (numerator_mem f g w s) (vertices_mem f g w) j hj

end SeatingSubprofileDegree
end

section

open Finset SeatingRods SeatingRodSubset SeatingPlacement SeatingPatternRestriction

namespace SeatingRodEquivalence

variable {F R G S : Type*} [Fintype F] [Fintype R] [Fintype G] [Fintype S]

omit [Fintype F] [Fintype R] [Fintype G] [Fintype S] in
lemma onto (f : G ≃ F) (g : S ≃ R) (w : R → ℕ) :
    Function.Surjective (indexMap f.toEmbedding g.toEmbedding w) := by
  rintro (i|⟨j,t⟩)
  · obtain ⟨i,rfl⟩ := f.surjective i; exact ⟨.inl i,rfl⟩
  · obtain ⟨j,rfl⟩ := g.surjective j; exact ⟨.inr ⟨j,t⟩,rfl⟩

theorem jet_equiv (f : G ≃ F) (g : S ≃ R) (w : R → ℕ) (s : R → Bool) (j : ℕ) :
    jet (pattern F w s) j=jet (pattern G (w ∘ g) (s ∘ g)) j := by
  let e := indexMap f.toEmbedding g.toEmbedding w
  let P := pattern F w s
  let Q := pattern G (w ∘ g) (s ∘ g)
  have eq (h : ℕ) : numCoeff P h=numCoeff Q h :=
    map_surjective (maps f.toEmbedding g.toEmbedding w s) (onto f g w) h
  have card := Fintype.card_congr (Equiv.ofBijective e ⟨e.injective,onto f g w⟩)
  change SeatingProfileSeries.divided (numCoeff P) _ j=SeatingProfileSeries.divided (numCoeff Q) _ j
  rw [funext eq,←card]
  apply congrArg (fun v => SeatingProfileSeries.divided (numCoeff Q) v j)
  exact Fintype.card_congr (Equiv.refl _)

end SeatingRodEquivalence
end

section

open Finset
open scoped Classical

namespace SeatingSigns

variable {R S : Type*} [Fintype R] [Fintype S]

noncomputable def mean (R : Type*) [Fintype R] (f : (R → Bool) → ℝ) :=
  (∑ s : R → Bool,f s)/(2:ℝ)^Fintype.card R

lemma restrict (p : R → Prop) [DecidablePred p] (f : ({i // p i} → Bool) → ℝ) :
    mean R (fun s => f (fun i => s i.val))=mean {i // p i} f := by
  let A := {i // p i}
  let B := {i // ¬p i}
  let e := Equiv.piEquivPiSubtypeProd p (fun _ => Bool)
  have sum_eq : (∑ s : R → Bool, f (fun i => s i.val))=(∑ s : A → Bool,f s)*(2:ℝ)^Fintype.card B := by
    calc
      _ = ∑ s : R → Bool,(fun z : (A → Bool)×(B → Bool) => f z.1) (e s) := rfl
      _ = ∑ z : (A → Bool)×(B → Bool), f z.1 := e.sum_comp (fun z : (A → Bool)×(B → Bool) => f z.1)
      _ = _ := by simp [Fintype.sum_prod_type,mul_comm]; rw [←Finset.sum_mul,mul_comm]
  have card : Fintype.card R=Fintype.card A+Fintype.card B := by
    simpa only [Fintype.card_sum] using (Fintype.card_congr (Equiv.sumCompl p)).symm
  unfold mean; rw [sum_eq,card,pow_add]; dsimp [A,B]; field_simp
  apply sum_congr _ (fun _ _ => rfl); ext t; simp

lemma reindex (e : S ≃ R) (f : (S → Bool) → ℝ) :
    mean R (fun s => f (s ∘ e))=mean S f := by
  let b : (R → Bool) ≃ (S → Bool) := e.symm.arrowCongr (Equiv.refl _)
  have eq : (∑ s : R → Bool,f (s ∘ e))=∑ s : S → Bool,f s := b.sum_comp f
  unfold mean; rw [eq,Fintype.card_congr e]

end SeatingSigns
end

section

open Finset SeatingTagged
open scoped Classical

namespace SeatingExtraWidths

variable {R : Type*} [Fintype R]

noncomputable def extras (R : Type*) [Fintype R] (d : ℕ) : Finset (R→ℕ) :=
  (Fintype.piFinset (fun _ : R => range (d+1))).filter (fun a => ∑ i,a i=d)

lemma mem_extras (w : R → ℕ) (d : ℕ) : w∈extras R d ↔ ∑ i,w i=d := by
  classical
  simp only [extras,mem_filter,Fintype.mem_piFinset,mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  intro i
  have bound := Finset.single_le_sum (fun j (_ : j∈(univ : Finset R)) => Nat.zero_le (w j)) (mem_univ i)
  omega

def width (e : R → ℕ) (i : R) := e i+1

lemma sums (w : R → ℕ) : ∑ i,width w i=∑ i,w i+Fintype.card R := by simp [width,sum_add_distrib]

lemma all_widths (d : ℕ) (f : (R → ℕ) → ℝ) :
    (∑ w∈allowed R (Fintype.card R+d),f w)=∑ w∈extras R d,f (width w) := by
  classical
  symm
  apply sum_bij' (fun w _ => width w) (fun w _ i => w i-1)
  · intro w hw
    apply (allowed_iff _).mpr
    exact ⟨fun _ => Nat.succ_pos _, by rw [sums,(mem_extras w d).mp hw,Nat.add_comm]⟩
  · intro w hw
    obtain ⟨pos,tot⟩ := (allowed_iff _).mp hw
    have recover : width (fun i => w i-1)=w := funext (fun i => Nat.sub_add_cancel (pos i))
    have := sums (fun i => w i-1)
    rw [recover,tot] at this
    apply (mem_extras _ _).mpr; omega
  · intro w _; funext i; simp [width]
  · intro w hw; funext i; exact Nat.sub_add_cancel (((allowed_iff _).mp hw).1 i)
  · intros; rfl

noncomputable def support (w : R → ℕ) := univ.filter (fun i => w i≠0)

lemma support_card (w : R → ℕ) (d : ℕ) (hw : w∈extras R d) : (support w).card≤d := by
  rw [←(mem_extras w d).mp hw]
  calc
    _ = ∑ i∈support w,1 := by simp
    _ ≤ ∑ i∈support w,w i := by
      apply sum_le_sum; intro i hi; exact Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hi).2
    _ ≤ ∑ i,w i := sum_le_sum_of_subset (subset_univ _)

end SeatingExtraWidths
end

section

open Finset SeatingExtraWidths
open scoped Classical

namespace SeatingExtraRestriction

variable {R : Type*} [Fintype R]

noncomputable def extend (p : R → Prop) [DecidablePred p] (w : Subtype p → ℕ) (i : R) :=
  if h : p i then w ⟨i,h⟩ else 0

omit [Fintype R] in
lemma recover (p : R → Prop) [DecidablePred p] (w : Subtype p → ℕ) :
    (fun t : Subtype p => extend p w t.val)=w := by ext t; simp [extend,t.property]

lemma extend_total (p : R → Prop) [DecidablePred p] (w : Subtype p → ℕ) :
    ∑ i,extend p w i=∑ t,w t := by
  rw [←Fintype.sum_subtype_add_sum_subtype p]
  have yes (i : Subtype p) : extend p w i.val=w i := by simp [extend,i.property]
  have no (i : {i // ¬p i}) : extend p w i.val=0 := by simp [extend,i.property]
  simp_rw [yes,no]; simp

omit [Fintype R] in
lemma preserved (p : R → Prop) [DecidablePred p] (w : R → ℕ) (h : ∀ i,w i≠0 → p i) :
    extend p (fun t => w t.val)=w := by
  ext i
  by_cases hi : p i
  · simp [extend,hi]
  · simp [extend,hi,not_imp_comm.mp (h i) hi]

/-- An excess-width function on a subset is uniquely the restriction of one whose
positive entries are all in that subset. -/
theorem sum_restricted (p : R → Prop) [DecidablePred p] (d : ℕ) (A : (Subtype p → ℕ) → ℝ) :
    (∑ w∈extras (Subtype p) d,A w) = ∑ v∈extras R d, if ∀ i,v i≠0 → p i then A (fun t => v t.val) else 0 := by
  rw [←sum_filter]
  apply sum_bij' (fun w _ => extend p w) (fun v _ t => v t.val)
  · intro w hw
    apply mem_filter.mpr
    refine ⟨(mem_extras _ _).mpr ((extend_total p w).trans ((mem_extras _ _).mp hw)),?_⟩
    intro i nz; by_contra hi; exact nz (by simp [extend,hi])
  · intro v hv
    obtain ⟨all,allowed⟩ := mem_filter.mp hv
    rw [mem_extras,←extend_total p, preserved p v allowed]
    exact (mem_extras _ _).mp all
  · intro w _; exact recover p w
  · intro v hv; exact preserved p v (mem_filter.mp hv).2
  · intro w _; rw [recover]

end SeatingExtraRestriction
end

section

open Finset SeatingPlacement SeatingRods SeatingRodSubset SeatingBooleanDegree SeatingSubprofileDegree
open SeatingExtraWidths SeatingExtraRestriction SeatingSigns
open scoped Classical

namespace SeatingProfileDegree

variable {F R : Type*} [Fintype F] [Fintype R]

noncomputable def profile (F R : Type*) [Fintype F] [Fintype R] (d j : ℕ) :=
  ∑ v∈extras R d,mean R (fun s => signed F R (width v) s j)

def fixedTag (R : Type*) (i : F) : Option (F ⊕ R) := some (.inl i)
def rodTag (F : Type*) (i : R) : Option (F ⊕ R) := some (.inr i)

noncomputable def focus (F : Type*) (e : R → ℕ) : Finset (F ⊕ R) := (support e).image Sum.inr

omit [Fintype F] in
lemma focus_iff (e : R → ℕ) (X : Finset (F ⊕ R)) : focus F e⊆X ↔
    ∀ i,e i≠0 → (rodTag F i).toFinset⊆X := by
  simp [focus,support,Finset.image_subset_iff,rodTag]

omit [Fintype F] in
lemma focus_bound (e : R → ℕ) (d : ℕ) (he : e∈extras R d) : (focus F e).card≤d :=
  card_image_le.trans (support_card e d he)

noncomputable def slice (d j : ℕ) (X : Finset (F ⊕ R)) :=
  profile (Kept (fixedTag R) X) (Kept (rodTag F) X) d j

theorem slice_eq (d j : ℕ) (X : Finset (F ⊕ R)) :
    slice d j X=∑ e∈extras R d,mark (focus F e) X*
      mean R (fun s => subJet (fixedTag R) (rodTag F) (width e) s j X) := by
  let p (i : R) := (rodTag F i).toFinset⊆X
  let B (v : Subtype p → ℕ) := mean (Subtype p) (fun s => signed (Kept (fixedTag R) X) (Subtype p) (width v) s j)
  change (∑ v∈extras (Subtype p) d,B v)=_
  rw [sum_restricted p d B]
  apply sum_congr rfl
  intro e he
  by_cases h : ∀ i,e i≠0 → p i
  · rw [if_pos h,mark,if_pos ((focus_iff e X).mpr h),one_mul]
    dsimp only [B]
    let H (s : Subtype p → Bool) := signed (Kept (fixedTag R) X) (Subtype p) (width (fun t : Subtype p => e t.val)) s j
    refine (SeatingSigns.restrict p H).symm.trans ?_
    apply congrArg (mean R)
    funext s
    unfold H subJet
    exact signed_irrel _ _ rfl rfl j
  · rw [if_neg h,mark,if_neg (fun u => h ((focus_iff e X).mp u)),zero_mul]

lemma mean_mem {O : Type*} (m : ℕ) (v : (R → Bool) → Finset O → ℝ) (hv : ∀ s,v s∈space O m) :
    (fun X => mean R (fun s => v s X))∈space O m := by
  have eq : (fun X => mean R (fun s => v s X))=((2:ℝ)^Fintype.card R)⁻¹ • ∑ s,v s := by
    ext X; simp only [mean,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,div_eq_inv_mul]
  rw [eq]
  apply Submodule.smul_mem
  exact Submodule.sum_mem _ (fun s _ => hv s)

/-- The complete profile sum of excess d and residual order j is determined by subsets of
at most d+2j fixed vertices and rods. This includes every way to distribute the excess. -/
theorem slice_mem (d j : ℕ) (hj : j≤3) : @slice F R _ _ d j∈space (F ⊕ R) (d+2*j) := by
  let A (e : R → ℕ) (s : R → Bool) := subJet (fixedTag R) (rodTag F) (width e) s j
  have eq : @slice F R _ _ d j=∑ e∈extras R d, mark (focus F e)*(fun X => mean R (fun s => A e s X)) := by
    funext X; simp only [Finset.sum_apply,Pi.mul_apply]; exact slice_eq d j X
  rw [eq]
  apply Submodule.sum_mem
  intro e he
  exact product (generator _ d (focus_bound e d he)) (mean_mem (2*j) (A e) (fun s => jet_mem _ _ _ s j hj))

end SeatingProfileDegree
end

section

open Finset SeatingBooleanDegree SeatingSubsetDifferences
open scoped Classical

namespace SeatingSplitPowerset

variable {F R O : Type*}

/-- For a function of the two cardinalities, a sum over subsets of a tagged set is
a product of the two usual binomial transforms. -/
theorem split (X : Finset (F ⊕ R)) (f : ℕ → ℕ → ℝ) :
    (∑ T∈X.powerset,f T.toLeft.card T.toRight.card)=∑ i∈range (X.toLeft.card+1),
      ∑ j∈range (X.toRight.card+1),(X.toLeft.card.choose i:ℝ)*(X.toRight.card.choose j:ℝ)*f i j := by
  classical
  have parts : (∑ T∈X.powerset,f T.toLeft.card T.toRight.card)=
      ∑ T∈X.toLeft.powerset ×ˢ X.toRight.powerset, f T.1.card T.2.card := by
    refine sum_bij' (fun T _ => (T.toLeft,T.toRight)) (fun T _ => T.1.disjSum T.2) ?_ ?_ ?_ ?_ ?_
    · intro T hT; exact mem_product.mpr ⟨mem_powerset.mpr (toLeft_subset_toLeft (mem_powerset.mp hT)),
        mem_powerset.mpr (toRight_subset_toRight (mem_powerset.mp hT))⟩
    · intro T hT; obtain ⟨a,b⟩ := mem_product.mp hT
      exact mem_powerset.mpr (disjSum_subset.mpr ⟨mem_powerset.mp a,mem_powerset.mp b⟩)
    · intros; exact toLeft_disjSum_toRight
    · intro T _; simp
    · intros; rfl
  rw [parts,sum_product]
  simp_rw [fun A : Finset F => sum_powerset_apply_card (x:=X.toRight) (f A.card)]
  rw [sum_powerset_apply_card (fun i => ∑ j∈range (X.toRight.card+1), X.toRight.card.choose j • f i j)]
  simp only [nsmul_eq_mul,mul_sum,mul_assoc]

noncomputable def mixed (f : ℕ → ℕ → ℝ) (i j : ℕ) :=
  ∑ x∈range (i+1),∑ y∈range (j+1),(i.choose x:ℝ)*(j.choose y:ℝ)*((-1:ℝ)^(i+j-(x+y))*f x y)

lemma diff_bivariate (X : Finset (F ⊕ R)) (f : ℕ → ℕ → ℝ) :
    difference (fun T : Finset (F ⊕ R) => f T.toLeft.card T.toRight.card) X=mixed f X.toLeft.card X.toRight.card := by
  unfold difference mixed
  simp_rw [←card_toLeft_add_card_toRight (u:=X)]
  have eq (T : Finset (F ⊕ R)) : (-1:ℝ)^(X.toLeft.card+X.toRight.card-T.card)*f T.toLeft.card T.toRight.card =
      (fun i j => (-1:ℝ)^(X.toLeft.card+X.toRight.card-(i+j))*f i j) T.toLeft.card T.toRight.card := by
    dsimp only; rw [card_toLeft_add_card_toRight (u:=T)]
  simp_rw [eq]
  exact split X (fun i j => (-1:ℝ)^(X.toLeft.card+X.toRight.card-(i+j))*f i j)

lemma restore {f : Finset O → ℝ} {m : ℕ} (hf : f∈space O m) (X : Finset O) :
    (∑ T∈X.powerset,difference f T)=f X := by
  unfold space at hf
  induction hf using Submodule.span_induction with
  | mem u hu => rcases hu with ⟨S,hs,rfl⟩; simp [diff_mark,mark]
  | zero => simp [difference]
  | add f g hf hg a b =>
    simpa only [difference,Pi.add_apply,mul_add,sum_add_distrib] using congrArg₂ HAdd.hAdd a b
  | smul c f hf a =>
    unfold difference at *
    simpa only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,←mul_sum] using congrArg (fun y => c*y) a

end SeatingSplitPowerset
end

section

open Finset SeatingBooleanDegree SeatingSubsetDifferences SeatingSplitPowerset SeatingPoisson
open scoped Classical

namespace SeatingBivariateNewton

noncomputable def onCards {F R : Type*} (f : ℕ → ℕ → ℝ) (X : Finset (F ⊕ R)) :=
  f X.toLeft.card X.toRight.card

def Degree (f : ℕ → ℕ → ℝ) (m : ℕ) :=
  ∀ r c,onCards (F:=Fin r) (R:=Fin c) f∈space (Fin r ⊕ Fin c) m

lemma vanish {f : ℕ → ℕ → ℝ} {m : ℕ} (bounded : Degree f m) {i j : ℕ} (large : m < i+j) : mixed f i j=0 := by
  let X : Finset (Fin i ⊕ Fin j) := univ
  have h := diff_zero (bounded i j) X (by simpa [X] using large)
  unfold onCards at h
  simpa [diff_bivariate,X] using h

lemma raw {f : ℕ → ℕ → ℝ} {m : ℕ} (bounded : Degree f m) (r c : ℕ) :
    f r c=∑ i∈range (r+1),∑ j∈range (c+1),(r.choose i:ℝ)*(c.choose j:ℝ)*mixed f i j := by
  let X : Finset (Fin r ⊕ Fin c) := univ
  have h := restore (bounded r c) X
  unfold onCards at h
  simp_rw [diff_bivariate] at h
  rw [split X (mixed f)] at h
  simpa [X] using h.symm

lemma fixed_range (f : ℕ → ℝ) (n m : ℕ) (van : ∀ k, m<k → f k=0) (above : ∀ k,n<k → f k=0) :
    ∑ i∈range (n+1),f i=∑ i∈range (m+1),f i := by
  rcases le_total n m with h|h
  · apply sum_subset (range_mono (Nat.succ_le_succ h)); intro a _ ha
    apply above; simp at ha; omega
  · symm; apply sum_subset (range_mono (Nat.succ_le_succ h)); intro a _ ha
    apply van; simp at ha; omega

/-- Bivariate Newton interpolation on the finite triangle. Only samples with i+j≤m
can contribute to the coefficients. -/
theorem interpolate {f : ℕ → ℕ → ℝ} {m : ℕ} (bounded : Degree f m) (r c : ℕ) :
    f r c=∑ i∈range (m+1),∑ j∈range (m+1),(r.choose i:ℝ)*(c.choose j:ℝ)*mixed f i j := by
  rw [raw bounded]
  have inner (i : ℕ) : (∑ j∈range (c+1),(r.choose i:ℝ)*(c.choose j:ℝ)*mixed f i j)=
      ∑ j∈range (m+1),(r.choose i:ℝ)*(c.choose j:ℝ)*mixed f i j := by
    apply fixed_range
    · intro j hj; rw [vanish bounded (by omega : m < i+j),mul_zero]
    · intro j hj; simp [Nat.choose_eq_zero_of_lt hj]
  simp_rw [inner]
  apply fixed_range
  · intro i hi; apply sum_eq_zero; intro j _
    rw [vanish bounded (by omega : m < i+j),mul_zero]
  · intro i hi; simp [Nat.choose_eq_zero_of_lt hi]

end SeatingBivariateNewton
end

section

open Finset SeatingPlacement SeatingRods SeatingRodSubset SeatingSubprofileDegree SeatingRodEquivalence
open SeatingExtraWidths SeatingSigns SeatingProfileDegree SeatingBivariateNewton
open scoped Classical

namespace SeatingProfileInterpolation

variable {F R G S : Type*} [Fintype F] [Fintype R] [Fintype G] [Fintype S]

lemma relabel (f : G ≃ F) (g : S ≃ R) (d j : ℕ) : profile F R d j = profile G S d j := by
  let b : (R → ℕ) ≃ (S → ℕ) := g.symm.arrowCongr (Equiv.refl _)
  unfold profile
  apply sum_equiv b
  · intro v; simp only [mem_extras]
    change (∑ i,v i)=d ↔ (∑ i,v (g i))=d
    rw [g.sum_comp]
  · intro v _
    change mean R (fun s => signed F R (width v) s j)=mean S (fun s => signed G S (width (v∘g)) s j)
    rw [←SeatingSigns.reindex g (fun s => signed G S (width (v∘g)) s j)]
    apply congrArg (mean R)
    funext s
    exact jet_equiv f g (width v) s j

noncomputable def values (d j r c : ℕ) := profile (Fin r) (Fin c) d j

lemma cards (X : Finset (F ⊕ R)) :
    Fintype.card (Kept (fixedTag R) X)=X.toLeft.card ∧ Fintype.card (Kept (rodTag F) X)=X.toRight.card := by
  let a : Kept (fixedTag R) X ≃ ↥X.toLeft := Equiv.subtypeEquivRight (fun i => by simp [fixedTag])
  let b : Kept (rodTag F) X ≃ ↥X.toRight := Equiv.subtypeEquivRight (fun i => by simp [rodTag])
  exact ⟨(Fintype.card_congr a).trans (Fintype.card_coe _),(Fintype.card_congr b).trans (Fintype.card_coe _)⟩

lemma to_cards (X : Finset (F ⊕ R)) (d j : ℕ) : slice d j X=onCards (values d j) X := by
  obtain ⟨a,b⟩ := cards X
  exact relabel (Fintype.equivFinOfCardEq a).symm (Fintype.equivFinOfCardEq b).symm d j

/-- For all fixed-point counts and all numbers of rods, the complete excess-d, order-j
sum has a binomial expansion of total degree at most d+2j. -/
theorem bounded (d j : ℕ) (hj : j≤3) : Degree (values d j) (d+2*j) := by
  intro r c
  rw [←funext (fun X : Finset (Fin r ⊕ Fin c) => to_cards X d j)]
  exact slice_mem d j hj

end SeatingProfileInterpolation
end

section

open Finset SeatingPoisson SeatingFactorialRectangle SeatingLeadingTerm SeatingBivariateNewton SeatingSplitPowerset

namespace SeatingBivariateMoments

noncomputable def weights (f : ℕ → ℕ → ℝ) (m : ℕ) (i c : ℕ) :=
  ∑ j∈range (m+1),mixed f i j*(c.choose j:ℝ)

noncomputable def secondWeights (f : ℕ → ℕ → ℝ) (m : ℕ) (x : ℝ) (j : ℕ) :=
  ∑ i∈range (m+1),mixed f i j*term x i

noncomputable def transform (f : ℕ → ℕ → ℝ) (m : ℕ) (x y : ℝ) :=
  ∑ j∈range (m+1),secondWeights f m x j*term y j

lemma repr {f : ℕ → ℕ → ℝ} {m : ℕ} (h : Degree f m) (r c : ℕ) :
    f r c=∑ i∈range (m+1),weights f m i c*(r.choose i:ℝ) := by
  rw [interpolate h]; unfold weights; simp_rw [sum_mul]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring

lemma one_summable (x : ℝ) (m : ℕ) (w : ℕ → ℝ) :
    Summable (fun r : ℕ => term x r*(∑ i∈range (m+1),w i*(r.choose i:ℝ))) := by
  have eq (r : ℕ) : term x r*(∑ i∈range (m+1),w i*(r.choose i:ℝ))=
      ∑ i∈range (m+1),w i*(term x r*(r.choose i:ℝ)) := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  simp_rw [eq]
  exact summable_sum (fun i _ => (choose_summable x i).mul_left (w i))

lemma row_summable {f : ℕ → ℕ → ℝ} {m : ℕ} (h : Degree f m) (x : ℝ) (c : ℕ) :
    Summable (fun r => term x r*f r c) := by
  simp_rw [fun r => repr h r c]; exact one_summable x m _

lemma row_sum {f : ℕ → ℕ → ℝ} {m : ℕ} (h : Degree f m) (x : ℝ) (c : ℕ) :
    (∑' r : ℕ,term x r*f r c)=(∑ j∈range (m+1),secondWeights f m x j*(c.choose j:ℝ))*Real.exp x := by
  simp_rw [fun r => repr h r c]
  rw [finite_sum]
  congr 1
  unfold weights secondWeights; simp_rw [sum_mul]; rw [sum_comm]
  apply sum_congr rfl; intro j _; apply sum_congr rfl; intro i _; ring

lemma outer_summable {f : ℕ → ℕ → ℝ} {m : ℕ} (h : Degree f m) (x y : ℝ) :
    Summable (fun c => term y c * ∑' r : ℕ,term x r*f r c) := by
  simp_rw [row_sum h,←mul_assoc]
  exact (one_summable y m _).mul_right _

/-- The two signed factorial sums equal a finite linear combination of finite differences. -/
theorem both {f : ℕ → ℕ → ℝ} {m : ℕ} (h : Degree f m) (x y : ℝ) :
    (∑' c : ℕ,term y c * ∑' r : ℕ, term x r*f r c)=transform f m x y*Real.exp (x+y) := by
  simp_rw [row_sum h,←mul_assoc,tsum_mul_right,finite_sum]
  rw [Real.exp_add]; unfold transform; ring

end SeatingBivariateMoments
end

section

open Finset SeatingExtraWidths SeatingRodSubset SeatingProfileDegree SeatingProfileInterpolation
open SeatingLayerEstimates SeatingLayerAverage SeatingShiftedJets SeatingSigns SeatingSubprofileDegree
open SeatingFactorialRectangle

namespace SeatingDefectProfile

lemma orientation (r c d g : ℕ) : values d g r c*(2:ℝ)^c =
    ∑ a∈family (c+d) c,SeatingPlacement.jet (SeatingRods.pattern (Fin r) a.1 a.2) g := by
  let F (w : Fin c → ℕ) := ∑ s : Fin c → Bool, signed (Fin r) (Fin c) w s g
  have reindex := all_widths (R:=Fin c) d F
  rw [Fintype.card_fin] at reindex
  unfold values profile family
  rw [sum_product]
  change _ = ∑ w∈SeatingTagged.allowed (Fin c) (c+d), F w
  rw [reindex,Finset.sum_mul]
  apply sum_congr rfl
  intro w _
  unfold mean F
  rw [Fintype.card_fin,div_mul_cancel₀ _ (by positivity)]
  apply sum_congr _ (fun _ _ => rfl); ext s; simp

lemma layer (r c d g : ℕ) :
    (-1:ℝ)^(c+d+r)*coeff r (c+d) c (d+g)=
      (-1:ℝ)^d*term (-2) c*(term (-1) r*values d g r c) := by
  unfold coeff atom avg shifted
  simp only [Nat.add_sub_cancel_left,if_pos (show d≤d+g by omega)]
  rw [←orientation r c d g]
  unfold term
  rw [show (-2:ℝ)=(-1)*2 by norm_num,mul_pow,pow_add,pow_add]
  ring

noncomputable def summand (j d k r : ℕ) :=
  if d≤k then (-1:ℝ)^d*term (-2) (k-d)*(term (-1) r*values d (j-d) r (k-d)) else 0

lemma as_rows (k r j : ℕ) :
    SeatingDegreeJets.rowCoeff k r j = ∑ d∈range (j+1),summand j d k r := by
  unfold SeatingDegreeJets.rowCoeff
  rw [Finset.mul_sum]
  let A (c : ℕ) := (-1:ℝ)^(k+r)*coeff r k c j
  have flip : (∑ c∈range (k+1),A c) = ∑ d∈range (k+1),A (k-d) := by
    refine sum_bij' (fun c _ => k-c) (fun d _ => k-d) ?_ ?_ ?_ ?_ ?_
    · intro c _; simp
    · intro d _; simp
    · intro c hc; exact Nat.sub_sub_self (by simpa only [mem_range,Nat.lt_succ_iff] using hc)
    · intro d hd; exact Nat.sub_sub_self (by simpa only [mem_range,Nat.lt_succ_iff] using hd)
    · intro c hc; rw [Nat.sub_sub_self (by simpa only [mem_range,Nat.lt_succ_iff] using hc)]
  have term_eq (d : ℕ) (hd : d≤k) : A (k-d) = if d≤j then summand j d k r else 0 := by
    by_cases hj : d≤j
    · rw [if_pos hj,summand,if_pos hd]
      have eq := layer r (k-d) d (j-d)
      rw [Nat.sub_add_cancel hd,Nat.add_sub_of_le hj] at eq
      exact eq
    · rw [if_neg hj]
      change (-1:ℝ)^(k+r)*coeff r k (k-d) j=0
      rw [SeatingLeadingTerm.layer_vanish r k (k-d) j (by omega),mul_zero]
  change (∑ c∈range (k+1), A c)=_
  rw [flip]
  calc
    _ = ∑ d∈range (k+1), if d≤j then summand j d k r else 0 := by
      apply sum_congr rfl; intro d hd; exact term_eq d (Nat.le_of_lt_succ (mem_range.mp hd))
    _ = ∑ d∈range (j+1), if d≤j then summand j d k r else 0 := by
      apply SeatingBivariateNewton.fixed_range
      · intro d hd; simp [Nat.not_le.mpr hd]
      · intro d hd; simp [summand,Nat.not_le.mpr hd]
    _ = _ := by apply sum_congr rfl; intro d hd; rw [if_pos (Nat.le_of_lt_succ (mem_range.mp hd))]

end SeatingDefectProfile
end

section

open Finset SeatingDegreeJets SeatingFactorialRectangle SeatingAllOrders SeatingDefectProfile
open SeatingBivariateMoments SeatingProfileInterpolation SeatingSplitPowerset

namespace SeatingCoefficientTransform

noncomputable def contribution (d g : ℕ) := (-1:ℝ)^d*transform (values d g) (d+2*g) (-1) (-2)

lemma rows (j d k : ℕ) (hj : j≤3) : Summable (summand j d k) := by
  change Summable (fun r => summand j d k r)
  by_cases h : d≤k
  · have hb := bounded d (j-d) (by omega)
    simpa only [summand,if_pos h] using (row_summable hb (-1) (k-d)).mul_left ((-1:ℝ)^d*term (-2) (k-d))
  · simp [summand,h]

lemma after (j d c : ℕ) :
    (∑' r : ℕ,summand j d (c+d) r)=(-1:ℝ)^d*(term (-2) c*∑' r : ℕ,term (-1) r*values d (j-d) r c) := by
  simp only [summand,if_pos (show d≤c+d by omega),Nat.add_sub_cancel,tsum_mul_left,mul_assoc]

lemma columns (j d : ℕ) (hj : j≤3) : Summable (fun k => ∑' r : ℕ,summand j d k r) := by
  apply (summable_nat_add_iff d).mp
  simp_rw [after]
  exact (outer_summable (bounded d (j-d) (by omega)) (-1) (-2)).mul_left _

lemma each (j d : ℕ) (hj : j≤3) : Real.exp 3*total (summand j d)=contribution d (j-d) := by
  have h := (columns j d hj).sum_add_tsum_nat_add d
  have before : (∑ k∈range d,∑' r : ℕ,summand j d k r)=0 := by
    apply sum_eq_zero; intro k hk
    simp [summand,Nat.not_le.mpr (mem_range.mp hk)]
  unfold total
  rw [←h,before,zero_add]
  simp_rw [after,tsum_mul_left,both (bounded d (j-d) (by omega))]
  unfold contribution
  have cancel : Real.exp 3*Real.exp ((-1:ℝ)+(-2))=1 := by rw [←Real.exp_add]; norm_num
  linear_combination ((-1:ℝ)^d * transform (values d (j-d)) (d+2*(j-d)) (-1) (-2))*cancel

/-- Through order three the all-orders coefficient of the catalogue sequence equals the
finite signed Poisson transform of its actual finite profiles. -/
theorem coefficient (j : ℕ) (hj : j≤3) :
    SeatingAllOrders.coefficient j=∑ d∈range (j+1),contribution d (j-d) := by
  unfold SeatingAllOrders.coefficient SeatingRectangleJets.coefficient total
  simp_rw [fun k r => as_rows k r j,fun k => Summable.tsum_finsetSum (fun d (_ : d∈range (j+1)) => rows j d k hj)]
  rw [Summable.tsum_finsetSum (fun d (_ : d∈range (j+1)) => columns j d hj),Finset.mul_sum]
  apply sum_congr rfl; intro d _; exact each j d hj

end SeatingCoefficientTransform
end

section

open Finset Polynomial SeatingAffineGraph SeatingCanonicalPlanes SeatingRationalProfiles SeatingIsolatedCoordinates
open scoped Classical

namespace SeatingDeletionJets

variable {V : Type*} [LinearOrder V]

def newCoord (q : Plane V) (v : V) : V := if v=right q then left q else v
def newLeft (q g : Plane V) := newCoord q (left g)
def newRight (q g : Plane V) := newCoord q (right g)
def newBias (q g : Plane V) := restricted (right q) (bias q) left right bias g

def cut (q : Plane V) (T : Finset (Plane V)) := planes (newLeft q) (newRight q) (newBias q) T

def Ordered (T : Finset (Plane V)) := ∀ g∈T,left g<right g
lemma cut_ordered (q : Plane V) (T : Finset (Plane V)) : Ordered (cut q T) := sorted (newLeft q) (newRight q) (newBias q) T

lemma replace_value (q : Plane V) (hq : left q<right q) (v : V) :
    (replace (left q) (right q) hq.ne v).val = newCoord q v := by
  by_cases eq : v=right q <;> simp [replace,newCoord,eq]

lemma cut_proper (q : Plane V) (hq : left q<right q) (g : Plane V) (hg : left g<right g) (ne : g≠q) :
    newLeft q g≠newRight q g ∨ newBias q g≠0 := by
  obtain a|b := restriction_proper q g hq hg ne
  · left; intro eq; apply a; apply Subtype.ext; rw [replace_value q hq,replace_value q hq]; exact eq
  · exact Or.inr b

variable [Fintype V]

noncomputable def value (T : Finset (Plane V)) (j : ℕ) :=
  normalized (characteristic left right bias T) (Fintype.card V) j

lemma at_zero (T : Finset (Plane V)) (ord : Ordered T) : value T 0=1 := by
  unfold value normalized
  rw [if_pos (Nat.zero_le _),Nat.sub_zero,top_coefficient _ _ _ T (fun e he => Or.inl (ord e he).ne)]
  norm_num

lemma empty_succ (j : ℕ) : value (∅ : Finset (Plane V)) (j+1)=0 := by
  unfold value normalized
  by_cases le : j+1≤Fintype.card V
  · rw [if_pos le,characteristic_empty,coeff_X_pow,if_neg (by omega)]; norm_num
  · rw [if_neg le]

private lemma cut_lift (q : Plane V) (hq : left q<right q) (T : Finset (Plane V)) (ord : Ordered T)
    (fresh : q∉T) (j : ℕ) :
    normalized (characteristic (replace (left q) (right q) hq.ne ∘ left) (replace (left q) (right q) hq.ne ∘ right)
      (newBias q) T) (Fintype.card {v : V // v≠right q}) j = value (cut q T) j := by
  let W := {v : V // v≠right q}
  let e : W ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let l := replace (left q) (right q) hq.ne ∘ left
  let r := replace (left q) (right q) hq.ne ∘ right
  have leq : e ∘ l=newLeft q := funext fun g => replace_value q hq (left g)
  have req : e ∘ r=newRight q := funext fun g => replace_value q hq (right g)
  have h := normalized_eq e l r (newBias q) T j
  rw [leq,req,polynomial_eq _ _ _ T (fun g hg => cut_proper q hq g (ord g hg) (fun eq => fresh (eq ▸ hg)))] at h
  exact h.symm

/-- Deleting a plane and restricting the earlier planes lowers the coefficient index by one.
Repeats, reversed equations and impossible self-loops are removed in `cut`. -/
theorem step (q : Plane V) (T : Finset (Plane V)) (fresh : q∉T) (ord : Ordered (insert q T)) (j : ℕ) :
    value (insert q T) (j+1)=value T (j+1)-value (cut q T) j := by
  have hq := ord q (mem_insert_self ..)
  have ht : Ordered T := fun g hg => ord g (mem_insert_of_mem hg)
  have hv : 0<Fintype.card V := Fintype.card_pos_iff.mpr ⟨left q⟩
  have dim : Fintype.card {v : V // v≠right q}=Fintype.card V-1 := by simp [Fintype.card_subtype_compl]
  rw [←cut_lift q hq T ht fresh j,dim]
  unfold value normalized
  by_cases le : j+1≤Fintype.card V
  · rw [if_pos le,if_pos (show j≤Fintype.card V-1 by omega),characteristic_deletion left right bias T q hq.ne,coeff_sub,Int.cast_sub]
    rw [show Fintype.card V-1-j=Fintype.card V-(j+1) by omega,if_pos le]; rfl
  · simp only [if_neg le,if_neg (show ¬j≤Fintype.card V-1 by omega),sub_zero]

end SeatingDeletionJets
end

section

open Finset SeatingCanonicalPlanes SeatingDeletionJets SeatingAffineGraph SeatingRationalProfiles

namespace SeatingPlaneEvaluator

variable {V : Type*} [LinearOrder V]

def reduced (q h : Plane V) : Option (Plane V) :=
  if newLeft q h=newRight q h then none else some (canon (newLeft q h) (newRight q h) (newBias q h))

def cutList (q : Plane V) (l : List (Plane V)) := (l.filterMap (reduced q)).dedup

lemma cutList_set (q : Plane V) (l : List (Plane V)) : (cutList q l).toFinset=cut q l.toFinset := by
  classical
  ext g; simp only [cutList,List.mem_toFinset,List.mem_dedup,List.mem_filterMap,cut,mem_planes]
  constructor
  · rintro ⟨h,hh,eq⟩
    refine ⟨h,hh,?_⟩
    unfold reduced at eq
    split at eq
    · contradiction
    · rename_i ne; exact ⟨ne,Option.some.inj eq⟩
  · rintro ⟨h,hh,ne,eq⟩; exact ⟨h,hh,by simp [reduced,ne,eq]⟩

def foldPlanes (prev : List (Plane V) → ℤ) : List (Plane V) → ℤ
  | [] => 0
  | q::qs => foldPlanes prev qs-prev (cutList q qs)

/-- Executable integer evaluation by degree-truncated deletion and restriction. The case
of degree one avoids building unused restrictions. Both recursions are structural. -/
def eval : ℕ → List (Plane V) → ℤ
  | 0 => fun _ => 1
  | 1 => fun qs => -(qs.length:ℤ)
  | j+2 => foldPlanes (eval (j+1))

lemma eval_nil (j : ℕ) : eval (j+1) ([] : List (Plane V))=0 := by cases j <;> rfl
lemma eval_cons (j : ℕ) (q : Plane V) (qs : List (Plane V)) :
    eval (j+1) (q::qs)=eval (j+1) qs - eval j (cutList q qs) := by
  cases j with
  | zero => simp [eval]; omega
  | succ j => rfl

/-- The finite program computes the coefficient of the proven avoidance polynomial for
every simple ordered input arrangement. Both degrees and lengths can be unbounded. -/
theorem correct [Fintype V] (j : ℕ) (l : List (Plane V)) (simplicity : l.Nodup) (ord : Ordered l.toFinset) :
    (eval j l:ℝ)=value l.toFinset j := by
  induction j generalizing l with
  | zero => rw [eval,at_zero _ ord]; norm_num
  | succ j outer =>
    induction l with
    | nil => rw [eval_nil,List.toFinset_nil,empty_succ]; norm_num
    | cons q l inner =>
      have fresh : q∉l.toFinset := fun h => (List.nodup_cons.mp simplicity).1 (List.mem_toFinset.mp h)
      have tail : Ordered l.toFinset := fun h mem => ord h (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp mem)))
      have reducedOrd : Ordered (cutList q l).toFinset := cutList_set q l ▸ cut_ordered q _
      have nd : (cutList q l).Nodup := List.nodup_dedup _
      rw [eval_cons,Int.cast_sub,inner (List.nodup_cons.mp simplicity).2 tail,outer (cutList q l) nd reducedOrd,cutList_set,List.toFinset_cons]
      exact (step q l.toFinset fresh (by simpa only [List.toFinset_cons] using ord) j).symm

/-- Replacing the geometric event set by any duplicate-free list of its canonical planes
is a checkable calculation of the codimension coefficient. -/
theorem evaluate [Fintype V] {E : Type*} (s t : E → V) (a : E → ℤ) (T : Finset E)
    (properP : ∀ i∈T,s i≠t i ∨ a i≠0) (l : List (Plane V)) (nodup : l.Nodup)
    (presents : l.toFinset=planes s t a T) (j : ℕ) :
    normalized (characteristic s t a T) (Fintype.card V) j = (eval j l:ℝ) := by
  rw [correct j l nodup (presents ▸ sorted s t a T),presents,polynomial_eq s t a T properP]; rfl

end SeatingPlaneEvaluator
end

section

open Finset SeatingPlacement SeatingCanonicalPlanes SeatingRods SeatingPlaneEvaluator SeatingAffineGraph SeatingRationalProfiles

namespace SeatingEnumerateRods

variable {D V : Type*} [LinearOrder V]

def collision (u v : Point V) : Option (Plane V) := if u.coordinate=v.coordinate then none
  else some (canon u.coordinate v.coordinate (u.offset-v.offset))

def sameLayer (L : List D) (p : D → Point V) : List (Plane V) := L.flatMap (fun i => L.filterMap (fun j => collision (p i) (p j)))

def build (L M : List D) (p q : D → Point V) : List (Plane V) :=
  (sameLayer L p ++ sameLayer L q ++ M.filterMap (fun i => collision (p i) (q i))).dedup

lemma collision_some (u v : Point V) (h : Plane V) : collision u v=some h ↔
    u.coordinate≠v.coordinate ∧ canon u.coordinate v.coordinate (u.offset-v.offset)=h := by
  unfold collision; split <;> simp_all

lemma sameLayer_mem (L : List D) (p : D → Point V) (h : Plane V) : h∈sameLayer L p ↔
    ∃ i∈L,∃ j∈L,(p i).coordinate≠(p j).coordinate ∧ canon (p i).coordinate (p j).coordinate ((p i).offset-(p j).offset)=h := by
  simp only [sameLayer,List.mem_flatMap,List.mem_filterMap,collision_some]

lemma build_nodup (L M : List D) (p q : D → Point V) : (build L M p q).Nodup := List.nodup_dedup _

open scoped Classical in
lemma toFinset_build [Fintype D] (P : Pattern D V) (L M : List D) (all : ∀ i,i∈L) (moves : ∀ i,i∈M ↔ i∈P.moving) :
    (build L M P.domain P.image).toFinset=planes (source P) (target P) (offset P) univ := by
  classical
  ext h
  simp only [List.mem_toFinset,build,List.mem_dedup,List.mem_append,sameLayer_mem,List.mem_filterMap,collision_some,
    mem_planes,mem_univ,true_and]
  constructor
  · rintro ((⟨i,_,j,_,ne,eq⟩|⟨i,_,j,_,ne,eq⟩)|⟨i,hi,ne,eq⟩)
    · have ij : i≠j := fun same => ne (congrArg (fun x => (P.domain x).coordinate) same)
      exact ⟨.inl (.inl ⟨(i,j),ij⟩),ne,eq⟩
    · have ij : i≠j := fun same => ne (congrArg (fun x => (P.image x).coordinate) same)
      exact ⟨.inl (.inr ⟨(i,j),ij⟩),ne,eq⟩
    · exact ⟨.inr ⟨i,(moves i).mp hi⟩,ne,eq⟩
  · rintro ⟨((ij|ij)|i),ne,eq⟩
    · exact Or.inl (Or.inl ⟨_,all _,_,all _,ne,eq⟩)
    · exact Or.inl (Or.inr ⟨_,all _,_,all _,ne,eq⟩)
    · exact Or.inr ⟨i.val,(moves i.val).mpr i.property,ne,eq⟩

open scoped Classical in
theorem actual_correct [Fintype D] [Fintype V] (P : Pattern D V) (L M : List D)
    (all : ∀ i,i∈L) (moves : ∀ i,i∈M ↔ i∈P.moving) (good : ∀ e,source P e≠target P e ∨ offset P e≠0) (j : ℕ) :
    normalized (SeatingPlacement.polynomial P) (Fintype.card V) j = (eval j (build L M P.domain P.image):ℝ) := by
  classical
  apply evaluate (source P) (target P) (offset P) univ (fun e _ => good e) _ (build_nodup ..) _ j
  exact toFinset_build P L M all moves

open SeatingUnitPlanes

variable {r c : ℕ}

def rods (r : ℕ) (w : Fin c → ℕ) : List (Index (Fin r) (Fin c) w) :=
  (List.finRange c).flatMap fun i => (List.finRange (w i+1)).map (fun t => Sum.inr ⟨i,t⟩)

def vertices (r : ℕ) (w : Fin c → ℕ) : List (Index (Fin r) (Fin c) w) :=
  (List.finRange r).map Sum.inl ++ rods r w

lemma mem_rods (w : Fin c → ℕ) (i : Fin c) (t : Fin (w i+1)) : (Sum.inr ⟨i,t⟩)∈rods r w :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨t,List.mem_finRange _,rfl⟩⟩

lemma all_vertices (w : Fin c → ℕ) (i : Index (Fin r) (Fin c) w) : i∈vertices r w := by
  rcases i with i|⟨i,t⟩
  · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
  · exact List.mem_append.mpr (Or.inr (mem_rods w i t))

lemma active_rods (w : Fin c → ℕ) (s : Fin c→Bool) (i : Index (Fin r) (Fin c) w) :
    i∈rods r w ↔ i∈(pattern (Fin r) w s).moving := by
  rcases i with i|⟨i,t⟩
  · simp [rods,pattern]
  · simp [mem_rods,pattern]

def arrangement (r : ℕ) (w : Fin c → ℕ) (s : Fin c → Bool) : List (Plane (Seat r c)) :=
  @build _ _ (seatOrder r c) (vertices r w) (rods r w) (domain (Fin r) w) (imagePt (Fin r) w s)

def numerator (r : ℕ) (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) : ℤ :=
  @eval _ (seatOrder r c) j (arrangement r w s)

/-- Executable coefficient calculation for the actual two layers and fixed-point tests of
any finite signed run profile. All vertices, including interior run positions, are enumerated. -/
theorem numerator_correct (r : ℕ) (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :
    normalized (SeatingPlacement.polynomial (pattern (Fin r) w s)) (Fintype.card (Coord (Fin r) (Fin c))) j =
      (numerator r w s j:ℝ) := by
  exact @actual_correct _ _ (seatOrder r c) _ _ (pattern (Fin r) w s) (vertices r w) (rods r w)
    (all_vertices w) (active_rods w s) (proper w s) j

end SeatingEnumerateRods
end

section

open Finset SeatingPlacement SeatingRods SeatingEnumerateRods SeatingDenominatorJets

namespace SeatingExactJet

/-- Forty-eight clears the three denominators in the falling-factorial series. -/
def scaled (v : ℤ) (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 48*a 0
  | 1 => 48*a 1+24*v*(v-1)*a 0
  | 2 => 48*a 2+24*v*(v-1)*a 1+2*v*(v-1)*(v+1)*(3*v-2)*a 0
  | _+3 => 48*a 3+24*v*(v-1)*a 2+2*v*(v-1)*(v+1)*(3*v-2)*a 1+
      v^2*(v-1)^2*(v+1)*(v+2)*a 0

theorem scaled_correct (v j : ℕ) (a : ℕ → ℤ) (hj : j≤3) :
    (scaled v a j:ℝ)=48*SeatingProfileSeries.divided (fun h => (a h:ℝ)) v j := by
  obtain ⟨h0,h1,h2,h3⟩ := three (fun h => (a h:ℝ)) v
  interval_cases j <;> simp [scaled,h0,h1,h2,h3,first,second,third] <;> ring

def compute (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :=
  scaled (r+(∑ i,w i)+c : ℕ) (numerator r w s) j

/-- The integer program evaluates each of the four lowest normalized coefficients of the
actual signed profile. It also permits independent finite calculation in the kernel. -/
theorem correct (r c : ℕ) (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) (hj : j≤3) :
    (compute r w s j:ℝ)=48*jet (pattern (Fin r) w s) j := by
  unfold compute jet
  rw [funext (numerator_correct r w s)]
  rw [index_card,Fintype.card_fin,Fintype.card_fin,scaled_correct _ _ _ hj]

end SeatingExactJet
end

section

namespace SeatingFastUnique

variable {A : Type*}

def put (b k : ℕ) := b ||| (1 <<< k)

lemma test_put (b i j : ℕ) : (put b i).testBit j = (b.testBit j || decide (i=j)) := by
  rw [put,Nat.testBit_or]
  congr 1
  rw [Nat.shiftLeft_eq,one_mul]
  by_cases h : i=j
  · subst j; simp
  · simp [Nat.testBit_two_pow_of_ne, h, Ne.symm h]

def unique (key : A → ℕ) : ℕ → List A → List A
  | _,[] => []
  | b,x::xs => if b.testBit (key x) then unique key b xs
    else x::unique key (put b (key x)) xs

lemma mem_unique (key : A → ℕ) (hk : Function.Injective key) (x : A) (b : ℕ) (l : List A) :
    x∈unique key b l ↔ x∈l ∧ b.testBit (key x)=false := by
  induction l generalizing b with
  | nil => simp [unique]
  | cons y l ih =>
    by_cases same : x=y
    · subst y
      cases he : b.testBit (key x) <;> simp [unique,he,ih,test_put]
    · have key_ne : key y≠key x := fun h => same (hk h).symm
      cases he : b.testBit (key y) <;> simp [unique,he,ih,test_put,same,key_ne]

lemma nodup (key : A → ℕ) (hk : Function.Injective key) (b : ℕ) (l : List A) : (unique key b l).Nodup := by
  induction l generalizing b with
  | nil => simp [unique]
  | cons x l ih =>
    cases h : b.testBit (key x) <;> simp [unique,h,List.nodup_cons,ih,mem_unique key hk,test_put]

end SeatingFastUnique
end

section

open SeatingUnitPlanes SeatingCanonicalPlanes

namespace SeatingPlaneKeys

def intKey : ℤ → ℕ
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1

lemma intKey_inj : Function.Injective intKey := by
  rintro (a|a) (b|b) h <;> simp [intKey] at h ⊢ <;> omega

lemma low (r c : ℕ) (x : Seat r c) : number x<r+2*c := by
  rcases x with x|⟨y,b⟩
  · have := x.isLt; simp [number]; omega
  · have := y.isLt; cases b <;> simp [number,Bool.toNat] <;> omega

lemma digits {n a b a' b' : ℕ} (ha : a<n) (hc : a'<n) (eq : a+n*b=a'+n*b') : a=a' ∧ b=b' := by
  have m := congrArg (fun x => x%n) eq
  have d := congrArg (fun x => x/n) eq
  have hn : 0<n := by omega
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc] at m
  simp only [Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hc,Nat.zero_add] at d
  exact ⟨m,d⟩

def key {r c : ℕ} (h : Plane (Seat r c)) :=
  number (left h)+(r+2*c)*(number (right h)+(r+2*c)*intKey (bias h))

lemma injective {r c : ℕ} : Function.Injective (@key r c) := by
  rintro ⟨a,b,z⟩ ⟨a',b',z'⟩ h
  obtain ⟨ha,rest⟩ := digits (low r c a) (low r c a') h
  obtain ⟨hb,hz⟩ := digits (low r c b) (low r c b') rest
  exact Prod.ext (number_inj ha) (Prod.ext (number_inj hb) (intKey_inj hz))

end SeatingPlaneKeys
end

section

open Finset SeatingCanonicalPlanes SeatingDeletionJets SeatingAffineGraph SeatingRationalProfiles SeatingFastUnique
open SeatingPlaneEvaluator

namespace SeatingBitEvaluator

variable {V : Type*} [LinearOrder V]

def restrictList (key : Plane V → ℕ) (q : Plane V) (l : List (Plane V)) :=
  unique key 0 (l.filterMap (reduced q))

lemma same (key : Plane V → ℕ) (hk : Function.Injective key) (q : Plane V) (l : List (Plane V)) :
    (restrictList key q l).toFinset=cut q l.toFinset := by
  rw [←cutList_set]
  ext g
  simp [restrictList,mem_unique key hk,cutList]

def fold (key : Plane V → ℕ) (prev : List (Plane V) → ℤ) : List (Plane V) → ℤ
  | [] => 0
  | q::qs => fold key prev qs-prev (restrictList key q qs)

def fast (key : Plane V → ℕ) : ℕ → List (Plane V) → ℤ
  | 0 => fun _ => 1
  | 1 => fun qs => -(qs.length:ℤ)
  | j+2 => fold key (fast key (j+1))

lemma nil' (key : Plane V → ℕ) (j : ℕ) : fast key (j+1) []=0 := by cases j <;> rfl

lemma cons' (key : Plane V → ℕ) (j : ℕ) (q : Plane V) (qs : List (Plane V)) :
    fast key (j+1) (q::qs)=fast key (j+1) qs - fast key j (restrictList key q qs) := by
  cases j with
  | zero => simp [fast]; omega
  | succ j => rfl

theorem correct [Fintype V] (key : Plane V → ℕ) (hk : Function.Injective key) (j : ℕ)
    (l : List (Plane V)) (simplicity : l.Nodup) (ord : Ordered l.toFinset) :
    (fast key j l:ℝ)=value l.toFinset j := by
  induction j generalizing l with
  | zero => rw [fast,at_zero _ ord]; norm_num
  | succ j outer =>
    induction l with
    | nil => rw [nil',List.toFinset_nil,empty_succ]; norm_num
    | cons q l inner =>
      have fresh : q∉l.toFinset := fun h => (List.nodup_cons.mp simplicity).1 (List.mem_toFinset.mp h)
      have tail : Ordered l.toFinset := fun h mem => ord h (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp mem)))
      have reducedOrd : Ordered (restrictList key q l).toFinset := same key hk q l ▸ cut_ordered q _
      have nd : (restrictList key q l).Nodup := SeatingFastUnique.nodup key hk _ _
      rw [cons',Int.cast_sub,inner (List.nodup_cons.mp simplicity).2 tail,outer (restrictList key q l) nd reducedOrd,same key hk,List.toFinset_cons]
      exact (step q l.toFinset fresh (by simpa only [List.toFinset_cons] using ord) j).symm

theorem agrees [Fintype V] (key : Plane V → ℕ) (hk : Function.Injective key) (j : ℕ)
    (l : List (Plane V)) (nd : l.Nodup) (ord : Ordered l.toFinset) : fast key j l=eval j l := by
  exact_mod_cast (correct key hk j l nd ord).trans (SeatingPlaneEvaluator.correct j l nd ord).symm

end SeatingBitEvaluator
end

section

open Finset SeatingPlacement SeatingRods SeatingEnumerateRods SeatingUnitPlanes SeatingPlaneKeys SeatingExactJet
open SeatingDeletionJets SeatingCanonicalPlanes

namespace SeatingFastJet

open scoped Classical in
theorem arrangement_agrees {D V : Type*} [LinearOrder V] [Fintype D] [Fintype V] (P : Pattern D V)
    (k : Plane V → ℕ) (hk : Function.Injective k) (L M : List D) (all : ∀ i,i∈L) (moves : ∀ i,i∈M ↔ i∈P.moving)
    (j : ℕ) : SeatingBitEvaluator.fast k j (build L M P.domain P.image)=SeatingPlaneEvaluator.eval j (build L M P.domain P.image) := by
  apply SeatingBitEvaluator.agrees k hk j _ (build_nodup ..)
  rw [toFinset_build P L M all moves]; exact sorted _ _ _ _

def fastNum (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) : ℤ :=
  @SeatingBitEvaluator.fast _ (seatOrder r c) key j (arrangement r w s)

lemma num_eq (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :
    fastNum r w s j=numerator r w s j :=
  @arrangement_agrees _ _ (seatOrder r c) _ _ (pattern (Fin r) w s) key injective
    (vertices r w) (rods r w) (all_vertices w) (active_rods w s) j

def compute (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :=
  scaled (r+(∑ i,w i)+c : ℕ) (fastNum r w s) j

theorem correct (r c : ℕ) (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) (hj : j≤3) :
    (compute r w s j:ℝ)=48*jet (pattern (Fin r) w s) j := by
  unfold compute; rw [funext (num_eq r w s)]; exact SeatingExactJet.correct r c w s j hj

end SeatingFastJet
end

section

open Finset SeatingExtraWidths

namespace SeatingFiniteWords

variable {A M : Type*} [Fintype A] [AddCommMonoid M]

def words (A : Type*) [Fintype A] {M : Type*} [AddCommMonoid M] :
    (n : ℕ) → ((Fin n → A) → M) → M
  | 0,F => F Fin.elim0
  | n+1,F => ∑ x : A,words A n (fun t => F (Fin.cons x t))

def consEquiv (A : Type*) (n : ℕ) : A×(Fin n → A) ≃ (Fin (n+1) → A) where
  toFun z := Fin.cons z.1 z.2
  invFun f := (f 0,Fin.tail f)
  left_inv z := by simp
  right_inv f := Fin.cons_self_tail f

theorem words_eq (n : ℕ) (F : (Fin n → A) → M) : words A n F=∑ w,F w := by
  induction n with
  | zero =>
    simp only [words,Fintype.sum_unique]
    congr 1
  | succ n ih =>
    simp only [words,ih]
    have eq := (consEquiv A n).sum_comp F
    simpa only [Fintype.sum_prod_type,consEquiv,Equiv.coe_fn_mk] using eq

variable {R : Type*} [Fintype R]

lemma small (d : ℕ) (w : R → ℕ) (h : w∈extras R d) (i : R) : w i<d+1 := by
  have b := single_le_sum (fun j (_ : j∈(univ : Finset R)) => Nat.zero_le (w j)) (mem_univ i)
  rw [(mem_extras w d).mp h] at b; omega

open scoped Classical in
theorem bounded_widths (d : ℕ) (F : (R → ℕ) → ℝ) :
    (∑ w∈extras R d,F w)=∑ a : R → Fin (d+1),if ∑ i,(a i).val=d then F (fun i => (a i).val) else 0 := by
  classical
  rw [←sum_filter]
  refine sum_bij' (fun w hw i => (⟨w i,small d w hw i⟩ : Fin (d+1)))
    (fun a _ i => (a i).val) ?_ ?_ ?_ ?_ ?_
  · intro w hw; exact mem_filter.mpr ⟨mem_univ _,(mem_extras _ _).mp hw⟩
  · intro a ha; exact (mem_extras _ _).mpr (mem_filter.mp ha).2
  · intro w _; rfl
  · intro a _; rfl
  · intros; rfl

end SeatingFiniteWords
end

section

open Finset SeatingFastJet SeatingFiniteWords SeatingProfileInterpolation SeatingProfileDegree SeatingExtraWidths
open SeatingSigns SeatingSubprofileDegree

namespace SeatingNumericSamples

def integer (d g r c : ℕ) :=
  words (Fin (d+1)) c (fun a =>
    if ∑ i,(a i).val=d then words Bool c (fun s => compute r (fun i => (a i).val+1) s g) else (0:ℤ))

theorem actual (d g r c : ℕ) (hg : g≤3) :
    values d g r c=(integer d g r c:ℝ)/(48*(2:ℝ)^c) := by
  apply (eq_div_iff (by positivity)).mpr
  unfold values profile
  rw [bounded_widths]
  unfold integer
  rw [words_eq,Int.cast_sum,Finset.sum_mul]
  apply sum_congr
  · ext a; simp
  intro a _
  by_cases h : ∑ i,(a i).val=d
  · simp only [if_pos h,mean,Fintype.card_fin,words_eq,Int.cast_sum]
    have eq (s : Fin c → Bool) : (compute r (fun i => (a i).val+1) s g:ℝ)=
        48*signed (Fin r) (Fin c) (width (fun i => (a i).val)) s g :=
      SeatingFastJet.correct r c (fun i => (a i).val+1) s g hg
    simp_rw [eq,←Finset.mul_sum]
    field_simp
    apply sum_congr _ (fun _ _ => rfl); ext s; simp
  · simp [h]

end SeatingNumericSamples
end

end

section

section

open Finset SeatingFactorialRectangle SeatingProfileInterpolation SeatingSplitPowerset SeatingBivariateNewton
open SeatingBivariateMoments SeatingCoefficientTransform SeatingNumericSamples

namespace SeatingTriangleTransform

noncomputable def triangle (f : ℕ → ℕ → ℝ) (m : ℕ) (x y : ℝ) :=
  ∑ j∈range (m+1),(∑ i∈range (m-j+1),mixed f i j*term x i)*term y j

theorem trim {f : ℕ → ℕ → ℝ} {m : ℕ} (h : Degree f m) (x y : ℝ) : transform f m x y=triangle f m x y := by
  unfold transform triangle secondWeights
  apply sum_congr rfl
  intro j hj
  congr 1
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ (Nat.sub_le _ _)))
  intro i _ ih
  have more : m < i+j := by simp [mem_range] at ih; omega
  simp [vanish h more]

noncomputable def table (d g r c : ℕ) := (integer d g r c:ℝ)/(48*(2:ℝ)^c)

theorem contribution_table (d g : ℕ) (hg : g≤3) : contribution d g=(-1:ℝ)^d*
    triangle (table d g) (d+2*g) (-1) (-2) := by
  unfold contribution
  rw [trim (bounded d g hg)]
  have eq : values d g=table d g := funext (fun r => funext (fun c => actual d g r c hg))
  rw [eq]

end SeatingTriangleTransform
end

section

open Finset SeatingFactorialRectangle SeatingSplitPowerset SeatingTriangleTransform SeatingNumericSamples
open SeatingCoefficientTransform

namespace SeatingRationalTable

def qTerm (x : ℤ) (i : ℕ) : ℚ := (x:ℚ)^i/(i.factorial:ℚ)
def qValue (w : ℕ → ℕ → ℤ) (r c : ℕ) : ℚ := (w r c:ℚ)/(48*(2:ℚ)^c)
def qMixed (w : ℕ → ℕ → ℤ) (i j : ℕ) : ℚ :=
  ∑ r∈range (i+1),∑ c∈range (j+1),(i.choose r:ℚ)*(j.choose c:ℚ)*((-1:ℚ)^(i+j-(r+c))*qValue w r c)
def qTriangle (w : ℕ → ℕ → ℤ) (m : ℕ) : ℚ :=
  ∑ j∈range (m+1),(∑ i∈range (m-j+1),qMixed w i j*qTerm (-1) i)*qTerm (-2) j

lemma cast_triangle (w : ℕ → ℕ → ℤ) (m : ℕ) :
    (qTriangle w m:ℝ)=triangle (fun r c => (w r c:ℝ)/(48*2^c)) m (-1) (-2) := by
  simp [qTriangle,qMixed,qTerm,qValue,triangle,mixed,term]

lemma congr_triangle (f g : ℕ → ℕ → ℝ) (m : ℕ) (hf : ∀ r c,r+c ≤ m → f r c=g r c) (x y : ℝ) :
    triangle f m x y=triangle g m x y := by
  unfold triangle
  apply sum_congr rfl; intro j hj
  apply congrArg (fun z => z*term y j)
  apply sum_congr rfl; intro i hi
  apply congrArg (fun z => z*term x i)
  unfold mixed
  apply sum_congr rfl; intro r hr
  apply sum_congr rfl; intro c hc
  rw [hf r c (by simp only [mem_range] at hj hi hr hc; omega)]

/-- A triangular table only needs checking at the entries that occur in the transform. All
subsequent arithmetic is exact rational computation. -/
theorem closed (d g : ℕ) (hg : g≤3) (w : ℕ → ℕ → ℤ)
    (hw : ∀ r c,r+c≤d+2*g → integer d g r c=w r c) :
    contribution d g=(((-1:ℚ)^d*qTriangle w (d+2*g):ℚ):ℝ) := by
  rw [contribution_table d g hg,Rat.cast_mul,Rat.cast_pow,cast_triangle]
  norm_num only [Rat.cast_neg,Rat.cast_one]
  congr 1
  apply congr_triangle
  intro r c hc; unfold table; rw [hw r c hc]

end SeatingRationalTable
end

section

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_0_0 : SeatingNumericSamples.integer 0 2 0 0 = 0 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_0_1 : SeatingNumericSamples.integer 0 2 0 1 = -48 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_1_0 : SeatingNumericSamples.integer 0 2 1 0 = 0 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_0_2 : SeatingNumericSamples.integer 0 2 0 2 = 48 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_1_1 : SeatingNumericSamples.integer 0 2 1 1 = -144 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_2_0 : SeatingNumericSamples.integer 0 2 2 0 = 0 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_0_3 : SeatingNumericSamples.integer 0 2 0 3 = 4320 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_1_2 : SeatingNumericSamples.integer 0 2 1 2 = 1584 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_2_1 : SeatingNumericSamples.integer 0 2 2 1 = -48 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_3_0 : SeatingNumericSamples.integer 0 2 3 0 = 0 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_0_4 : SeatingNumericSamples.integer 0 2 0 4 = 41088 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_1_3 : SeatingNumericSamples.integer 0 2 1 3 = 19296 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_2_2 : SeatingNumericSamples.integer 0 2 2 2 = 5424 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_3_1 : SeatingNumericSamples.integer 0 2 3 1 = 240 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_0_2_4_0 : SeatingNumericSamples.integer 0 2 4 0 = 0 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_1_1_0_0 : SeatingNumericSamples.integer 1 1 0 0 = 0 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_1_1_0_1 : SeatingNumericSamples.integer 1 1 0 1 = 96 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_1_1_1_0 : SeatingNumericSamples.integer 1 1 1 0 = 0 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_1_1_0_2 : SeatingNumericSamples.integer 1 1 0 2 = -576 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_1_1_1_1 : SeatingNumericSamples.integer 1 1 1 1 = -192 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_1_1_2_0 : SeatingNumericSamples.integer 1 1 2 0 = 0 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_1_1_0_3 : SeatingNumericSamples.integer 1 1 0 3 = -6912 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_1_1_1_2 : SeatingNumericSamples.integer 1 1 1 2 = -2496 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_1_1_2_1 : SeatingNumericSamples.integer 1 1 2 1 = -480 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_1_1_3_0 : SeatingNumericSamples.integer 1 1 3 0 = 0 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_0_0_0 : SeatingNumericSamples.integer 2 0 0 0 = 0 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_0_0_1 : SeatingNumericSamples.integer 2 0 0 1 = 96 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_0_1_0 : SeatingNumericSamples.integer 2 0 1 0 = 0 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_0_0_2 : SeatingNumericSamples.integer 2 0 0 2 = 576 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_0_1_1 : SeatingNumericSamples.integer 2 0 1 1 = 96 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_0_2_0 : SeatingNumericSamples.integer 2 0 2 0 = 0 := by decide

end SeatingCertifiedSamples
end

section

open Finset SeatingCoefficientTransform SeatingRationalTable SeatingCertifiedSamples

namespace SeatingSecondCorrection

def values0 : ℕ → ℕ → ℤ
  | 0,0 => 0
  | 0,1 => -48
  | 1,0 => 0
  | 0,2 => 48
  | 1,1 => -144
  | 2,0 => 0
  | 0,3 => 4320
  | 1,2 => 1584
  | 2,1 => -48
  | 3,0 => 0
  | 0,4 => 41088
  | 1,3 => 19296
  | 2,2 => 5424
  | 3,1 => 240
  | 4,0 => 0
  | _,_ => 0

lemma checked0 (r c : ℕ) (h : r+c≤0+2*2) : SeatingNumericSamples.integer 0 2 r c=values0 r c := by
  have hr : r≤4 := by omega
  interval_cases r
  · have hc : c≤4 := by omega
    interval_cases c
    · exact s_0_2_0_0
    · exact s_0_2_0_1
    · exact s_0_2_0_2
    · exact s_0_2_0_3
    · exact s_0_2_0_4
  · have hc : c≤3 := by omega
    interval_cases c
    · exact s_0_2_1_0
    · exact s_0_2_1_1
    · exact s_0_2_1_2
    · exact s_0_2_1_3
  · have hc : c≤2 := by omega
    interval_cases c
    · exact s_0_2_2_0
    · exact s_0_2_2_1
    · exact s_0_2_2_2
  · have hc : c≤1 := by omega
    interval_cases c
    · exact s_0_2_3_0
    · exact s_0_2_3_1
  · have hc : c≤0 := by omega
    interval_cases c
    · exact s_0_2_4_0

set_option maxHeartbeats 1800000 in
theorem part0 : contribution 0 2=-(1/2) := by
  rw [closed 0 2 (by decide) values0 checked0]
  have eq : (-1:ℚ)^0*qTriangle values0 (0+2*2)=-(1/2) := by
    norm_num [qTriangle,qMixed,qValue,qTerm,values0,Finset.sum_range_succ,Nat.factorial,Nat.choose]
  rw [eq]; norm_num

def values1 : ℕ → ℕ → ℤ
  | 0,0 => 0
  | 0,1 => 96
  | 1,0 => 0
  | 0,2 => -576
  | 1,1 => -192
  | 2,0 => 0
  | 0,3 => -6912
  | 1,2 => -2496
  | 2,1 => -480
  | 3,0 => 0
  | _,_ => 0

lemma checked1 (r c : ℕ) (h : r+c≤1+2*1) : SeatingNumericSamples.integer 1 1 r c=values1 r c := by
  have hr : r≤3 := by omega
  interval_cases r
  · have hc : c≤3 := by omega
    interval_cases c
    · exact s_1_1_0_0
    · exact s_1_1_0_1
    · exact s_1_1_0_2
    · exact s_1_1_0_3
  · have hc : c≤2 := by omega
    interval_cases c
    · exact s_1_1_1_0
    · exact s_1_1_1_1
    · exact s_1_1_1_2
  · have hc : c≤1 := by omega
    interval_cases c
    · exact s_1_1_2_0
    · exact s_1_1_2_1
  · have hc : c≤0 := by omega
    interval_cases c
    · exact s_1_1_3_0

set_option maxHeartbeats 1800000 in
theorem part1 : contribution 1 1=2 := by
  rw [closed 1 1 (by decide) values1 checked1]
  have eq : (-1:ℚ)^1*qTriangle values1 (1+2*1)=2 := by
    norm_num [qTriangle,qMixed,qValue,qTerm,values1,Finset.sum_range_succ,Nat.factorial,Nat.choose]
  rw [eq]; norm_num

def values2 : ℕ → ℕ → ℤ
  | 0,0 => 0
  | 0,1 => 96
  | 1,0 => 0
  | 0,2 => 576
  | 1,1 => 96
  | 2,0 => 0
  | _,_ => 0

lemma checked2 (r c : ℕ) (h : r+c≤2+2*0) : SeatingNumericSamples.integer 2 0 r c=values2 r c := by
  have hr : r≤2 := by omega
  interval_cases r
  · have hc : c≤2 := by omega
    interval_cases c
    · exact s_2_0_0_0
    · exact s_2_0_0_1
    · exact s_2_0_0_2
  · have hc : c≤1 := by omega
    interval_cases c
    · exact s_2_0_1_0
    · exact s_2_0_1_1
  · have hc : c≤0 := by omega
    interval_cases c
    · exact s_2_0_2_0

set_option maxHeartbeats 1800000 in
theorem part2 : contribution 2 0=0 := by
  rw [closed 2 0 (by decide) values2 checked2]
  have eq : (-1:ℚ)^2*qTriangle values2 (2+2*0)=0 := by
    norm_num [qTriangle,qMixed,qValue,qTerm,values2,Finset.sum_range_succ,Nat.factorial,Nat.choose]
  rw [eq]; norm_num

theorem second : SeatingAllOrders.coefficient 2=3/2 := by
  rw [SeatingCoefficientTransform.coefficient 2 (by decide)]
  norm_num [Finset.sum_range_succ,part0,part1,part2]

end SeatingSecondCorrection
end

end

section

open Finset SeatingRationalTable

namespace SeatingFractionArithmetic

structure Fraction where
  top : ℤ
  bottom : ℕ
  pos : 0<bottom

def value (a : Fraction) : ℚ := (a.top:ℚ)/(a.bottom:ℚ)
def sum2 (a b : Fraction) : Fraction :=
  ⟨a.top*(b.bottom:ℤ)+b.top*(a.bottom:ℤ),a.bottom*b.bottom,Nat.mul_pos a.pos b.pos⟩
def product (a b : Fraction) : Fraction := ⟨a.top*b.top,a.bottom*b.bottom,Nat.mul_pos a.pos b.pos⟩
def zero : Fraction := ⟨0,1,by decide⟩

lemma add_value (a b : Fraction) : value (sum2 a b)=value a+value b := by
  have ha : (a.bottom:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt a.pos
  have hb : (b.bottom:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt b.pos
  simp only [value,sum2,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  field_simp <;> ring

lemma mul_value (a b : Fraction) : value (product a b)=value a*value b := by
  simp only [value,product,Int.cast_mul,Nat.cast_mul,div_mul_div_comm]

def addRange (f : ℕ → Fraction) : ℕ → Fraction
  | 0 => zero
  | n+1 => sum2 (addRange f n) (f n)

lemma add_range (f : ℕ → Fraction) (n : ℕ) : value (addRange f n)=∑ i∈range n,value (f i) := by
  induction n with
  | zero => simp [addRange,value,zero]
  | succ n ih => rw [addRange,add_value,ih,sum_range_succ]

def factor (z : ℤ) (i : ℕ) : Fraction := ⟨z^i,i.factorial,Nat.factorial_pos _⟩
def cell (w : ℕ → ℕ → ℤ) (i j r c : ℕ) : Fraction :=
  ⟨(i.choose r:ℤ)*(j.choose c:ℤ)*((-1:ℤ)^(i+j-(r+c))*w r c),48*2^c,by positivity⟩

lemma factor_value (z : ℤ) (i : ℕ) : value (factor z i)=qTerm z i := by simp [value,factor,qTerm]

lemma cell_value (w : ℕ → ℕ → ℤ) (i j r c : ℕ) : value (cell w i j r c)=
    (i.choose r:ℚ)*(j.choose c:ℚ)*((-1:ℚ)^(i+j-(r+c))*qValue w r c) := by
  simp [value,cell,qValue]; ring

def mixed (w : ℕ → ℕ → ℤ) (i j : ℕ) :=
  addRange (fun r => addRange (fun c => cell w i j r c) (j+1)) (i+1)

lemma mixed_value (w : ℕ → ℕ → ℤ) (i j : ℕ) : value (mixed w i j)=qMixed w i j := by
  simp [mixed,add_range,cell_value,qMixed]

def triangle (w : ℕ → ℕ → ℤ) (m : ℕ) :=
  addRange (fun j => product (addRange (fun i => product (mixed w i j) (factor (-1) i)) (m-j+1))
    (factor (-2) j)) (m+1)

lemma triangle_value (w : ℕ → ℕ → ℤ) (m : ℕ) : value (triangle w m)=qTriangle w m := by
  simp [triangle,add_range,mul_value,factor_value,mixed_value,qTriangle]

/-- Cross multiplication checks all the rational finite differences using only integers. -/
theorem certify (w : ℕ → ℕ → ℤ) (m : ℕ) (p : ℤ) (q : ℕ) (hq : 0<q)
    (check : (triangle w m).top*(q:ℤ)=p*((triangle w m).bottom:ℤ)) :
    qTriangle w m=(p:ℚ)/(q:ℚ) := by
  rw [←triangle_value,value]
  have a : ((triangle w m).bottom:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt (triangle w m).pos
  have b : (q:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt hq
  apply (div_eq_div_iff a b).mpr
  exact_mod_cast check

end SeatingFractionArithmetic

end

section

open SeatingAffineGraph SeatingCanonicalPlanes SeatingDeletionJets SeatingPlaneEvaluator SeatingBitEvaluator
open SeatingUnitPlanes SeatingPlaneKeys SeatingEnumerateRods SeatingFastUnique SeatingExactJet

namespace SeatingPackedNaturals

variable {r c : ℕ}

def tag (q : Plane (Seat r c)) : Plane ℕ := (number q.1,number q.2.1,q.2.2)

def natKey (n : ℕ) (q : Plane ℕ) := q.1+n*(q.2.1+n*intKey q.2.2)

lemma tagged_key (q : Plane (Seat r c)) : natKey (r+2*c) (tag q)=key q := rfl

lemma canon_tag (x y : Seat r c) (d : ℤ) : tag (@canon _ (seatOrder r c) x y d)=canon (number x) (number y) d := by
  unfold canon
  change tag (if number x≤number y then _ else _)=_
  split <;> rfl

lemma coord_tag (q : Plane (Seat r c)) (x : Seat r c) :
    number (@newCoord _ (seatOrder r c) q x)=newCoord (tag q) (number x) := by
  by_cases h : x=right q
  · subst x; simp [newCoord,tag,left,right]
  · change x≠q.2.1 at h
    have ne : number x≠number q.2.1 := fun e => h (number_inj e)
    simp [newCoord,h,tag,left,right,ne]

lemma bias_tag (q g : Plane (Seat r c)) : @newBias _ (seatOrder r c) q g=newBias (tag q) (tag g) := by
  by_cases a : g.2.1=q.2.1 <;> by_cases b : g.1=q.2.1 <;>
    simp [newBias,restricted,shift,left,right,bias,tag,number_inj.eq_iff,a,b]

lemma reduce_tag (q g : Plane (Seat r c)) :
    Option.map tag (@reduced _ (seatOrder r c) q g)=reduced (tag q) (tag g) := by
  let a := @newLeft _ (seatOrder r c) q g
  let b := @newRight _ (seatOrder r c) q g
  have la : number a=newLeft (tag q) (tag g) := coord_tag q (left g)
  have rb : number b=newRight (tag q) (tag g) := coord_tag q (right g)
  unfold reduced
  rw [←la,←rb,←bias_tag]
  by_cases h : a=b
  · have h' : number a=number b := congrArg number h
    dsimp only [a,b] at h
    simp only [if_pos h,if_pos h',Option.map_none]
  · have h' : number a≠number b := fun z => h (number_inj z)
    dsimp only [a,b] at h
    simp only [if_neg h,if_neg h',Option.map_some,canon_tag]
    rfl

lemma unique_map {A B : Type*} (f : A → B) (u : A → ℕ) (v : B → ℕ) (eq : ∀ x,v (f x)=u x)
    (mask : ℕ) (l : List A) : (unique u mask l).map f=unique v mask (l.map f) := by
  induction l generalizing mask with
  | nil => rfl
  | cons x l ih => cases h : mask.testBit (u x) <;> simp [unique,eq,h,ih]

lemma list_map (q : Plane (Seat r c)) (l : List (Plane (Seat r c))) :
    (l.filterMap (@reduced _ (seatOrder r c) q)).map tag=(l.map tag).filterMap (reduced (tag q)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : @reduced _ (seatOrder r c) q a with
    | none => have t := reduce_tag q a; rw [h] at t; simp [h,←t,ih]
    | some v => have t := reduce_tag q a; rw [h] at t; simp [h,←t,ih]

lemma map_cut (q : Plane (Seat r c)) (l : List (Plane (Seat r c))) :
    (@restrictList _ (seatOrder r c) key q l).map tag=restrictList (natKey (r+2*c)) (tag q) (l.map tag) := by
  unfold restrictList; rw [unique_map tag key (natKey (r+2*c)) tagged_key,list_map]

lemma fast_tag (j : ℕ) (l : List (Plane (Seat r c))) :
    @fast _ (seatOrder r c) key j l=fast (natKey (r+2*c)) j (l.map tag) := by
  induction j generalizing l with
  | zero => rfl
  | succ j outer =>
    induction l with
    | nil => simp [nil']
    | cons q l inner =>
      rw [List.map_cons,@cons' _ (seatOrder r c) key j q l,cons' (natKey (r+2*c)),inner,outer,map_cut]

def numerator (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :=
  fast (natKey (r+2*c)) j ((arrangement r w s).map tag)

def compute (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :=
  scaled (r+(∑ i,w i)+c : ℕ) (numerator r w s) j

lemma eq_compute (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :
    compute r w s j=SeatingFastJet.compute r w s j := by
  unfold compute SeatingFastJet.compute
  have h : numerator r w s=SeatingFastJet.fastNum r w s := funext fun h => (fast_tag h (arrangement r w s)).symm
  rw [h]

end SeatingPackedNaturals

end

section

open Finset

namespace SeatingRadixCount

variable {A B : Type*}

def mask (key : A → ℕ) : List A → ℕ
  | [] => 0
  | x::xs => (1 <<< (8*key x)) ||| mask key xs

lemma bits (key : A → ℕ) (l : List A) (i : ℕ) :
    (mask key l).testBit i=true ↔ ∃ x∈l,8*key x=i := by
  induction l with
  | nil => simp [mask]
  | cons x l ih =>
    simp only [mask,Nat.testBit_or,Bool.or_eq_true,List.mem_cons]
    have one : (1 <<< (8*key x)).testBit i=true ↔ 8*key x=i := by
      rw [Nat.shiftLeft_eq,one_mul]
      by_cases h : 8*key x=i
      · subst i; simp
      · simp [Nat.testBit_two_pow_of_ne,h]
    rw [one,ih]
    constructor
    · rintro (h|⟨y,hy,h⟩)
      · exact ⟨x,Or.inl rfl,h⟩
      · exact ⟨y,Or.inr hy,h⟩
    · rintro ⟨y,eq|hy,h⟩
      · subst y; exact Or.inl h
      · exact Or.inr ⟨y,hy,h⟩

lemma encoded [DecidableEq A] (key : A → ℕ) (hk : Function.Injective key) (l : List A) :
    mask key l=∑ x∈l.toFinset,2^(8*key x) := by
  let m := mask key l
  have eq : m.bitIndices.toFinset=l.toFinset.image (fun x => 8*key x) := by
    ext i; simp only [m,List.mem_toFinset,Nat.mem_bitIndices,bits,mem_image]
  calc
    _ = (m.bitIndices.map (fun i => 2^i)).sum := (Nat.sum_map_two_pow_bitIndices m).symm
    _ = ∑ i∈m.bitIndices.toFinset,2^i := (List.sum_toFinset _ Nat.bitIndices_nodup).symm
    _ = _ := by
      rw [eq]; apply sum_image; intro a _ b _ same; change 8*key a=8*key b at same; apply hk; omega

lemma each (i : ℕ) : 2^(8*i) ≡ 1 [MOD 255] := by
  rw [pow_mul]
  simpa using (show 2^8 ≡ 1 [MOD 255] by decide).pow i

lemma cardinal_mod [DecidableEq A] (key : A → ℕ) (S : Finset A) :
    (∑ x∈S,2^(8*key x)) ≡ S.card [MOD 255] := by
  induction S using Finset.induction_on with
  | empty => simpa using (Nat.ModEq.refl (n:=255) 0)
  | insert x S hx ih => rw [sum_insert hx,card_insert_of_notMem hx,Nat.add_comm S.card]; exact (each _).add ih

/-- In base 256 all occupied digits are one, so reduction modulo 255 counts distinct
occupied cells in one integer operation whenever fewer than 255 cells occur. -/
theorem count [DecidableEq A] (key : A → ℕ) (hk : Function.Injective key) (l : List A) (short : l.length<255) :
    mask key l % 255=l.toFinset.card := by
  rw [encoded key hk]
  exact Eq.trans (cardinal_mod key l.toFinset) (Nat.mod_eq_of_lt (l.toFinset_card_le.trans_lt short))

lemma mask_map (f : A → B) (k : A → ℕ) (v : B → ℕ) (eq : ∀ x,v (f x)=k x) (l : List A) :
    mask v (l.map f)=mask k l := by induction l <;> simp_all [mask]

end SeatingRadixCount

end

section

open SeatingFastUnique SeatingPlaneEvaluator SeatingCanonicalPlanes SeatingBitEvaluator SeatingRadixCount
open SeatingPackedNaturals SeatingUnitPlanes SeatingPlaneKeys SeatingExactJet SeatingEnumerateRods

namespace SeatingRadixJets

variable {V : Type*} [LinearOrder V]

def two (key : Plane V → ℕ) : List (Plane V) → ℤ
  | [] => 0
  | q::qs => two key qs+((mask key (qs.filterMap (reduced q))%255:ℕ):ℤ)

def three (key : Plane V → ℕ) : List (Plane V) → ℤ
  | [] => 0
  | q::qs => three key qs-two key (restrictList key q qs)

lemma length_unique {A : Type*} (key : A → ℕ) (b : ℕ) (l : List A) : (unique key b l).length≤l.length := by
  induction l generalizing b with
  | nil => simp [unique]
  | cons x xs ih =>
    cases h : b.testBit (key x) <;> simp only [unique,h,Bool.false_eq_true,if_false,if_true,List.length_cons]
    · exact Nat.succ_le_succ (ih _)
    · exact (ih _).trans (Nat.le_succ _)

lemma size_restrict (key : Plane V → ℕ) (hk : Function.Injective key) (q : Plane V) (l : List (Plane V)) :
    (restrictList key q l).length=(l.filterMap (reduced q)).toFinset.card := by
  unfold restrictList
  rw [←List.toFinset_card_of_nodup (SeatingFastUnique.nodup key hk 0 (l.filterMap (reduced q)))]
  congr 1; ext x; simp [mem_unique key hk]

lemma two_eq (key : Plane V → ℕ) (hk : Function.Injective key) (l : List (Plane V)) (h : l.length<255) :
    two key l=fast key 2 l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have short : l.length<255 := by simp only [List.length_cons] at h; omega
    rw [two,show 2=1+1 by decide,cons',ih short,count key hk _ ((List.length_filterMap_le _ _).trans_lt short)]
    simp only [fast,sub_neg_eq_add,size_restrict key hk]

lemma three_eq (key : Plane V → ℕ) (hk : Function.Injective key) (l : List (Plane V)) (h : l.length<255) :
    three key l=fast key 3 l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have short : l.length<255 := by simp only [List.length_cons] at h; omega
    have small : (restrictList key q l).length<255 :=
      (length_unique key 0 _).trans_lt ((List.length_filterMap_le _ _).trans_lt short)
    rw [three,show 3=2+1 by decide,cons',ih short,two_eq key hk _ small]

variable {r c : ℕ}

lemma two_tag (l : List (Plane (Seat r c))) :
    @two _ (seatOrder r c) key l=two (natKey (r+2*c)) (l.map tag) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [List.map_cons,two,ih,←list_map,mask_map tag key (natKey (r+2*c)) tagged_key]

lemma three_tag (l : List (Plane (Seat r c))) :
    @three _ (seatOrder r c) key l=three (natKey (r+2*c)) (l.map tag) := by
  induction l with
  | nil => rfl
  | cons q l ih => rw [List.map_cons,@three.eq_2 _ (seatOrder r c),three.eq_2,ih,two_tag,map_cut]

def num (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :=
  let l := (arrangement r w s).map tag
  if l.length<255 then match j with
    | 2 => two (natKey (r+2*c)) l
    | 3 => three (natKey (r+2*c)) l
    | j => fast (natKey (r+2*c)) j l
  else fast (natKey (r+2*c)) j l

theorem num_eq (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :
    num r w s j=SeatingFastJet.fastNum r w s j := by
  let l := arrangement r w s
  unfold num SeatingFastJet.fastNum
  change (if (l.map tag).length<255 then _ else _)=_
  by_cases h : l.length<255
  · rw [if_pos (by simpa using h)]
    rcases j with _|_|_|_|j
    · exact (fast_tag 0 l).symm
    · exact (fast_tag 1 l).symm
    · exact (two_tag l).symm.trans (@two_eq _ (seatOrder r c) key injective l h)
    · exact (three_tag l).symm.trans (@three_eq _ (seatOrder r c) key injective l h)
    · exact (fast_tag _ l).symm
  · rw [if_neg (by simpa using h)]; exact (fast_tag _ l).symm

def compute (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :=
  scaled (r+(∑ i,w i)+c : ℕ) (num r w s) j

theorem compute_eq (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :
    compute r w s j=SeatingFastJet.compute r w s j := by unfold compute SeatingFastJet.compute; rw [funext (num_eq r w s)]

end SeatingRadixJets

end

section

open Finset SeatingFiniteWords

namespace SeatingMaskedSamples

def integer (d g r c : ℕ) :=
  words (Fin (d+1)) c (fun a => if ∑ i,(a i).val=d then
    words Bool c (fun s => SeatingRadixJets.compute r (fun i => (a i).val+1) s g) else (0:ℤ))

lemma same (d g r c : ℕ) : integer d g r c=SeatingNumericSamples.integer d g r c := by
  unfold integer SeatingNumericSamples.integer
  simp_rw [SeatingRadixJets.compute_eq]

end SeatingMaskedSamples

end

section

open Finset SeatingRodEquivalence SeatingRods SeatingFastJet
open scoped Classical

namespace SeatingSignOrbits

def weight {c : ℕ} (s : Fin c → Bool) := (univ.filter (fun i => s i=true)).card

def standard (c b : ℕ) (i : Fin c) := decide (i.val<b)

lemma wt_le {c : ℕ} (s : Fin c → Bool) : weight s≤c := by
  simpa [weight] using (univ.filter (fun i => s i=true)).card_le_univ

lemma card_pos {c : ℕ} (s : Fin c → Bool) : Fintype.card {i // s i=true}=weight s := by simp [weight,Fintype.card_subtype]

lemma standard_wt (c b : ℕ) (h : b≤c) : weight (standard c b)=b := by
  let e : {i // standard c b i=true} ≃ Fin b := {
    toFun := fun i => ⟨i.val.val,of_decide_eq_true i.property⟩
    invFun := fun i => ⟨⟨i.val,i.isLt.trans_le h⟩,decide_eq_true i.isLt⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [←card_pos,Fintype.card_congr e,Fintype.card_fin]

theorem exchange {c : ℕ} (s t : Fin c → Bool) (h : weight s=weight t) :
    ∃ e : Equiv.Perm (Fin c), t=s ∘ e := by
  let p (i : Fin c) := s i=true
  let q (i : Fin c) := t i=true
  have plus : Fintype.card (Subtype q)=Fintype.card (Subtype p) := (card_pos t).trans (h.symm.trans (card_pos s).symm)
  have minus : Fintype.card {i // ¬q i}=Fintype.card {i // ¬p i} := by simp only [Fintype.card_subtype_compl,plus]
  let a := Fintype.equivOfCardEq plus
  let b := Fintype.equivOfCardEq minus
  let e := (Equiv.sumCompl q).symm.trans ((Equiv.sumCongr a b).trans (Equiv.sumCompl p))
  refine ⟨e,funext fun i => ?_⟩
  obtain ⟨z,rfl⟩ := (Equiv.sumCompl q).surjective i
  change t ((Equiv.sumCompl q) z)=s (e ((Equiv.sumCompl q) z))
  simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply]
  cases z with
  | inl u =>
    simp only [Equiv.sumCongr_apply,Sum.map_inl,Equiv.sumCompl_apply_inl]
    exact u.property.trans (a u).property.symm
  | inr u =>
    simp only [Equiv.sumCongr_apply,Sum.map_inr,Equiv.sumCompl_apply_inr]
    have l : t u.val=false := Bool.eq_false_iff.mpr u.property
    have k : s (b u).val=false := Bool.eq_false_iff.mpr (b u).property
    exact l.trans k.symm

/-- Permuting equal-width single-edge rods leaves every coefficient of the profile fixed.
Evaluating the orientations in a canonical order requires only c+1 signed profiles. -/
lemma unit_sort (r c : ℕ) (s : Fin c → Bool) (j : ℕ) (hj : j≤3) :
    compute r (fun _ : Fin c => 1) s j=compute r (fun _ : Fin c => 1) (standard c (weight s)) j := by
  obtain ⟨e,he⟩ := exchange s (standard c (weight s)) (standard_wt _ _ (wt_le s)).symm
  have jets := jet_equiv (Equiv.refl (Fin r)) e (fun _ : Fin c => 1) s j
  have l := correct r c (fun _ : Fin c => 1) s j hj
  have k := correct r c (fun _ : Fin c => 1) (standard c (weight s)) j hj
  rw [he] at k
  have same : (compute r (fun _ : Fin c => 1) s j:ℝ)=(compute r (fun _ : Fin c => 1) (s ∘ e) j:ℝ) :=
    l.trans ((congrArg (fun x : ℝ => 48*x) jets).trans k.symm)
  rw [he]; exact_mod_cast same

end SeatingSignOrbits

end

section

open Finset SeatingFiniteWords SeatingSignOrbits

namespace SeatingOrderedSamples

lemma unit_excess (r c g : ℕ) : SeatingNumericSamples.integer 0 g r c=
    words Bool c (fun s => SeatingFastJet.compute r (fun _ => 1) s g) := by
  have z (a : Fin c → Fin (0+1)) (i : Fin c) : (a i).val=0 := by have := (a i).isLt; omega
  unfold SeatingNumericSamples.integer
  rw [words_eq]
  simp_rw [z]
  simp

/-- For the zero-excess profiles, a table indexed only by the number of positive signs
supplies a certificate for all orientations, including the empty family. -/
theorem certify (r c g : ℕ) (hg : g≤3) (W : ℕ→ℤ)
    (checked : ∀ b,b≤c → SeatingRadixJets.compute r (fun _ : Fin c => 1) (standard c b) g=W b) :
    SeatingNumericSamples.integer 0 g r c=words Bool c (fun s => W (weight s)) := by
  rw [unit_excess]
  apply congrArg (words Bool c)
  funext s
  rw [unit_sort r c s g hg,←SeatingRadixJets.compute_eq,checked _ (wt_le s)]

end SeatingOrderedSamples

end

section

open Finset SeatingPlacement SeatingRods SeatingEnumerateRods SeatingUnitPlanes SeatingPlaneKeys
open SeatingCanonicalPlanes SeatingDeletionJets SeatingBitEvaluator SeatingPackedNaturals SeatingRadixJets
open SeatingSignOrbits SeatingExactJet

namespace SeatingSharedBase

abbrev P := Plane ℕ

def own (r : ℕ) (q : P) : Bool := decide (r≤q.1 ∧ q.2.1=q.1+1 ∧ (q.1-r)%2=0)
def before (r n : ℕ) (q h : P) : Bool :=
  if own r q=own r h then decide (natKey n q≤natKey n h) else own r q

def putIn {A : Type*} (cmp : A → A → Bool) (x : A) : List A → List A
  | [] => [x]
  | y::ys => if cmp x y then x::y::ys else y::putIn cmp x ys

def canonical {A : Type*} (cmp : A → A → Bool) : List A → List A
  | [] => []
  | x::xs => putIn cmp x (canonical cmp xs)

lemma put_perm {A : Type*} (cmp : A → A → Bool) (x : A) (l : List A) : (putIn cmp x l).Perm (x::l) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    unfold putIn; split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y l)

lemma canonical_perm {A : Type*} (cmp : A → A → Bool) (l : List A) : (canonical cmp l).Perm l := by
  induction l with
  | nil => rfl
  | cons x l ih => exact (put_perm cmp x _).trans (List.Perm.cons x ih)

def ordered (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) :=
  canonical (fun q h => before r (r+2*c) (tag q) (tag h)) (arrangement r w s)

def raw (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) := (ordered r w s).map tag

open scoped Classical in
lemma reorder {D V : Type*} [LinearOrder V] [Fintype D] [Fintype V] (P : Pattern D V)
    (k : Plane V → ℕ) (hk : Function.Injective k) (L M : List D) (a : ∀ i,i∈L)
    (m : ∀ i,i∈M ↔ i∈P.moving) (cmp : Plane V → Plane V → Bool) (j : ℕ) :
    fast k j (build L M P.domain P.image)=fast k j (canonical cmp (build L M P.domain P.image)) := by
  let z := build L M P.domain P.image
  have perm := canonical_perm cmp z
  have eq : (canonical cmp z).toFinset=z.toFinset := by ext v; simp only [List.mem_toFinset]; exact perm.mem_iff
  have ord : Ordered z.toFinset := by
    dsimp only [z]; rw [toFinset_build P L M a m]; exact sorted _ _ _ _
  have nodup : z.Nodup := build_nodup ..
  have h0 := SeatingBitEvaluator.correct k hk j z nodup ord
  have h1 := SeatingBitEvaluator.correct k hk j (canonical cmp z) (perm.nodup_iff.mpr nodup) (eq ▸ ord)
  rw [eq] at h1
  exact_mod_cast h0.trans h1.symm

lemma reordered (r : ℕ) {c : ℕ} (w : Fin c → ℕ) (s : Fin c → Bool) (j : ℕ) :
    SeatingFastJet.fastNum r w s j=@fast _ (seatOrder r c) key j (ordered r w s) :=
  @reorder _ _ (seatOrder r c) _ _ (pattern (Fin r) w s) key SeatingPlaneKeys.injective (vertices r w)
    (rods r w) (all_vertices w) (active_rods w s) _ j

def corrections (n : ℕ) (base : List P) : List P → ℤ
  | [] => 0
  | q::qs => corrections n base qs+two (natKey n) (restrictList (natKey n) q (qs++base))

lemma three_split (n : ℕ) (headPlanes base : List P) :
    three (natKey n) (headPlanes++base)=three (natKey n) base-corrections n base headPlanes := by
  induction headPlanes with
  | nil => simp [corrections]
  | cons q l ih => simp only [List.cons_append,three,ih,corrections]; ring

def fromBase (n : ℕ) (headPlanes base : List P) (b : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => -((headPlanes.length+base.length:ℕ):ℤ)
  | 2 => two (natKey n) (headPlanes++base)
  | _+3 => b-corrections n base headPlanes

/-- The expensive cubic coefficient of the two disjoint layers of constraints can be
verified once and reused by every orientation of these rods. -/
theorem unit_value (r c : ℕ) (s : Fin c → Bool) (pre base : List P) (b : ℤ)
    (listed : raw r (fun _ : Fin c => 1) s=pre++base) (hsize : (pre++base).length<255)
    (hb : three (natKey (r+2*c)) base=b) :
    SeatingRadixJets.compute r (fun _ : Fin c => 1) s 3=scaled (r+2*c : ℕ) (fromBase (r+2*c) pre base b) 3 := by
  let w : Fin c → ℕ := fun _ => 1
  let l := ordered r w s
  have tagged : l.map tag=pre++base := listed
  have short : l.length<255 := by simpa [←tagged] using hsize
  have one' : SeatingFastJet.fastNum r w s 1=-((pre.length+base.length:ℕ):ℤ) := by
    rw [reordered]
    change -(l.length:ℤ)=_
    have len := congrArg List.length tagged
    simp only [List.length_map,List.length_append] at len; rw [len]
  have two' : SeatingFastJet.fastNum r w s 2=two (natKey (r+2*c)) (pre++base) := by
    rw [reordered,←@two_eq _ (seatOrder r c) key SeatingPlaneKeys.injective l short,two_tag,tagged]
  have three' : SeatingFastJet.fastNum r w s 3=b-corrections (r+2*c) base pre := by
    rw [reordered,←@three_eq _ (seatOrder r c) key SeatingPlaneKeys.injective l short,three_tag,tagged,three_split,hb]
  have zero' : SeatingFastJet.fastNum r w s 0=1 := rfl
  rw [SeatingRadixJets.compute_eq]
  unfold SeatingFastJet.compute
  have v : r+(∑ i : Fin c,w i)+c=r+2*c := by simp [w]; omega
  change scaled (r+(∑ i : Fin c,w i)+c : ℕ) (SeatingFastJet.fastNum r w s) 3=_
  rw [v]
  simp only [scaled,one',two',three',zero',fromBase]

end SeatingSharedBase

end

section

open Finset SeatingFiniteWords SeatingRodEquivalence SeatingSharedBase SeatingPackedNaturals
open SeatingBitEvaluator SeatingRadixJets SeatingUnitPlanes SeatingPlaneKeys SeatingExactJet

namespace SeatingSingleExtra

abbrev Shade := Fin 2 × Bool

def histogram {c : ℕ} (a : Fin c → Fin 2) (s : Fin c → Bool) (t : Shade) :=
  (univ.filter (fun i => (a i,s i)=t)).card

def lastExtra (c : ℕ) (i : Fin c) : Fin 2 := if i.val+1=c then 1 else 0

def signs (c b : ℕ) (positive : Bool) (i : Fin c) : Bool :=
  if i.val+1=c then positive else decide (i.val<b)

def longPositive {c : ℕ} (a : Fin c → Fin 2) (s : Fin c → Bool) :=
  decide (0<histogram a s (1,true))

def sameShape {c : ℕ} (a : Fin c → Fin 2) (s : Fin c → Bool) :=
  decide (∀ t : Shade,histogram a s t=
    histogram (lastExtra c) (signs c (histogram a s (0,true)) (longPositive a s)) t)

def errors (c : ℕ) :=
  words (Fin 2) c (fun a => if ∑ i,(a i).val=1 then
    words Bool c (fun s => if sameShape a s then (0:ℕ) else 1) else 0)

lemma shape {c : ℕ} (hc : errors c=0) (a : Fin c → Fin 2) (ha : ∑ i,(a i).val=1)
    (s : Fin c → Bool) : sameShape a s=true := by
  unfold errors at hc
  rw [words_eq,Finset.sum_eq_zero_iff] at hc
  have h := hc a (mem_univ _)
  rw [if_pos ha,words_eq,Finset.sum_eq_zero_iff] at h
  have e := h s (mem_univ _)
  by_contra hn
  simp [hn] at e

lemma exchange {c : ℕ} (a b : Fin c → Fin 2) (s t : Fin c → Bool)
    (h : ∀ v,histogram a s v=histogram b t v) :
    ∃ e : Equiv.Perm (Fin c),b=a ∘ e ∧ t=s ∘ e := by
  let x : Fin c → Shade := fun i => (a i,s i)
  let y : Fin c → Shade := fun i => (b i,t i)
  have sizes (v : Shade) :
      Fintype.card {i // y i=v}=Fintype.card {i // x i=v} := by
    simpa [Fintype.card_subtype,y,x,histogram] using (h v).symm
  let fibers (v : Shade) := Fintype.equivOfCardEq (sizes v)
  let e := Equiv.ofFiberEquiv fibers
  have same (i : Fin c) : x (e i)=y i := Equiv.ofFiberEquiv_map fibers i
  exact ⟨e,funext fun i => (congrArg Prod.fst (same i)).symm,
    funext fun i => (congrArg Prod.snd (same i)).symm⟩

lemma equivalent (r c : ℕ) (w : Fin c → ℕ) (s : Fin c → Bool)
    (e : Equiv.Perm (Fin c)) : SeatingFastJet.compute r w s 2=
    SeatingFastJet.compute r (w ∘ e) (s ∘ e) 2 := by
  have eq := jet_equiv (Equiv.refl (Fin r)) e w s 2
  have l := SeatingFastJet.correct r c w s 2 (by decide)
  have k := SeatingFastJet.correct r c (w ∘ e) (s ∘ e) 2 (by decide)
  exact_mod_cast l.trans ((congrArg (fun v : ℝ => 48*v) eq).trans k.symm)

def weighted {c : ℕ} (a : Fin c → Fin 2) (i : Fin c) := (a i).val+1

def tableSum (c : ℕ) (W : ℕ → Bool → ℤ) :=
  words (Fin 2) c (fun a => if ∑ i,(a i).val=1 then
    words Bool c (fun s => W (histogram a s (0,true)) (longPositive a s)) else 0)

/-- Relabeling by the four pairs of width and orientation removes all duplicates
among the profiles with exactly one extra edge. -/
theorem certify (r c : ℕ) (hc : errors c=0) (W : ℕ → Bool → ℤ)
    (checked : ∀ b,b≤c → ∀ z,SeatingRadixJets.compute r (weighted (lastExtra c)) (signs c b z) 2=W b z) :
    SeatingNumericSamples.integer 1 2 r c=tableSum c W := by
  unfold SeatingNumericSamples.integer tableSum
  apply congrArg (words (Fin 2) c)
  funext a
  by_cases ha : ∑ i,(a i).val=1
  · simp only [if_pos ha]
    apply congrArg (words Bool c)
    funext s
    let b := histogram a s (0,true)
    let z := longPositive a s
    have good := of_decide_eq_true (shape hc a ha s)
    obtain ⟨e,hw,hs⟩ := exchange a (lastExtra c) s (signs c b z) good
    have w : weighted (lastExtra c)=weighted a ∘ e := by rw [hw]; rfl
    have hb : b≤c := by simpa [b,histogram] using (univ.filter (fun i => (a i,s i)=((0:Fin 2),true))).card_le_univ
    change SeatingFastJet.compute r (weighted a) s 2=W b z
    rw [equivalent r c (weighted a) s e,←w,←hs,←SeatingRadixJets.compute_eq,checked _ hb]
  · simp only [if_neg ha]

/-- A literal list certificate is sufficient to evaluate the quadratic coefficient.
Its order is certified by raw, and the integer computation uses the packed residues. -/
theorem two_value (r c : ℕ) (w : Fin c → ℕ) (s : Fin c → Bool) (L : List P)
    (listed : raw r w s=L) (short : L.length<255) :
    SeatingRadixJets.compute r w s 2 =
    let v : ℤ := ((r+(∑ i,w i)+c : ℕ):ℤ)
    48*two (natKey (r+2*c)) L-24*v*(v-1)*(L.length:ℤ)+2*v*(v-1)*(v+1)*(3*v-2) := by
  let l := ordered r w s
  have map' : l.map tag=L := listed
  have sz : l.length<255 := by simpa [←map'] using short
  have one' : SeatingFastJet.fastNum r w s 1= -(L.length:ℤ) := by
    rw [reordered]; change -(l.length:ℤ)=_
    have eq := congrArg List.length map'; simp only [List.length_map] at eq; rw [eq]
  have two' : SeatingFastJet.fastNum r w s 2=two (natKey (r+2*c)) L := by
    rw [reordered,←@two_eq _ (seatOrder r c) key SeatingPlaneKeys.injective l sz,two_tag,map']
  have zero' : SeatingFastJet.fastNum r w s 0=1 := rfl
  rw [SeatingRadixJets.compute_eq]
  unfold SeatingFastJet.compute
  simp only [scaled,one',two',zero']; ring

end SeatingSingleExtra

end

section

open SeatingSingleExtra

namespace SeatingShapeCounts

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem c1 : errors 1=0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem c2 : errors 2=0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem c3 : errors 3=0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem c4 : errors 4=0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem c5 : errors 5=0 := by decide +kernel

end SeatingShapeCounts

end

section

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_0_0 : SeatingNumericSamples.integer 2 1 0 0 = 0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_0_1 : SeatingNumericSamples.integer 2 1 0 1 = 336 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_1_0 : SeatingNumericSamples.integer 2 1 1 0 = 0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_0_2 : SeatingNumericSamples.integer 2 1 0 2 = 576 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_1_1 : SeatingNumericSamples.integer 2 1 1 1 = -48 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_2_0 : SeatingNumericSamples.integer 2 1 2 0 = 0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_0_3 : SeatingNumericSamples.integer 2 1 0 3 = -8064 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_1_2 : SeatingNumericSamples.integer 2 1 1 2 = -2880 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_2_1 : SeatingNumericSamples.integer 2 1 2 1 = -432 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_3_0 : SeatingNumericSamples.integer 2 1 3 0 = 0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_0_4 : SeatingNumericSamples.integer 2 1 0 4 = -76800 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_1_3 : SeatingNumericSamples.integer 2 1 1 3 = -26496 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_2_2 : SeatingNumericSamples.integer 2 1 2 2 = -6336 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_3_1 : SeatingNumericSamples.integer 2 1 3 1 = -816 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_2_1_4_0 : SeatingNumericSamples.integer 2 1 4 0 = 0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_3_0_0_0 : SeatingNumericSamples.integer 3 0 0 0 = 0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_3_0_0_1 : SeatingNumericSamples.integer 3 0 0 1 = 96 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_3_0_1_0 : SeatingNumericSamples.integer 3 0 1 0 = 0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_3_0_0_2 : SeatingNumericSamples.integer 3 0 0 2 = 768 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_3_0_1_1 : SeatingNumericSamples.integer 3 0 1 1 = 96 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_3_0_2_0 : SeatingNumericSamples.integer 3 0 2 0 = 0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_3_0_0_3 : SeatingNumericSamples.integer 3 0 0 3 = 3840 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_3_0_1_2 : SeatingNumericSamples.integer 3 0 1 2 = 768 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_3_0_2_1 : SeatingNumericSamples.integer 3 0 2 1 = 96 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem s_3_0_3_0 : SeatingNumericSamples.integer 3 0 3 0 = 0 := by decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingCanonicalPlanes SeatingPlaneEvaluator SeatingDeletionJets SeatingAffineGraph SeatingRadixCount
open SeatingPackedNaturals SeatingRadixJets SeatingBitEvaluator SeatingSharedBase

namespace SeatingCachedMasks

abbrev Entry := P × ℕ

def digit (n : ℕ) (p : Option P) : ℕ :=
  match p with
  | none => 0
  | some q => 1 <<< (8*natKey n q)

def original (g : P) : Option P := if g.1=g.2.1 then none else some (canon g.1 g.2.1 g.2.2)

def cache (n : ℕ) (g : P) : Entry := (g,digit n (original g))

lemma untouched (q g : P) (l : g.1≠q.2.1) (r : g.2.1≠q.2.1) : reduced q g=original g := by
  simp [reduced,newLeft,newRight,newCoord,newBias,restricted,shift,original,left,right,bias,l,r]

def projected (n : ℕ) (q : P) (g : Entry) : ℕ :=
  if g.1.1=q.2.1 ∨ g.1.2.1=q.2.1 then digit n (reduced q g.1) else g.2

def maskFor (n : ℕ) (q : P) : List Entry → ℕ
  | [] => 0
  | g::gs => projected n q g ||| maskFor n q gs

lemma projected_cache (n : ℕ) (q g : P) : projected n q (cache n g)=digit n (reduced q g) := by
  change (if g.1=q.2.1 ∨ g.2.1=q.2.1 then _ else _)=_
  split
  · rfl
  · rename_i h
    rw [untouched q g (fun e => h (Or.inl e)) (fun e => h (Or.inr e))]; rfl

lemma masked (n : ℕ) (q : P) (l : List P) : maskFor n q (l.map (cache n))=
    mask (natKey n) (l.filterMap (reduced q)) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [List.map_cons,maskFor,projected_cache,ih]
    cases e : reduced q g <;> simp [List.filterMap_cons,e,digit,mask]

def pairSum (n : ℕ) : List Entry → ℤ
  | [] => 0
  | q::qs => pairSum n qs+((maskFor n q.1 qs%255:ℕ):ℤ)

def fastTwo (n : ℕ) (l : List P) := pairSum n (l.map (cache n))

lemma correct_two (n : ℕ) (l : List P) : fastTwo n l=two (natKey n) l := by
  unfold fastTwo
  induction l with
  | nil => rfl
  | cons q l ih => simp only [List.map_cons,pairSum,cache,ih,masked,two]

def fastThree (n : ℕ) : List P → ℤ
  | [] => 0
  | q::qs => fastThree n qs-fastTwo n (restrictList (natKey n) q qs)

lemma correct_three (n : ℕ) (l : List P) : fastThree n l=three (natKey n) l := by
  induction l with
  | nil => rfl
  | cons q l ih => rw [fastThree,three,ih,correct_two]

def fastCorrections (n : ℕ) (base : List P) : List P → ℤ
  | [] => 0
  | q::qs => fastCorrections n base qs+fastTwo n (restrictList (natKey n) q (qs++base))

lemma correct_corrections (n : ℕ) (base pre : List P) : fastCorrections n base pre=corrections n base pre := by
  induction pre with
  | nil => rfl
  | cons q l ih => rw [fastCorrections,corrections,ih,correct_two]

end SeatingCachedMasks

end

section

open SeatingCachedMasks SeatingCanonicalPlanes SeatingSharedBase SeatingPlaneEvaluator
open SeatingPackedNaturals SeatingBitEvaluator SeatingRadixJets

namespace SeatingPivotMasks

def hit (v : ℕ) (g : Entry) : Prop := g.1.1=v ∨ g.1.2.1=v
instance (v : ℕ) (g : Entry) : Decidable (hit v g) := inferInstanceAs (Decidable (_ ∨ _))

structure Bucket where
  stable : ℕ
  incident : List Entry
  total : ℤ

def scan (n v : ℕ) : List Entry → Bucket
  | [] => ⟨0,[],0⟩
  | q::qs =>
    let b := scan n v qs
    let score := if q.1.2.1=v then b.total+(((b.stable ||| maskFor n q.1 b.incident)%255:ℕ):ℤ) else b.total
    if hit v q then ⟨b.stable,q::b.incident,score⟩ else ⟨q.2 ||| b.stable,b.incident,score⟩

lemma scan_mask (n : ℕ) (q : P) (l : List Entry) :
    (scan n q.2.1 l).stable ||| maskFor n q (scan n q.2.1 l).incident=maskFor n q l := by
  induction l with
  | nil => simp [scan,maskFor]
  | cons g l ih =>
    by_cases h : hit q.2.1 g
    · have commute (a b c : ℕ) : a ||| (b ||| c)=b ||| (a ||| c) := by
        rw [←Nat.lor_assoc,Nat.lor_comm a b,Nat.lor_assoc]
      simp only [scan,if_pos h,maskFor]
      rw [commute]
      exact
        congrArg (fun x => projected n q g ||| x) ih
    · have hg : projected n q g=g.2 := if_neg h
      simpa only [scan,if_neg h,maskFor,hg,Nat.lor_assoc] using congrArg (fun x => g.2 ||| x) ih

def subsetTotal (n : ℕ) (p : ℕ → Bool) : List Entry → ℤ
  | [] => 0
  | q::qs => subsetTotal n p qs+(if p q.1.2.1 then ((maskFor n q.1 qs%255:ℕ):ℤ) else 0)

lemma scan_total (n v : ℕ) (l : List Entry) :
    (scan n v l).total=subsetTotal n (fun a => a==v) l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    by_cases e : q.1.2.1=v
    · subst v
      simp only [scan,subsetTotal,beq_self_eq_true,if_true,scan_mask,ih]
      split <;> rfl
    · have eb : (q.1.2.1==v)=false := by simpa using e
      simp only [scan,subsetTotal,eb,if_neg e,Bool.false_eq_true,if_false,add_zero,ih]
      split <;> rfl

def groups (n : ℕ) (l : List Entry) : ℕ → ℤ
  | 0 => 0
  | j+1 => groups n l j+(scan n j l).total

lemma split_subset (n j : ℕ) (l : List Entry) :
    subsetTotal n (fun a => decide (j≤a)) l=subsetTotal n (fun a => a==j) l+
      subsetTotal n (fun a => decide (j+1≤a)) l := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    simp only [subsetTotal,decide_eq_true_eq,beq_iff_eq,ih]
    rcases lt_trichotomy q.1.2.1 j with h|eq|h
    · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]; ring
    · rw [if_pos (by omega),if_pos eq,if_neg (by omega)]; ring
    · rw [if_pos (by omega),if_neg (by omega),if_pos (by omega)]; ring

lemma grouped (n j : ℕ) (l : List Entry) : groups n l j+subsetTotal n (fun a => decide (j≤a)) l=pairSum n l := by
  induction j with
  | zero =>
    simp only [groups,zero_add]
    induction l with
    | nil => rfl
    | cons q qs ih =>
      simp only [pairSum,subsetTotal,Nat.zero_le,decide_true,if_true] at ih ⊢
      rw [ih]
  | succ j ih => rw [groups,add_assoc,scan_total,←split_subset,ih]

/-- Once a pivot coordinate is fixed, all planes missing it contribute a single
shared mask throughout the contraction scan. -/
def pairs (n : ℕ) (l : List P) : ℤ :=
  let entries := l.map (cache n)
  groups n entries n+subsetTotal n (fun a => decide (n≤a)) entries

lemma correct (n : ℕ) (l : List P) : pairs n l=two (natKey n) l :=
  (grouped n n _).trans (correct_two n l)

def cubic (n : ℕ) : List P → ℤ
  | [] => 0
  | q::qs => cubic n qs-pairs n (restrictList (natKey n) q qs)

lemma cubic_eq (n : ℕ) (l : List P) : cubic n l=three (natKey n) l := by
  induction l <;> simp_all only [cubic,three,correct]

def delta (n : ℕ) (base : List P) : List P → ℤ
  | [] => 0
  | q::qs => delta n base qs+pairs n (restrictList (natKey n) q (qs++base))

lemma delta_eq (n : ℕ) (base pre : List P) : delta n base pre=corrections n base pre := by
  induction pre <;> simp_all only [delta,corrections,correct]

end SeatingPivotMasks

end

section

open SeatingSharedBase SeatingPackedNaturals SeatingRadixJets SeatingBitEvaluator SeatingExactJet
open SeatingPivotMasks

namespace SeatingPivotBlocks

def piece (n : ℕ) (base : List P) : ℕ → List P → ℤ
  | 0,_ => 0
  | _+1,[] => 0
  | k+1,q::qs => pairs n (restrictList (natKey n) q (qs++base))+piece n base k qs

lemma split (n : ℕ) (base l : List P) (k : ℕ) :
    delta n base l=piece n base k l+delta n base (l.drop k) := by
  induction k generalizing l with
  | zero => simp [piece]
  | succ k ih =>
    cases l with
    | nil => simp [delta,piece]
    | cons q qs =>
      simp only [piece,delta,List.drop_succ_cons]
      rw [ih qs]; ring

lemma window (n : ℕ) (base l : List P) (i k : ℕ) (a b : ℤ)
    (t : piece n base k (l.drop i)=a) (rest : delta n base (l.drop (i+k))=b) :
    delta n base (l.drop i)=a+b := by
  rw [split n base (l.drop i) k,t,List.drop_drop,rest]

lemma chunk {n : ℕ} {base l : List P} {i : ℕ} (k : ℕ) (a : ℤ) {b : ℤ}
    (rest : delta n base (l.drop (i+k))=b) (t : piece n base k (l.drop i)=a) :
    delta n base (l.drop i)=a+b := window n base l i k a b t rest

lemma last (n : ℕ) (base l : List P) (i : ℕ) (h : l.length ≤ i) : delta n base (l.drop i)=0 := by
  rw [List.drop_eq_nil_iff.mpr h]; rfl

lemma base_eq (n : ℕ) (l : List P) : three (natKey n) l= -delta n [] l := by
  induction l with
  | nil => simp [three,delta]
  | cons q qs ih =>
    simp only [three,delta,List.append_nil,SeatingPivotMasks.correct,ih]; ring

lemma unit_scaled (n : ℕ) (pre base : List P) (b : ℤ) :
    scaled n (fromBase n pre base b) 3=
    48*(b-delta n base pre)+24*(n:ℤ)*(n-1)*pairs n (pre++base)
      -2*(n:ℤ)*(n-1)*(n+1)*(3*n-2)*(pre.length+base.length:ℕ)
      +(n:ℤ)^2*(n-1)^2*(n+1)*(n+2) := by
  simp only [scaled,fromBase,SeatingPivotMasks.correct,delta_eq]
  ring

end SeatingPivotBlocks

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase0x0

def base : List P := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (0+2*0)) base=0 := by decide +kernel

def pre0 : List P := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 0 (fun _ : Fin 0 => 1) (standard 0 0) 3=0 := by
  have h : raw 0 (fun _ : Fin 0 => 1) (standard 0 0)=pre0++base := by decide +kernel
  rw [unit_value 0 0 (standard 0 0) pre0 base (0) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 0
  | _ => 0

lemma checked (b : ℕ) (hb : b≤0) : SeatingRadixJets.compute 0 (fun _ : Fin 0 => 1) (standard 0 b) 3=values b := by
  interval_cases b
  · exact value0

end SeatingCase0x0

namespace SeatingCertifiedSamples

theorem s_0_3_0_0 : SeatingNumericSamples.integer 0 3 0 0=0 := by
  rw [certify 0 0 3 (by decide) SeatingCase0x0.values SeatingCase0x0.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase0x1

def base : List P := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (0+2*1)) base=0 := by decide +kernel

def pre0 : List P := [(0,1,-1),(0,1,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 0 (fun _ : Fin 1 => 1) (standard 1 0) 3=-48 := by
  have h : raw 0 (fun _ : Fin 1 => 1) (standard 1 0)=pre0++base := by decide +kernel
  rw [unit_value 0 1 (standard 1 0) pre0 base (0) h (by decide) base_value]
  decide +kernel

def pre1 : List P := [(0,1,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 0 (fun _ : Fin 1 => 1) (standard 1 1) 3=0 := by
  have h : raw 0 (fun _ : Fin 1 => 1) (standard 1 1)=pre1++base := by decide +kernel
  rw [unit_value 0 1 (standard 1 1) pre1 base (0) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => -48
  | 1 => 0
  | _ => 0

lemma checked (b : ℕ) (hb : b≤1) : SeatingRadixJets.compute 0 (fun _ : Fin 1 => 1) (standard 1 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1

end SeatingCase0x1

namespace SeatingCertifiedSamples

theorem s_0_3_0_1 : SeatingNumericSamples.integer 0 3 0 1=-48 := by
  rw [certify 0 1 3 (by decide) SeatingCase0x1.values SeatingCase0x1.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase1x0

def base : List P := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (1+2*0)) base=0 := by decide +kernel

def pre0 : List P := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 1 (fun _ : Fin 0 => 1) (standard 0 0) 3=0 := by
  have h : raw 1 (fun _ : Fin 0 => 1) (standard 0 0)=pre0++base := by decide +kernel
  rw [unit_value 1 0 (standard 0 0) pre0 base (0) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 0
  | _ => 0

lemma checked (b : ℕ) (hb : b≤0) : SeatingRadixJets.compute 1 (fun _ : Fin 0 => 1) (standard 0 b) 3=values b := by
  interval_cases b
  · exact value0

end SeatingCase1x0

namespace SeatingCertifiedSamples

theorem s_0_3_1_0 : SeatingNumericSamples.integer 0 3 1 0=0 := by
  rw [certify 1 0 3 (by decide) SeatingCase1x0.values SeatingCase1x0.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase0x2

def base : List P := [(0,2,0),(1,3,0),(0,2,-1),(1,3,-1),(0,2,1),(1,3,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (0+2*2)) base=0 := by decide +kernel

def pre0 : List P := [(0,1,-1),(2,3,-1),(0,1,1),(2,3,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 0 (fun _ : Fin 2 => 1) (standard 2 0) 3=480 := by
  have h : raw 0 (fun _ : Fin 2 => 1) (standard 2 0)=pre0++base := by decide +kernel
  rw [unit_value 0 2 (standard 2 0) pre0 base (0) h (by decide) base_value]
  decide +kernel

def pre1 : List P := [(0,1,0),(2,3,-1),(2,3,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 0 (fun _ : Fin 2 => 1) (standard 2 1) 3=192 := by
  have h : raw 0 (fun _ : Fin 2 => 1) (standard 2 1)=pre1++base := by decide +kernel
  rw [unit_value 0 2 (standard 2 1) pre1 base (0) h (by decide) base_value]
  decide +kernel

def pre2 : List P := [(0,1,0),(2,3,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 0 (fun _ : Fin 2 => 1) (standard 2 2) 3=48 := by
  have h : raw 0 (fun _ : Fin 2 => 1) (standard 2 2)=pre2++base := by decide +kernel
  rw [unit_value 0 2 (standard 2 2) pre2 base (0) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 480
  | 1 => 192
  | 2 => 48
  | _ => 0

lemma checked (b : ℕ) (hb : b≤2) : SeatingRadixJets.compute 0 (fun _ : Fin 2 => 1) (standard 2 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2

end SeatingCase0x2

namespace SeatingCertifiedSamples

theorem s_0_3_0_2 : SeatingNumericSamples.integer 0 3 0 2=912 := by
  rw [certify 0 2 3 (by decide) SeatingCase0x2.values SeatingCase0x2.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase1x1

def base : List P := [(0,1,0),(0,2,0),(0,1,-1),(0,2,-1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (1+2*1)) base=0 := by decide +kernel

def pre0 : List P := [(1,2,-1),(1,2,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 1 (fun _ : Fin 1 => 1) (standard 1 0) 3=144 := by
  have h : raw 1 (fun _ : Fin 1 => 1) (standard 1 0)=pre0++base := by decide +kernel
  rw [unit_value 1 1 (standard 1 0) pre0 base (0) h (by decide) base_value]
  decide +kernel

def pre1 : List P := [(1,2,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 1 (fun _ : Fin 1 => 1) (standard 1 1) 3=-96 := by
  have h : raw 1 (fun _ : Fin 1 => 1) (standard 1 1)=pre1++base := by decide +kernel
  rw [unit_value 1 1 (standard 1 1) pre1 base (0) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 144
  | 1 => -96
  | _ => 0

lemma checked (b : ℕ) (hb : b≤1) : SeatingRadixJets.compute 1 (fun _ : Fin 1 => 1) (standard 1 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1

end SeatingCase1x1

namespace SeatingCertifiedSamples

theorem s_0_3_1_1 : SeatingNumericSamples.integer 0 3 1 1=48 := by
  rw [certify 1 1 3 (by decide) SeatingCase1x1.values SeatingCase1x1.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase2x0

def base : List P := [(0,1,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (2+2*0)) base=0 := by decide +kernel

def pre0 : List P := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 2 (fun _ : Fin 0 => 1) (standard 0 0) 3=0 := by
  have h : raw 2 (fun _ : Fin 0 => 1) (standard 0 0)=pre0++base := by decide +kernel
  rw [unit_value 2 0 (standard 0 0) pre0 base (0) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 0
  | _ => 0

lemma checked (b : ℕ) (hb : b≤0) : SeatingRadixJets.compute 2 (fun _ : Fin 0 => 1) (standard 0 b) 3=values b := by
  interval_cases b
  · exact value0

end SeatingCase2x0

namespace SeatingCertifiedSamples

theorem s_0_3_2_0 : SeatingNumericSamples.integer 0 3 2 0=0 := by
  rw [certify 2 0 3 (by decide) SeatingCase2x0.values SeatingCase2x0.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase0x3

def base : List P := [(0,2,0),(1,3,0),(0,4,0),(2,4,0),(1,5,0),(3,5,0),(0,2,-1),(1,3,-1),(0,4,-1),(2,4,-1),(1,5,-1),(3,5,-1),(0,2,1),(1,3,1),(0,4,1),(2,4,1),(1,5,1),(3,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (0+2*3)) base=-360 := by decide +kernel

def pre0 : List P := [(0,1,-1),(2,3,-1),(4,5,-1),(0,1,1),(2,3,1),(4,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 0 (fun _ : Fin 3 => 1) (standard 3 0) 3=912 := by
  have h : raw 0 (fun _ : Fin 3 => 1) (standard 3 0)=pre0++base := by decide +kernel
  rw [unit_value 0 3 (standard 3 0) pre0 base (-360) h (by decide) base_value]
  decide +kernel

def pre1 : List P := [(0,1,0),(2,3,-1),(4,5,-1),(2,3,1),(4,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 0 (fun _ : Fin 3 => 1) (standard 3 1) 3=864 := by
  have h : raw 0 (fun _ : Fin 3 => 1) (standard 3 1)=pre1++base := by decide +kernel
  rw [unit_value 0 3 (standard 3 1) pre1 base (-360) h (by decide) base_value]
  decide +kernel

def pre2 : List P := [(0,1,0),(2,3,0),(4,5,-1),(4,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 0 (fun _ : Fin 3 => 1) (standard 3 2) 3=720 := by
  have h : raw 0 (fun _ : Fin 3 => 1) (standard 3 2)=pre2++base := by decide +kernel
  rw [unit_value 0 3 (standard 3 2) pre2 base (-360) h (by decide) base_value]
  decide +kernel

def pre3 : List P := [(0,1,0),(2,3,0),(4,5,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value3 : SeatingRadixJets.compute 0 (fun _ : Fin 3 => 1) (standard 3 3) 3=528 := by
  have h : raw 0 (fun _ : Fin 3 => 1) (standard 3 3)=pre3++base := by decide +kernel
  rw [unit_value 0 3 (standard 3 3) pre3 base (-360) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 912
  | 1 => 864
  | 2 => 720
  | 3 => 528
  | _ => 0

lemma checked (b : ℕ) (hb : b≤3) : SeatingRadixJets.compute 0 (fun _ : Fin 3 => 1) (standard 3 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2
  · exact value3

end SeatingCase0x3

namespace SeatingCertifiedSamples

theorem s_0_3_0_3 : SeatingNumericSamples.integer 0 3 0 3=6192 := by
  rw [certify 0 3 3 (by decide) SeatingCase0x3.values SeatingCase0x3.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase1x2

def base : List P := [(0,1,0),(0,2,0),(0,3,0),(1,3,0),(0,4,0),(2,4,0),(0,1,-1),(0,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(2,4,-1),(1,3,1),(2,4,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (1+2*2)) base=-168 := by decide +kernel

def pre0 : List P := [(1,2,-1),(3,4,-1),(1,2,1),(3,4,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 1 (fun _ : Fin 2 => 1) (standard 2 0) 3=1632 := by
  have h : raw 1 (fun _ : Fin 2 => 1) (standard 2 0)=pre0++base := by decide +kernel
  rw [unit_value 1 2 (standard 2 0) pre0 base (-168) h (by decide) base_value]
  decide +kernel

def pre1 : List P := [(1,2,0),(3,4,-1),(3,4,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 1 (fun _ : Fin 2 => 1) (standard 2 1) 3=1248 := by
  have h : raw 1 (fun _ : Fin 2 => 1) (standard 2 1)=pre1++base := by decide +kernel
  rw [unit_value 1 2 (standard 2 1) pre1 base (-168) h (by decide) base_value]
  decide +kernel

def pre2 : List P := [(1,2,0),(3,4,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 1 (fun _ : Fin 2 => 1) (standard 2 2) 3=816 := by
  have h : raw 1 (fun _ : Fin 2 => 1) (standard 2 2)=pre2++base := by decide +kernel
  rw [unit_value 1 2 (standard 2 2) pre2 base (-168) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 1632
  | 1 => 1248
  | 2 => 816
  | _ => 0

lemma checked (b : ℕ) (hb : b≤2) : SeatingRadixJets.compute 1 (fun _ : Fin 2 => 1) (standard 2 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2

end SeatingCase1x2

namespace SeatingCertifiedSamples

theorem s_0_3_1_2 : SeatingNumericSamples.integer 0 3 1 2=4944 := by
  rw [certify 1 2 3 (by decide) SeatingCase1x2.values SeatingCase1x2.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase2x1

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(0,2,-1),(1,2,-1),(0,3,-1),(1,3,-1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (2+2*1)) base=-30 := by decide +kernel

def pre0 : List P := [(2,3,-1),(2,3,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 2 (fun _ : Fin 1 => 1) (standard 1 0) 3=624 := by
  have h : raw 2 (fun _ : Fin 1 => 1) (standard 1 0)=pre0++base := by decide +kernel
  rw [unit_value 2 1 (standard 1 0) pre0 base (-30) h (by decide) base_value]
  decide +kernel

def pre1 : List P := [(2,3,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 2 (fun _ : Fin 1 => 1) (standard 1 1) 3=96 := by
  have h : raw 2 (fun _ : Fin 1 => 1) (standard 1 1)=pre1++base := by decide +kernel
  rw [unit_value 2 1 (standard 1 1) pre1 base (-30) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 624
  | 1 => 96
  | _ => 0

lemma checked (b : ℕ) (hb : b≤1) : SeatingRadixJets.compute 2 (fun _ : Fin 1 => 1) (standard 1 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1

end SeatingCase2x1

namespace SeatingCertifiedSamples

theorem s_0_3_2_1 : SeatingNumericSamples.integer 0 3 2 1=720 := by
  rw [certify 2 1 3 (by decide) SeatingCase2x1.values SeatingCase2x1.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase3x0

def base : List P := [(0,1,0),(0,2,0),(1,2,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (3+2*0)) base=0 := by decide +kernel

def pre0 : List P := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 3 (fun _ : Fin 0 => 1) (standard 0 0) 3=0 := by
  have h : raw 3 (fun _ : Fin 0 => 1) (standard 0 0)=pre0++base := by decide +kernel
  rw [unit_value 3 0 (standard 0 0) pre0 base (0) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 0
  | _ => 0

lemma checked (b : ℕ) (hb : b≤0) : SeatingRadixJets.compute 3 (fun _ : Fin 0 => 1) (standard 0 b) 3=values b := by
  interval_cases b
  · exact value0

end SeatingCase3x0

namespace SeatingCertifiedSamples

theorem s_0_3_3_0 : SeatingNumericSamples.integer 0 3 3 0=0 := by
  rw [certify 3 0 3 (by decide) SeatingCase3x0.values SeatingCase3x0.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase0x4

def base : List P := [(0,2,0),(1,3,0),(0,4,0),(2,4,0),(1,5,0),(3,5,0),(0,6,0),(2,6,0),(4,6,0),(1,7,0),(3,7,0),(5,7,0),(0,2,-1),(1,3,-1),(0,4,-1),(2,4,-1),(1,5,-1),(3,5,-1),(0,6,-1),(2,6,-1),(4,6,-1),(1,7,-1),(3,7,-1),(5,7,-1),(0,2,1),(1,3,1),(0,4,1),(2,4,1),(1,5,1),(3,5,1),(0,6,1),(2,6,1),(4,6,1),(1,7,1),(3,7,1),(5,7,1)]

private lemma bulk36 : delta 8 [] (base.drop 36)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk24 : delta 8 [] (base.drop 24)=208 :=
  chunk 12 208 bulk36 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk9 : delta 8 [] (base.drop 9)=2135 :=
  chunk 15 1927 bulk24 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 8 [] (base.drop 0)=4272 :=
  chunk 9 2137 bulk9 (by decide +kernel)

lemma base_value : three (natKey (0+2*4)) base=-4272 := by
  rw [base_eq,show delta 8 [] base=4272 from bulk0]

def pre0 : List P := [(0,1,-1),(2,3,-1),(4,5,-1),(6,7,-1),(0,1,1),(2,3,1),(4,5,1),(6,7,1)]

private lemma part0at8 : delta 8 base (pre0.drop 8)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 8 base (pre0.drop 0)=5152 :=
  chunk 8 5152 part0at8 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 0 (fun _ : Fin 4 => 1) (standard 4 0) 3=-3456 := by
  have h : raw 0 (fun _ : Fin 4 => 1) (standard 4 0)=pre0++base := by decide +kernel
  rw [unit_value 0 4 (standard 4 0) pre0 base (-4272) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre0=5152 from part0at0]
  decide +kernel

def pre1 : List P := [(0,1,0),(2,3,-1),(4,5,-1),(6,7,-1),(2,3,1),(4,5,1),(6,7,1)]

private lemma part1at7 : delta 8 base (pre1.drop 7)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 8 base (pre1.drop 0)=4398 :=
  chunk 7 4398 part1at7 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 0 (fun _ : Fin 4 => 1) (standard 4 1) 3=-1536 := by
  have h : raw 0 (fun _ : Fin 4 => 1) (standard 4 1)=pre1++base := by decide +kernel
  rw [unit_value 0 4 (standard 4 1) pre1 base (-4272) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre1=4398 from part1at0]
  decide +kernel

def pre2 : List P := [(0,1,0),(2,3,0),(4,5,-1),(6,7,-1),(4,5,1),(6,7,1)]

private lemma part2at6 : delta 8 base (pre2.drop 6)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part2at0 : delta 8 base (pre2.drop 0)=3681 :=
  chunk 6 3681 part2at6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 0 (fun _ : Fin 4 => 1) (standard 4 2) 3=-48 := by
  have h : raw 0 (fun _ : Fin 4 => 1) (standard 4 2)=pre2++base := by decide +kernel
  rw [unit_value 0 4 (standard 4 2) pre2 base (-4272) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre2=3681 from part2at0]
  decide +kernel

def pre3 : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,-1),(6,7,1)]

private lemma part3at5 : delta 8 base (pre3.drop 5)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part3at0 : delta 8 base (pre3.drop 0)=3000 :=
  chunk 5 3000 part3at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value3 : SeatingRadixJets.compute 0 (fun _ : Fin 4 => 1) (standard 4 3) 3=1056 := by
  have h : raw 0 (fun _ : Fin 4 => 1) (standard 4 3)=pre3++base := by decide +kernel
  rw [unit_value 0 4 (standard 4 3) pre3 base (-4272) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre3=3000 from part3at0]
  decide +kernel

def pre4 : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,0)]

private lemma part4at4 : delta 8 base (pre4.drop 4)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part4at0 : delta 8 base (pre4.drop 0)=2354 :=
  chunk 4 2354 part4at4 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value4 : SeatingRadixJets.compute 0 (fun _ : Fin 4 => 1) (standard 4 4) 3=1824 := by
  have h : raw 0 (fun _ : Fin 4 => 1) (standard 4 4)=pre4++base := by decide +kernel
  rw [unit_value 0 4 (standard 4 4) pre4 base (-4272) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre4=2354 from part4at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => -3456
  | 1 => -1536
  | 2 => -48
  | 3 => 1056
  | 4 => 1824
  | _ => 0

lemma checked (b : ℕ) (hb : b≤4) : SeatingRadixJets.compute 0 (fun _ : Fin 4 => 1) (standard 4 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2
  · exact value3
  · exact value4

end SeatingCase0x4

namespace SeatingCertifiedSamples

theorem s_0_3_0_4 : SeatingNumericSamples.integer 0 3 0 4=-3840 := by
  rw [certify 0 4 3 (by decide) SeatingCase0x4.values SeatingCase0x4.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase1x3

def base : List P := [(0,1,0),(0,2,0),(0,3,0),(1,3,0),(0,4,0),(2,4,0),(0,5,0),(1,5,0),(3,5,0),(0,6,0),(2,6,0),(4,6,0),(0,1,-1),(0,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(3,5,-1),(0,6,-1),(2,6,-1),(4,6,-1),(1,3,1),(2,4,1),(1,5,1),(3,5,1),(2,6,1),(4,6,1)]

private lemma bulk30 : delta 7 [] (base.drop 30)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk15 : delta 7 [] (base.drop 15)=357 :=
  chunk 15 357 bulk30 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 7 [] (base.drop 0)=2460 :=
  chunk 15 2103 bulk15 (by decide +kernel)

lemma base_value : three (natKey (1+2*3)) base=-2460 := by
  rw [base_eq,show delta 7 [] base=2460 from bulk0]

def pre0 : List P := [(1,2,-1),(3,4,-1),(5,6,-1),(1,2,1),(3,4,1),(5,6,1)]

private lemma part0at6 : delta 7 base (pre0.drop 6)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 7 base (pre0.drop 0)=2354 :=
  chunk 6 2354 part0at6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 1 (fun _ : Fin 3 => 1) (standard 3 0) 3=-240 := by
  have h : raw 1 (fun _ : Fin 3 => 1) (standard 3 0)=pre0++base := by decide +kernel
  rw [unit_value 1 3 (standard 3 0) pre0 base (-2460) h (by decide) base_value,unit_scaled]
  rw [show delta 7 base pre0=2354 from part0at0]
  decide +kernel

def pre1 : List P := [(1,2,0),(3,4,-1),(5,6,-1),(3,4,1),(5,6,1)]

private lemma part1at5 : delta 7 base (pre1.drop 5)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 7 base (pre1.drop 0)=1881 :=
  chunk 5 1881 part1at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 1 (fun _ : Fin 3 => 1) (standard 3 1) 3=960 := by
  have h : raw 1 (fun _ : Fin 3 => 1) (standard 3 1)=pre1++base := by decide +kernel
  rw [unit_value 1 3 (standard 3 1) pre1 base (-2460) h (by decide) base_value,unit_scaled]
  rw [show delta 7 base pre1=1881 from part1at0]
  decide +kernel

def pre2 : List P := [(1,2,0),(3,4,0),(5,6,-1),(5,6,1)]

private lemma part2at4 : delta 7 base (pre2.drop 4)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part2at0 : delta 7 base (pre2.drop 0)=1437 :=
  chunk 4 1437 part2at4 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 1 (fun _ : Fin 3 => 1) (standard 3 2) 3=1776 := by
  have h : raw 1 (fun _ : Fin 3 => 1) (standard 3 2)=pre2++base := by decide +kernel
  rw [unit_value 1 3 (standard 3 2) pre2 base (-2460) h (by decide) base_value,unit_scaled]
  rw [show delta 7 base pre2=1437 from part2at0]
  decide +kernel

def pre3 : List P := [(1,2,0),(3,4,0),(5,6,0)]

private lemma part3at3 : delta 7 base (pre3.drop 3)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part3at0 : delta 7 base (pre3.drop 0)=1021 :=
  chunk 3 1021 part3at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value3 : SeatingRadixJets.compute 1 (fun _ : Fin 3 => 1) (standard 3 3) 3=2256 := by
  have h : raw 1 (fun _ : Fin 3 => 1) (standard 3 3)=pre3++base := by decide +kernel
  rw [unit_value 1 3 (standard 3 3) pre3 base (-2460) h (by decide) base_value,unit_scaled]
  rw [show delta 7 base pre3=1021 from part3at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => -240
  | 1 => 960
  | 2 => 1776
  | 3 => 2256
  | _ => 0

lemma checked (b : ℕ) (hb : b≤3) : SeatingRadixJets.compute 1 (fun _ : Fin 3 => 1) (standard 3 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2
  · exact value3

end SeatingCase1x3

namespace SeatingCertifiedSamples

theorem s_0_3_1_3 : SeatingNumericSamples.integer 0 3 1 3=10224 := by
  rw [certify 1 3 3 (by decide) SeatingCase1x3.values SeatingCase1x3.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase2x2

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(0,4,0),(1,4,0),(2,4,0),(0,5,0),(1,5,0),(3,5,0),(0,2,-1),(1,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(1,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(3,5,-1),(2,4,1),(3,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (2+2*2)) base=-1025 := by decide +kernel

def pre0 : List P := [(2,3,-1),(4,5,-1),(2,3,1),(4,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 2 (fun _ : Fin 2 => 1) (standard 2 0) 3=2592 := by
  have h : raw 2 (fun _ : Fin 2 => 1) (standard 2 0)=pre0++base := by decide +kernel
  rw [unit_value 2 2 (standard 2 0) pre0 base (-1025) h (by decide) base_value]
  decide +kernel

def pre1 : List P := [(2,3,0),(4,5,-1),(4,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 2 (fun _ : Fin 2 => 1) (standard 2 1) 3=2592 := by
  have h : raw 2 (fun _ : Fin 2 => 1) (standard 2 1)=pre1++base := by decide +kernel
  rw [unit_value 2 2 (standard 2 1) pre1 base (-1025) h (by decide) base_value]
  decide +kernel

def pre2 : List P := [(2,3,0),(4,5,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 2 (fun _ : Fin 2 => 1) (standard 2 2) 3=2352 := by
  have h : raw 2 (fun _ : Fin 2 => 1) (standard 2 2)=pre2++base := by decide +kernel
  rw [unit_value 2 2 (standard 2 2) pre2 base (-1025) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 2592
  | 1 => 2592
  | 2 => 2352
  | _ => 0

lemma checked (b : ℕ) (hb : b≤2) : SeatingRadixJets.compute 2 (fun _ : Fin 2 => 1) (standard 2 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2

end SeatingCase2x2

namespace SeatingCertifiedSamples

theorem s_0_3_2_2 : SeatingNumericSamples.integer 0 3 2 2=10128 := by
  rw [certify 2 2 3 (by decide) SeatingCase2x2.values SeatingCase2x2.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase3x1

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0),(0,4,0),(1,4,0),(2,4,0),(0,3,-1),(1,3,-1),(2,3,-1),(0,4,-1),(1,4,-1),(2,4,-1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (3+2*1)) base=-222 := by decide +kernel

def pre0 : List P := [(3,4,-1),(3,4,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 3 (fun _ : Fin 1 => 1) (standard 1 0) 3=1392 := by
  have h : raw 3 (fun _ : Fin 1 => 1) (standard 1 0)=pre0++base := by decide +kernel
  rw [unit_value 3 1 (standard 1 0) pre0 base (-222) h (by decide) base_value]
  decide +kernel

def pre1 : List P := [(3,4,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 3 (fun _ : Fin 1 => 1) (standard 1 1) 3=576 := by
  have h : raw 3 (fun _ : Fin 1 => 1) (standard 1 1)=pre1++base := by decide +kernel
  rw [unit_value 3 1 (standard 1 1) pre1 base (-222) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 1392
  | 1 => 576
  | _ => 0

lemma checked (b : ℕ) (hb : b≤1) : SeatingRadixJets.compute 3 (fun _ : Fin 1 => 1) (standard 1 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1

end SeatingCase3x1

namespace SeatingCertifiedSamples

theorem s_0_3_3_1 : SeatingNumericSamples.integer 0 3 3 1=1968 := by
  rw [certify 3 1 3 (by decide) SeatingCase3x1.values SeatingCase3x1.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase4x0

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (4+2*0)) base=-6 := by decide +kernel

def pre0 : List P := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 4 (fun _ : Fin 0 => 1) (standard 0 0) 3=0 := by
  have h : raw 4 (fun _ : Fin 0 => 1) (standard 0 0)=pre0++base := by decide +kernel
  rw [unit_value 4 0 (standard 0 0) pre0 base (-6) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 0
  | _ => 0

lemma checked (b : ℕ) (hb : b≤0) : SeatingRadixJets.compute 4 (fun _ : Fin 0 => 1) (standard 0 b) 3=values b := by
  interval_cases b
  · exact value0

end SeatingCase4x0

namespace SeatingCertifiedSamples

theorem s_0_3_4_0 : SeatingNumericSamples.integer 0 3 4 0=0 := by
  rw [certify 4 0 3 (by decide) SeatingCase4x0.values SeatingCase4x0.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase0x5

def base : List P := [(0,2,0),(1,3,0),(0,4,0),(2,4,0),(1,5,0),(3,5,0),(0,6,0),(2,6,0),(4,6,0),(1,7,0),(3,7,0),(5,7,0),(0,8,0),(2,8,0),(4,8,0),(6,8,0),(1,9,0),(3,9,0),(5,9,0),(7,9,0),(0,2,-1),(1,3,-1),(0,4,-1),(2,4,-1),(1,5,-1),(3,5,-1),(0,6,-1),(2,6,-1),(4,6,-1),(1,7,-1),(3,7,-1),(5,7,-1),(0,8,-1),(2,8,-1),(4,8,-1),(6,8,-1),(1,9,-1),(3,9,-1),(5,9,-1),(7,9,-1),(0,2,1),(1,3,1),(0,4,1),(2,4,1),(1,5,1),(3,5,1),(0,6,1),(2,6,1),(4,6,1),(1,7,1),(3,7,1),(5,7,1),(0,8,1),(2,8,1),(4,8,1),(6,8,1),(1,9,1),(3,9,1),(5,9,1),(7,9,1)]

private lemma bulk60 : delta 10 [] (base.drop 60)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk48 : delta 10 [] (base.drop 48)=213 :=
  chunk 12 213 bulk60 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk33 : delta 10 [] (base.drop 33)=2659 :=
  chunk 15 2446 bulk48 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk24 : delta 10 [] (base.drop 24)=6361 :=
  chunk 9 3702 bulk33 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk15 : delta 10 [] (base.drop 15)=11442 :=
  chunk 9 5081 bulk24 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk10 : delta 10 [] (base.drop 10)=14754 :=
  chunk 5 3312 bulk15 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk5 : delta 10 [] (base.drop 5)=18743 :=
  chunk 5 3989 bulk10 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 10 [] (base.drop 0)=23400 :=
  chunk 5 4657 bulk5 (by decide +kernel)

lemma base_value : three (natKey (0+2*5)) base=-23400 := by
  rw [base_eq,show delta 10 [] base=23400 from bulk0]

def pre0 : List P := [(0,1,-1),(2,3,-1),(4,5,-1),(6,7,-1),(8,9,-1),(0,1,1),(2,3,1),(4,5,1),(6,7,1),(8,9,1)]

private lemma part0at10 : delta 10 base (pre0.drop 10)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at5 : delta 10 base (pre0.drop 5)=8430 :=
  chunk 5 8430 part0at10 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 10 base (pre0.drop 0)=18100 :=
  chunk 5 9670 part0at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 0 (fun _ : Fin 5 => 1) (standard 5 0) 3=-30000 := by
  have h : raw 0 (fun _ : Fin 5 => 1) (standard 5 0)=pre0++base := by decide +kernel
  rw [unit_value 0 5 (standard 5 0) pre0 base (-23400) h (by decide) base_value,unit_scaled]
  rw [show delta 10 base pre0=18100 from part0at0]
  decide +kernel

def pre1 : List P := [(0,1,0),(2,3,-1),(4,5,-1),(6,7,-1),(8,9,-1),(2,3,1),(4,5,1),(6,7,1),(8,9,1)]

private lemma part1at9 : delta 10 base (pre1.drop 9)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at5 : delta 10 base (pre1.drop 5)=6626 :=
  chunk 4 6626 part1at9 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 10 base (pre1.drop 0)=16042 :=
  chunk 5 9416 part1at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 0 (fun _ : Fin 5 => 1) (standard 5 1) 3=-22656 := by
  have h : raw 0 (fun _ : Fin 5 => 1) (standard 5 1)=pre1++base := by decide +kernel
  rw [unit_value 0 5 (standard 5 1) pre1 base (-23400) h (by decide) base_value,unit_scaled]
  rw [show delta 10 base pre1=16042 from part1at0]
  decide +kernel

def pre2 : List P := [(0,1,0),(2,3,0),(4,5,-1),(6,7,-1),(8,9,-1),(4,5,1),(6,7,1),(8,9,1)]

private lemma part2at8 : delta 10 base (pre2.drop 8)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part2at5 : delta 10 base (pre2.drop 5)=4882 :=
  chunk 3 4882 part2at8 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part2at0 : delta 10 base (pre2.drop 0)=14047 :=
  chunk 5 9165 part2at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 0 (fun _ : Fin 5 => 1) (standard 5 2) 3=-16176 := by
  have h : raw 0 (fun _ : Fin 5 => 1) (standard 5 2)=pre2++base := by decide +kernel
  rw [unit_value 0 5 (standard 5 2) pre2 base (-23400) h (by decide) base_value,unit_scaled]
  rw [show delta 10 base pre2=14047 from part2at0]
  decide +kernel

def pre3 : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,-1),(8,9,-1),(6,7,1),(8,9,1)]

private lemma part3at7 : delta 10 base (pre3.drop 7)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part3at5 : delta 10 base (pre3.drop 5)=3197 :=
  chunk 2 3197 part3at7 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part3at0 : delta 10 base (pre3.drop 0)=12114 :=
  chunk 5 8917 part3at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value3 : SeatingRadixJets.compute 0 (fun _ : Fin 5 => 1) (standard 5 3) 3=-10512 := by
  have h : raw 0 (fun _ : Fin 5 => 1) (standard 5 3)=pre3++base := by decide +kernel
  rw [unit_value 0 5 (standard 5 3) pre3 base (-23400) h (by decide) base_value,unit_scaled]
  rw [show delta 10 base pre3=12114 from part3at0]
  decide +kernel

def pre4 : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,0),(8,9,-1),(8,9,1)]

private lemma part4at6 : delta 10 base (pre4.drop 6)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part4at5 : delta 10 base (pre4.drop 5)=1570 :=
  chunk 1 1570 part4at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part4at0 : delta 10 base (pre4.drop 0)=10242 :=
  chunk 5 8672 part4at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value4 : SeatingRadixJets.compute 0 (fun _ : Fin 5 => 1) (standard 5 4) 3=-5616 := by
  have h : raw 0 (fun _ : Fin 5 => 1) (standard 5 4)=pre4++base := by decide +kernel
  rw [unit_value 0 5 (standard 5 4) pre4 base (-23400) h (by decide) base_value,unit_scaled]
  rw [show delta 10 base pre4=10242 from part4at0]
  decide +kernel

def pre5 : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,0),(8,9,0)]

private lemma part5at5 : delta 10 base (pre5.drop 5)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part5at0 : delta 10 base (pre5.drop 0)=8430 :=
  chunk 5 8430 part5at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value5 : SeatingRadixJets.compute 0 (fun _ : Fin 5 => 1) (standard 5 5) 3=-1440 := by
  have h : raw 0 (fun _ : Fin 5 => 1) (standard 5 5)=pre5++base := by decide +kernel
  rw [unit_value 0 5 (standard 5 5) pre5 base (-23400) h (by decide) base_value,unit_scaled]
  rw [show delta 10 base pre5=8430 from part5at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => -30000
  | 1 => -22656
  | 2 => -16176
  | 3 => -10512
  | 4 => -5616
  | 5 => -1440
  | _ => 0

lemma checked (b : ℕ) (hb : b≤5) : SeatingRadixJets.compute 0 (fun _ : Fin 5 => 1) (standard 5 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2
  · exact value3
  · exact value4
  · exact value5

end SeatingCase0x5

namespace SeatingCertifiedSamples

theorem s_0_3_0_5 : SeatingNumericSamples.integer 0 3 0 5=-439680 := by
  rw [certify 0 5 3 (by decide) SeatingCase0x5.values SeatingCase0x5.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase1x4

def base : List P := [(0,1,0),(0,2,0),(0,3,0),(1,3,0),(0,4,0),(2,4,0),(0,5,0),(1,5,0),(3,5,0),(0,6,0),(2,6,0),(4,6,0),(0,7,0),(1,7,0),(3,7,0),(5,7,0),(0,8,0),(2,8,0),(4,8,0),(6,8,0),(0,1,-1),(0,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(3,5,-1),(0,6,-1),(2,6,-1),(4,6,-1),(0,7,-1),(1,7,-1),(3,7,-1),(5,7,-1),(0,8,-1),(2,8,-1),(4,8,-1),(6,8,-1),(1,3,1),(2,4,1),(1,5,1),(3,5,1),(2,6,1),(4,6,1),(1,7,1),(3,7,1),(5,7,1),(2,8,1),(4,8,1),(6,8,1)]

private lemma bulk52 : delta 9 [] (base.drop 52)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk38 : delta 9 [] (base.drop 38)=321 :=
  chunk 14 321 bulk52 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk23 : delta 9 [] (base.drop 23)=3206 :=
  chunk 15 2885 bulk38 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk14 : delta 9 [] (base.drop 14)=6565 :=
  chunk 9 3359 bulk23 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk5 : delta 9 [] (base.drop 5)=11408 :=
  chunk 9 4843 bulk14 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 9 [] (base.drop 0)=15184 :=
  chunk 5 3776 bulk5 (by decide +kernel)

lemma base_value : three (natKey (1+2*4)) base=-15184 := by
  rw [base_eq,show delta 9 [] base=15184 from bulk0]

def pre0 : List P := [(1,2,-1),(3,4,-1),(5,6,-1),(7,8,-1),(1,2,1),(3,4,1),(5,6,1),(7,8,1)]

private lemma part0at8 : delta 9 base (pre0.drop 8)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at5 : delta 9 base (pre0.drop 5)=3502 :=
  chunk 3 3502 part0at8 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 9 base (pre0.drop 0)=10144 :=
  chunk 5 6642 part0at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 1 (fun _ : Fin 4 => 1) (standard 4 0) 3=-23424 := by
  have h : raw 1 (fun _ : Fin 4 => 1) (standard 4 0)=pre0++base := by decide +kernel
  rw [unit_value 1 4 (standard 4 0) pre0 base (-15184) h (by decide) base_value,unit_scaled]
  rw [show delta 9 base pre0=10144 from part0at0]
  decide +kernel

def pre1 : List P := [(1,2,0),(3,4,-1),(5,6,-1),(7,8,-1),(3,4,1),(5,6,1),(7,8,1)]

private lemma part1at7 : delta 9 base (pre1.drop 7)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at5 : delta 9 base (pre1.drop 5)=2287 :=
  chunk 2 2287 part1at7 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 9 base (pre1.drop 0)=8676 :=
  chunk 5 6389 part1at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 1 (fun _ : Fin 4 => 1) (standard 4 1) 3=-17184 := by
  have h : raw 1 (fun _ : Fin 4 => 1) (standard 4 1)=pre1++base := by decide +kernel
  rw [unit_value 1 4 (standard 4 1) pre1 base (-15184) h (by decide) base_value,unit_scaled]
  rw [show delta 9 base pre1=8676 from part1at0]
  decide +kernel

def pre2 : List P := [(1,2,0),(3,4,0),(5,6,-1),(7,8,-1),(5,6,1),(7,8,1)]

private lemma part2at6 : delta 9 base (pre2.drop 6)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part2at5 : delta 9 base (pre2.drop 5)=1120 :=
  chunk 1 1120 part2at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part2at0 : delta 9 base (pre2.drop 0)=7261 :=
  chunk 5 6141 part2at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 1 (fun _ : Fin 4 => 1) (standard 4 2) 3=-11760 := by
  have h : raw 1 (fun _ : Fin 4 => 1) (standard 4 2)=pre2++base := by decide +kernel
  rw [unit_value 1 4 (standard 4 2) pre2 base (-15184) h (by decide) base_value,unit_scaled]
  rw [show delta 9 base pre2=7261 from part2at0]
  decide +kernel

def pre3 : List P := [(1,2,0),(3,4,0),(5,6,0),(7,8,-1),(7,8,1)]

private lemma part3at5 : delta 9 base (pre3.drop 5)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part3at0 : delta 9 base (pre3.drop 0)=5898 :=
  chunk 5 5898 part3at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value3 : SeatingRadixJets.compute 1 (fun _ : Fin 4 => 1) (standard 4 3) 3=-7104 := by
  have h : raw 1 (fun _ : Fin 4 => 1) (standard 4 3)=pre3++base := by decide +kernel
  rw [unit_value 1 4 (standard 4 3) pre3 base (-15184) h (by decide) base_value,unit_scaled]
  rw [show delta 9 base pre3=5898 from part3at0]
  decide +kernel

def pre4 : List P := [(1,2,0),(3,4,0),(5,6,0),(7,8,0)]

private lemma part4at4 : delta 9 base (pre4.drop 4)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part4at0 : delta 9 base (pre4.drop 0)=4586 :=
  chunk 4 4586 part4at4 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value4 : SeatingRadixJets.compute 1 (fun _ : Fin 4 => 1) (standard 4 4) 3=-3168 := by
  have h : raw 1 (fun _ : Fin 4 => 1) (standard 4 4)=pre4++base := by decide +kernel
  rw [unit_value 1 4 (standard 4 4) pre4 base (-15184) h (by decide) base_value,unit_scaled]
  rw [show delta 9 base pre4=4586 from part4at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => -23424
  | 1 => -17184
  | 2 => -11760
  | 3 => -7104
  | 4 => -3168
  | _ => 0

lemma checked (b : ℕ) (hb : b≤4) : SeatingRadixJets.compute 1 (fun _ : Fin 4 => 1) (standard 4 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2
  · exact value3
  · exact value4

end SeatingCase1x4

namespace SeatingCertifiedSamples

theorem s_0_3_1_4 : SeatingNumericSamples.integer 0 3 1 4=-194304 := by
  rw [certify 1 4 3 (by decide) SeatingCase1x4.values SeatingCase1x4.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase2x3

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(0,4,0),(1,4,0),(2,4,0),(0,5,0),(1,5,0),(3,5,0),(0,6,0),(1,6,0),(2,6,0),(4,6,0),(0,7,0),(1,7,0),(3,7,0),(5,7,0),(0,2,-1),(1,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(1,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(3,5,-1),(0,6,-1),(1,6,-1),(2,6,-1),(4,6,-1),(0,7,-1),(1,7,-1),(3,7,-1),(5,7,-1),(2,4,1),(3,5,1),(2,6,1),(4,6,1),(3,7,1),(5,7,1)]

private lemma bulk43 : delta 8 [] (base.drop 43)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk33 : delta 8 [] (base.drop 33)=99 :=
  chunk 10 99 bulk43 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk18 : delta 8 [] (base.drop 18)=1962 :=
  chunk 15 1863 bulk33 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk9 : delta 8 [] (base.drop 9)=4336 :=
  chunk 9 2374 bulk18 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 8 [] (base.drop 0)=8335 :=
  chunk 9 3999 bulk9 (by decide +kernel)

lemma base_value : three (natKey (2+2*3)) base=-8335 := by
  rw [base_eq,show delta 8 [] base=8335 from bulk0]

def pre0 : List P := [(2,3,-1),(4,5,-1),(6,7,-1),(2,3,1),(4,5,1),(6,7,1)]

private lemma part0at6 : delta 8 base (pre0.drop 6)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 8 base (pre0.drop 0)=4694 :=
  chunk 6 4694 part0at6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 2 (fun _ : Fin 3 => 1) (standard 3 0) 3=-9168 := by
  have h : raw 2 (fun _ : Fin 3 => 1) (standard 3 0)=pre0++base := by decide +kernel
  rw [unit_value 2 3 (standard 3 0) pre0 base (-8335) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre0=4694 from part0at0]
  decide +kernel

def pre1 : List P := [(2,3,0),(4,5,-1),(6,7,-1),(4,5,1),(6,7,1)]

private lemma part1at5 : delta 8 base (pre1.drop 5)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 8 base (pre1.drop 0)=3761 :=
  chunk 5 3761 part1at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 2 (fun _ : Fin 3 => 1) (standard 3 1) 3=-5376 := by
  have h : raw 2 (fun _ : Fin 3 => 1) (standard 3 1)=pre1++base := by decide +kernel
  rw [unit_value 2 3 (standard 3 1) pre1 base (-8335) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre1=3761 from part1at0]
  decide +kernel

def pre2 : List P := [(2,3,0),(4,5,0),(6,7,-1),(6,7,1)]

private lemma part2at4 : delta 8 base (pre2.drop 4)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part2at0 : delta 8 base (pre2.drop 0)=2870 :=
  chunk 4 2870 part2at4 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 2 (fun _ : Fin 3 => 1) (standard 3 2) 3=-2256 := by
  have h : raw 2 (fun _ : Fin 3 => 1) (standard 3 2)=pre2++base := by decide +kernel
  rw [unit_value 2 3 (standard 3 2) pre2 base (-8335) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre2=2870 from part2at0]
  decide +kernel

def pre3 : List P := [(2,3,0),(4,5,0),(6,7,0)]

private lemma part3at3 : delta 8 base (pre3.drop 3)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part3at0 : delta 8 base (pre3.drop 0)=2020 :=
  chunk 3 2020 part3at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value3 : SeatingRadixJets.compute 2 (fun _ : Fin 3 => 1) (standard 3 3) 3=240 := by
  have h : raw 2 (fun _ : Fin 3 => 1) (standard 3 3)=pre3++base := by decide +kernel
  rw [unit_value 2 3 (standard 3 3) pre3 base (-8335) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre3=2020 from part3at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => -9168
  | 1 => -5376
  | 2 => -2256
  | 3 => 240
  | _ => 0

lemma checked (b : ℕ) (hb : b≤3) : SeatingRadixJets.compute 2 (fun _ : Fin 3 => 1) (standard 3 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2
  · exact value3

end SeatingCase2x3

namespace SeatingCertifiedSamples

theorem s_0_3_2_3 : SeatingNumericSamples.integer 0 3 2 3=-31824 := by
  rw [certify 2 3 3 (by decide) SeatingCase2x3.values SeatingCase2x3.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase3x2

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0),(0,4,0),(1,4,0),(2,4,0),(0,5,0),(1,5,0),(2,5,0),(3,5,0),(0,6,0),(1,6,0),(2,6,0),(4,6,0),(0,3,-1),(1,3,-1),(2,3,-1),(0,4,-1),(1,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(2,5,-1),(3,5,-1),(0,6,-1),(1,6,-1),(2,6,-1),(4,6,-1),(3,5,1),(4,6,1)]

private lemma bulk33 : delta 7 [] (base.drop 33)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk24 : delta 7 [] (base.drop 24)=69 :=
  chunk 9 69 bulk33 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk9 : delta 7 [] (base.drop 9)=1479 :=
  chunk 15 1410 bulk24 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 7 [] (base.drop 0)=3495 :=
  chunk 9 2016 bulk9 (by decide +kernel)

lemma base_value : three (natKey (3+2*2)) base=-3495 := by
  rw [base_eq,show delta 7 [] base=3495 from bulk0]

def pre0 : List P := [(3,4,-1),(5,6,-1),(3,4,1),(5,6,1)]

private lemma part0at4 : delta 7 base (pre0.drop 4)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 7 base (pre0.drop 0)=1548 :=
  chunk 4 1548 part0at4 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 3 (fun _ : Fin 2 => 1) (standard 2 0) 3=2208 := by
  have h : raw 3 (fun _ : Fin 2 => 1) (standard 2 0)=pre0++base := by decide +kernel
  rw [unit_value 3 2 (standard 2 0) pre0 base (-3495) h (by decide) base_value,unit_scaled]
  rw [show delta 7 base pre0=1548 from part0at0]
  decide +kernel

def pre1 : List P := [(3,4,0),(5,6,-1),(5,6,1)]

private lemma part1at3 : delta 7 base (pre1.drop 3)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 7 base (pre1.drop 0)=1061 :=
  chunk 3 1061 part1at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 3 (fun _ : Fin 2 => 1) (standard 2 1) 3=3072 := by
  have h : raw 3 (fun _ : Fin 2 => 1) (standard 2 1)=pre1++base := by decide +kernel
  rw [unit_value 3 2 (standard 2 1) pre1 base (-3495) h (by decide) base_value,unit_scaled]
  rw [show delta 7 base pre1=1061 from part1at0]
  decide +kernel

def pre2 : List P := [(3,4,0),(5,6,0)]

private lemma part2at2 : delta 7 base (pre2.drop 2)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part2at0 : delta 7 base (pre2.drop 0)=604 :=
  chunk 2 604 part2at2 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 3 (fun _ : Fin 2 => 1) (standard 2 2) 3=3504 := by
  have h : raw 3 (fun _ : Fin 2 => 1) (standard 2 2)=pre2++base := by decide +kernel
  rw [unit_value 3 2 (standard 2 2) pre2 base (-3495) h (by decide) base_value,unit_scaled]
  rw [show delta 7 base pre2=604 from part2at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 2208
  | 1 => 3072
  | 2 => 3504
  | _ => 0

lemma checked (b : ℕ) (hb : b≤2) : SeatingRadixJets.compute 3 (fun _ : Fin 2 => 1) (standard 2 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2

end SeatingCase3x2

namespace SeatingCertifiedSamples

theorem s_0_3_3_2 : SeatingNumericSamples.integer 0 3 3 2=11856 := by
  rw [certify 3 2 3 (by decide) SeatingCase3x2.values SeatingCase3x2.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase4x1

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0),(0,4,0),(1,4,0),(2,4,0),(3,4,0),(0,5,0),(1,5,0),(2,5,0),(3,5,0),(0,4,-1),(1,4,-1),(2,4,-1),(3,4,-1),(0,5,-1),(1,5,-1),(2,5,-1),(3,5,-1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (4+2*1)) base=-866 := by decide +kernel

def pre0 : List P := [(4,5,-1),(4,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 4 (fun _ : Fin 1 => 1) (standard 1 0) 3=2448 := by
  have h : raw 4 (fun _ : Fin 1 => 1) (standard 1 0)=pre0++base := by decide +kernel
  rw [unit_value 4 1 (standard 1 0) pre0 base (-866) h (by decide) base_value]
  decide +kernel

def pre1 : List P := [(4,5,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 4 (fun _ : Fin 1 => 1) (standard 1 1) 3=1344 := by
  have h : raw 4 (fun _ : Fin 1 => 1) (standard 1 1)=pre1++base := by decide +kernel
  rw [unit_value 4 1 (standard 1 1) pre1 base (-866) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 2448
  | 1 => 1344
  | _ => 0

lemma checked (b : ℕ) (hb : b≤1) : SeatingRadixJets.compute 4 (fun _ : Fin 1 => 1) (standard 1 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1

end SeatingCase4x1

namespace SeatingCertifiedSamples

theorem s_0_3_4_1 : SeatingNumericSamples.integer 0 3 4 1=3792 := by
  rw [certify 4 1 3 (by decide) SeatingCase4x1.values SeatingCase4x1.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase5x0

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0),(0,4,0),(1,4,0),(2,4,0),(3,4,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (5+2*0)) base=-50 := by decide +kernel

def pre0 : List P := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 5 (fun _ : Fin 0 => 1) (standard 0 0) 3=0 := by
  have h : raw 5 (fun _ : Fin 0 => 1) (standard 0 0)=pre0++base := by decide +kernel
  rw [unit_value 5 0 (standard 0 0) pre0 base (-50) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 0
  | _ => 0

lemma checked (b : ℕ) (hb : b≤0) : SeatingRadixJets.compute 5 (fun _ : Fin 0 => 1) (standard 0 b) 3=values b := by
  interval_cases b
  · exact value0

end SeatingCase5x0

namespace SeatingCertifiedSamples

theorem s_0_3_5_0 : SeatingNumericSamples.integer 0 3 5 0=0 := by
  rw [certify 5 0 3 (by decide) SeatingCase5x0.values SeatingCase5x0.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase0x6

def base : List P := [(0,2,0),(1,3,0),(0,4,0),(2,4,0),(1,5,0),(3,5,0),(0,6,0),(2,6,0),(4,6,0),(1,7,0),(3,7,0),(5,7,0),(0,8,0),(2,8,0),(4,8,0),(6,8,0),(1,9,0),(3,9,0),(5,9,0),(7,9,0),(0,10,0),(2,10,0),(4,10,0),(6,10,0),(8,10,0),(1,11,0),(3,11,0),(5,11,0),(7,11,0),(9,11,0),(0,2,-1),(1,3,-1),(0,4,-1),(2,4,-1),(1,5,-1),(3,5,-1),(0,6,-1),(2,6,-1),(4,6,-1),(1,7,-1),(3,7,-1),(5,7,-1),(0,8,-1),(2,8,-1),(4,8,-1),(6,8,-1),(1,9,-1),(3,9,-1),(5,9,-1),(7,9,-1),(0,10,-1),(2,10,-1),(4,10,-1),(6,10,-1),(8,10,-1),(1,11,-1),(3,11,-1),(5,11,-1),(7,11,-1),(9,11,-1),(0,2,1),(1,3,1),(0,4,1),(2,4,1),(1,5,1),(3,5,1),(0,6,1),(2,6,1),(4,6,1),(1,7,1),(3,7,1),(5,7,1),(0,8,1),(2,8,1),(4,8,1),(6,8,1),(1,9,1),(3,9,1),(5,9,1),(7,9,1),(0,10,1),(2,10,1),(4,10,1),(6,10,1),(8,10,1),(1,11,1),(3,11,1),(5,11,1),(7,11,1),(9,11,1)]

private lemma bulk90 : delta 12 [] (base.drop 90)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk76 : delta 12 [] (base.drop 76)=354 :=
  chunk 14 354 bulk90 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk61 : delta 12 [] (base.drop 61)=3564 :=
  chunk 15 3210 bulk76 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk52 : delta 12 [] (base.drop 52)=7955 :=
  chunk 9 4391 bulk61 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk43 : delta 12 [] (base.drop 43)=15079 :=
  chunk 9 7124 bulk52 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk38 : delta 12 [] (base.drop 38)=20479 :=
  chunk 5 5400 bulk43 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk33 : delta 12 [] (base.drop 33)=27063 :=
  chunk 5 6584 bulk38 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk28 : delta 12 [] (base.drop 28)=34062 :=
  chunk 5 6999 bulk33 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk23 : delta 12 [] (base.drop 23)=40917 :=
  chunk 5 6855 bulk28 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk18 : delta 12 [] (base.drop 18)=48838 :=
  chunk 5 7921 bulk23 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk15 : delta 12 [] (base.drop 15)=54102 :=
  chunk 3 5264 bulk18 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk12 : delta 12 [] (base.drop 12)=59836 :=
  chunk 3 5734 bulk15 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk9 : delta 12 [] (base.drop 9)=65906 :=
  chunk 3 6070 bulk12 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk6 : delta 12 [] (base.drop 6)=72480 :=
  chunk 3 6574 bulk9 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk3 : delta 12 [] (base.drop 3)=79410 :=
  chunk 3 6930 bulk6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 12 [] (base.drop 0)=86760 :=
  chunk 3 7350 bulk3 (by decide +kernel)

lemma base_value : three (natKey (0+2*6)) base=-86760 := by
  rw [base_eq,show delta 12 [] base=86760 from bulk0]

def pre0 : List P := [(0,1,-1),(2,3,-1),(4,5,-1),(6,7,-1),(8,9,-1),(10,11,-1),(0,1,1),(2,3,1),(4,5,1),(6,7,1),(8,9,1),(10,11,1)]

private lemma part0at12 : delta 12 base (pre0.drop 12)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at9 : delta 12 base (pre0.drop 9)=11167 :=
  chunk 3 11167 part0at12 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part0at6 : delta 12 base (pre0.drop 6)=23135 :=
  chunk 3 11968 part0at9 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part0at3 : delta 12 base (pre0.drop 3)=35679 :=
  chunk 3 12544 part0at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 12 base (pre0.drop 0)=49060 :=
  chunk 3 13381 part0at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 0 (fun _ : Fin 6 => 1) (standard 6 0) 3=-123168 := by
  have h : raw 0 (fun _ : Fin 6 => 1) (standard 6 0)=pre0++base := by decide +kernel
  rw [unit_value 0 6 (standard 6 0) pre0 base (-86760) h (by decide) base_value,unit_scaled]
  rw [show delta 12 base pre0=49060 from part0at0]
  decide +kernel

def pre1 : List P := [(0,1,0),(2,3,-1),(4,5,-1),(6,7,-1),(8,9,-1),(10,11,-1),(2,3,1),(4,5,1),(6,7,1),(8,9,1),(10,11,1)]

private lemma part1at11 : delta 12 base (pre1.drop 11)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at9 : delta 12 base (pre1.drop 9)=7357 :=
  chunk 2 7357 part1at11 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part1at6 : delta 12 base (pre1.drop 6)=19055 :=
  chunk 3 11698 part1at9 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part1at3 : delta 12 base (pre1.drop 3)=31317 :=
  chunk 3 12262 part1at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 12 base (pre1.drop 0)=44505 :=
  chunk 3 13188 part1at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 0 (fun _ : Fin 6 => 1) (standard 6 1) 3=-104640 := by
  have h : raw 0 (fun _ : Fin 6 => 1) (standard 6 1)=pre1++base := by decide +kernel
  rw [unit_value 0 6 (standard 6 1) pre1 base (-86760) h (by decide) base_value,unit_scaled]
  rw [show delta 12 base pre1=44505 from part1at0]
  decide +kernel

def pre2 : List P := [(0,1,0),(2,3,0),(4,5,-1),(6,7,-1),(8,9,-1),(10,11,-1),(4,5,1),(6,7,1),(8,9,1),(10,11,1)]

private lemma part2at10 : delta 12 base (pre2.drop 10)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part2at9 : delta 12 base (pre2.drop 9)=3635 :=
  chunk 1 3635 part2at10 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part2at6 : delta 12 base (pre2.drop 6)=15066 :=
  chunk 3 11431 part2at9 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part2at3 : delta 12 base (pre2.drop 3)=27049 :=
  chunk 3 11983 part2at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part2at0 : delta 12 base (pre2.drop 0)=40045 :=
  chunk 3 12996 part2at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 0 (fun _ : Fin 6 => 1) (standard 6 2) 3=-87504 := by
  have h : raw 0 (fun _ : Fin 6 => 1) (standard 6 2)=pre2++base := by decide +kernel
  rw [unit_value 0 6 (standard 6 2) pre2 base (-86760) h (by decide) base_value,unit_scaled]
  rw [show delta 12 base pre2=40045 from part2at0]
  decide +kernel

def pre3 : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,-1),(8,9,-1),(10,11,-1),(6,7,1),(8,9,1),(10,11,1)]

private lemma part3at9 : delta 12 base (pre3.drop 9)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part3at6 : delta 12 base (pre3.drop 6)=11167 :=
  chunk 3 11167 part3at9 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part3at3 : delta 12 base (pre3.drop 3)=22874 :=
  chunk 3 11707 part3at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part3at0 : delta 12 base (pre3.drop 0)=35679 :=
  chunk 3 12805 part3at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value3 : SeatingRadixJets.compute 0 (fun _ : Fin 6 => 1) (standard 6 3) 3=-71712 := by
  have h : raw 0 (fun _ : Fin 6 => 1) (standard 6 3)=pre3++base := by decide +kernel
  rw [unit_value 0 6 (standard 6 3) pre3 base (-86760) h (by decide) base_value,unit_scaled]
  rw [show delta 12 base pre3=35679 from part3at0]
  decide +kernel

def pre4 : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,0),(8,9,-1),(10,11,-1),(8,9,1),(10,11,1)]

private lemma part4at8 : delta 12 base (pre4.drop 8)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part4at6 : delta 12 base (pre4.drop 6)=7357 :=
  chunk 2 7357 part4at8 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part4at3 : delta 12 base (pre4.drop 3)=18883 :=
  chunk 3 11526 part4at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part4at0 : delta 12 base (pre4.drop 0)=31406 :=
  chunk 3 12523 part4at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value4 : SeatingRadixJets.compute 0 (fun _ : Fin 6 => 1) (standard 6 4) 3=-57216 := by
  have h : raw 0 (fun _ : Fin 6 => 1) (standard 6 4)=pre4++base := by decide +kernel
  rw [unit_value 0 6 (standard 6 4) pre4 base (-86760) h (by decide) base_value,unit_scaled]
  rw [show delta 12 base pre4=31406 from part4at0]
  decide +kernel

def pre5 : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,0),(8,9,0),(10,11,-1),(10,11,1)]

private lemma part5at7 : delta 12 base (pre5.drop 7)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part5at6 : delta 12 base (pre5.drop 6)=3635 :=
  chunk 1 3635 part5at7 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part5at3 : delta 12 base (pre5.drop 3)=14981 :=
  chunk 3 11346 part5at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part5at0 : delta 12 base (pre5.drop 0)=27225 :=
  chunk 3 12244 part5at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value5 : SeatingRadixJets.compute 0 (fun _ : Fin 6 => 1) (standard 6 5) 3=-43968 := by
  have h : raw 0 (fun _ : Fin 6 => 1) (standard 6 5)=pre5++base := by decide +kernel
  rw [unit_value 0 6 (standard 6 5) pre5 base (-86760) h (by decide) base_value,unit_scaled]
  rw [show delta 12 base pre5=27225 from part5at0]
  decide +kernel

def pre6 : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,0),(8,9,0),(10,11,0)]

private lemma part6at6 : delta 12 base (pre6.drop 6)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part6at3 : delta 12 base (pre6.drop 3)=11167 :=
  chunk 3 11167 part6at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part6at0 : delta 12 base (pre6.drop 0)=23135 :=
  chunk 3 11968 part6at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value6 : SeatingRadixJets.compute 0 (fun _ : Fin 6 => 1) (standard 6 6) 3=-31920 := by
  have h : raw 0 (fun _ : Fin 6 => 1) (standard 6 6)=pre6++base := by decide +kernel
  rw [unit_value 0 6 (standard 6 6) pre6 base (-86760) h (by decide) base_value,unit_scaled]
  rw [show delta 12 base pre6=23135 from part6at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => -123168
  | 1 => -104640
  | 2 => -87504
  | 3 => -71712
  | 4 => -57216
  | 5 => -43968
  | 6 => -31920
  | _ => 0

lemma checked (b : ℕ) (hb : b≤6) : SeatingRadixJets.compute 0 (fun _ : Fin 6 => 1) (standard 6 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2
  · exact value3
  · exact value4
  · exact value5
  · exact value6

end SeatingCase0x6

namespace SeatingCertifiedSamples

theorem s_0_3_0_6 : SeatingNumericSamples.integer 0 3 0 6=-4651776 := by
  rw [certify 0 6 3 (by decide) SeatingCase0x6.values SeatingCase0x6.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase1x5

def base : List P := [(0,1,0),(0,2,0),(0,3,0),(1,3,0),(0,4,0),(2,4,0),(0,5,0),(1,5,0),(3,5,0),(0,6,0),(2,6,0),(4,6,0),(0,7,0),(1,7,0),(3,7,0),(5,7,0),(0,8,0),(2,8,0),(4,8,0),(6,8,0),(0,9,0),(1,9,0),(3,9,0),(5,9,0),(7,9,0),(0,10,0),(2,10,0),(4,10,0),(6,10,0),(8,10,0),(0,1,-1),(0,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(3,5,-1),(0,6,-1),(2,6,-1),(4,6,-1),(0,7,-1),(1,7,-1),(3,7,-1),(5,7,-1),(0,8,-1),(2,8,-1),(4,8,-1),(6,8,-1),(0,9,-1),(1,9,-1),(3,9,-1),(5,9,-1),(7,9,-1),(0,10,-1),(2,10,-1),(4,10,-1),(6,10,-1),(8,10,-1),(1,3,1),(2,4,1),(1,5,1),(3,5,1),(2,6,1),(4,6,1),(1,7,1),(3,7,1),(5,7,1),(2,8,1),(4,8,1),(6,8,1),(1,9,1),(3,9,1),(5,9,1),(7,9,1),(2,10,1),(4,10,1),(6,10,1),(8,10,1)]

private lemma bulk80 : delta 11 [] (base.drop 80)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk79 : delta 11 [] (base.drop 79)=0 :=
  chunk 1 0 bulk80 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk64 : delta 11 [] (base.drop 64)=540 :=
  chunk 15 540 bulk79 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk49 : delta 11 [] (base.drop 49)=4121 :=
  chunk 15 3581 bulk64 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk40 : delta 11 [] (base.drop 40)=9021 :=
  chunk 9 4900 bulk49 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk31 : delta 11 [] (base.drop 31)=17016 :=
  chunk 9 7995 bulk40 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk26 : delta 11 [] (base.drop 26)=21564 :=
  chunk 5 4548 bulk31 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk21 : delta 11 [] (base.drop 21)=26838 :=
  chunk 5 5274 bulk26 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk16 : delta 11 [] (base.drop 16)=33208 :=
  chunk 5 6370 bulk21 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk11 : delta 11 [] (base.drop 11)=40417 :=
  chunk 5 7209 bulk16 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk6 : delta 11 [] (base.drop 6)=48894 :=
  chunk 5 8477 bulk11 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk3 : delta 11 [] (base.drop 3)=54410 :=
  chunk 3 5516 bulk6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 11 [] (base.drop 0)=60800 :=
  chunk 3 6390 bulk3 (by decide +kernel)

lemma base_value : three (natKey (1+2*5)) base=-60800 := by
  rw [base_eq,show delta 11 [] base=60800 from bulk0]

def pre0 : List P := [(1,2,-1),(3,4,-1),(5,6,-1),(7,8,-1),(9,10,-1),(1,2,1),(3,4,1),(5,6,1),(7,8,1),(9,10,1)]

private lemma part0at10 : delta 11 base (pre0.drop 10)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at9 : delta 11 base (pre0.drop 9)=2782 :=
  chunk 1 2782 part0at10 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part0at6 : delta 11 base (pre0.drop 6)=11582 :=
  chunk 3 8800 part0at9 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part0at3 : delta 11 base (pre0.drop 3)=20940 :=
  chunk 3 9358 part0at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 11 base (pre0.drop 0)=30940 :=
  chunk 3 10000 part0at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 1 (fun _ : Fin 5 => 1) (standard 5 0) 3=-113520 := by
  have h : raw 1 (fun _ : Fin 5 => 1) (standard 5 0)=pre0++base := by decide +kernel
  rw [unit_value 1 5 (standard 5 0) pre0 base (-60800) h (by decide) base_value,unit_scaled]
  rw [show delta 11 base pre0=30940 from part0at0]
  decide +kernel

def pre1 : List P := [(1,2,0),(3,4,-1),(5,6,-1),(7,8,-1),(9,10,-1),(3,4,1),(5,6,1),(7,8,1),(9,10,1)]

private lemma part1at9 : delta 11 base (pre1.drop 9)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at6 : delta 11 base (pre1.drop 6)=8572 :=
  chunk 3 8572 part1at9 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part1at3 : delta 11 base (pre1.drop 3)=17691 :=
  chunk 3 9119 part1at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 11 base (pre1.drop 0)=27450 :=
  chunk 3 9759 part1at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 1 (fun _ : Fin 5 => 1) (standard 5 1) 3=-96480 := by
  have h : raw 1 (fun _ : Fin 5 => 1) (standard 5 1)=pre1++base := by decide +kernel
  rw [unit_value 1 5 (standard 5 1) pre1 base (-60800) h (by decide) base_value,unit_scaled]
  rw [show delta 11 base pre1=27450 from part1at0]
  decide +kernel

def pre2 : List P := [(1,2,0),(3,4,0),(5,6,-1),(7,8,-1),(9,10,-1),(5,6,1),(7,8,1),(9,10,1)]

private lemma part2at8 : delta 11 base (pre2.drop 8)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part2at6 : delta 11 base (pre2.drop 6)=5639 :=
  chunk 2 5639 part2at8 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part2at3 : delta 11 base (pre2.drop 3)=14522 :=
  chunk 3 8883 part2at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part2at0 : delta 11 base (pre2.drop 0)=24043 :=
  chunk 3 9521 part2at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 1 (fun _ : Fin 5 => 1) (standard 5 2) 3=-80784 := by
  have h : raw 1 (fun _ : Fin 5 => 1) (standard 5 2)=pre2++base := by decide +kernel
  rw [unit_value 1 5 (standard 5 2) pre2 base (-60800) h (by decide) base_value,unit_scaled]
  rw [show delta 11 base pre2=24043 from part2at0]
  decide +kernel

def pre3 : List P := [(1,2,0),(3,4,0),(5,6,0),(7,8,-1),(9,10,-1),(7,8,1),(9,10,1)]

private lemma part3at7 : delta 11 base (pre3.drop 7)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part3at6 : delta 11 base (pre3.drop 6)=2782 :=
  chunk 1 2782 part3at7 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part3at3 : delta 11 base (pre3.drop 3)=11432 :=
  chunk 3 8650 part3at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part3at0 : delta 11 base (pre3.drop 0)=20718 :=
  chunk 3 9286 part3at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value3 : SeatingRadixJets.compute 1 (fun _ : Fin 5 => 1) (standard 5 3) 3=-66384 := by
  have h : raw 1 (fun _ : Fin 5 => 1) (standard 5 3)=pre3++base := by decide +kernel
  rw [unit_value 1 5 (standard 5 3) pre3 base (-60800) h (by decide) base_value,unit_scaled]
  rw [show delta 11 base pre3=20718 from part3at0]
  decide +kernel

def pre4 : List P := [(1,2,0),(3,4,0),(5,6,0),(7,8,0),(9,10,-1),(9,10,1)]

private lemma part4at6 : delta 11 base (pre4.drop 6)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part4at3 : delta 11 base (pre4.drop 3)=8428 :=
  chunk 3 8428 part4at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part4at0 : delta 11 base (pre4.drop 0)=17474 :=
  chunk 3 9046 part4at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value4 : SeatingRadixJets.compute 1 (fun _ : Fin 5 => 1) (standard 5 4) 3=-53232 := by
  have h : raw 1 (fun _ : Fin 5 => 1) (standard 5 4)=pre4++base := by decide +kernel
  rw [unit_value 1 5 (standard 5 4) pre4 base (-60800) h (by decide) base_value,unit_scaled]
  rw [show delta 11 base pre4=17474 from part4at0]
  decide +kernel

def pre5 : List P := [(1,2,0),(3,4,0),(5,6,0),(7,8,0),(9,10,0)]

private lemma part5at5 : delta 11 base (pre5.drop 5)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part5at3 : delta 11 base (pre5.drop 3)=5501 :=
  chunk 2 5501 part5at5 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part5at0 : delta 11 base (pre5.drop 0)=14310 :=
  chunk 3 8809 part5at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value5 : SeatingRadixJets.compute 1 (fun _ : Fin 5 => 1) (standard 5 5) 3=-41280 := by
  have h : raw 1 (fun _ : Fin 5 => 1) (standard 5 5)=pre5++base := by decide +kernel
  rw [unit_value 1 5 (standard 5 5) pre5 base (-60800) h (by decide) base_value,unit_scaled]
  rw [show delta 11 base pre5=14310 from part5at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => -113520
  | 1 => -96480
  | 2 => -80784
  | 3 => -66384
  | 4 => -53232
  | 5 => -41280
  | _ => 0

lemma checked (b : ℕ) (hb : b≤5) : SeatingRadixJets.compute 1 (fun _ : Fin 5 => 1) (standard 5 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2
  · exact value3
  · exact value4
  · exact value5

end SeatingCase1x5

namespace SeatingCertifiedSamples

theorem s_0_3_1_5 : SeatingNumericSamples.integer 0 3 1 5=-2375040 := by
  rw [certify 1 5 3 (by decide) SeatingCase1x5.values SeatingCase1x5.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase2x4

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(0,4,0),(1,4,0),(2,4,0),(0,5,0),(1,5,0),(3,5,0),(0,6,0),(1,6,0),(2,6,0),(4,6,0),(0,7,0),(1,7,0),(3,7,0),(5,7,0),(0,8,0),(1,8,0),(2,8,0),(4,8,0),(6,8,0),(0,9,0),(1,9,0),(3,9,0),(5,9,0),(7,9,0),(0,2,-1),(1,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(1,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(3,5,-1),(0,6,-1),(1,6,-1),(2,6,-1),(4,6,-1),(0,7,-1),(1,7,-1),(3,7,-1),(5,7,-1),(0,8,-1),(1,8,-1),(2,8,-1),(4,8,-1),(6,8,-1),(0,9,-1),(1,9,-1),(3,9,-1),(5,9,-1),(7,9,-1),(2,4,1),(3,5,1),(2,6,1),(4,6,1),(3,7,1),(5,7,1),(2,8,1),(4,8,1),(6,8,1),(3,9,1),(5,9,1),(7,9,1)]

private lemma bulk69 : delta 10 [] (base.drop 69)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk68 : delta 10 [] (base.drop 68)=0 :=
  chunk 1 0 bulk69 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk53 : delta 10 [] (base.drop 53)=494 :=
  chunk 15 494 bulk68 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk38 : delta 10 [] (base.drop 38)=4060 :=
  chunk 15 3566 bulk53 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk29 : delta 10 [] (base.drop 29)=9152 :=
  chunk 9 5092 bulk38 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk20 : delta 10 [] (base.drop 20)=14988 :=
  chunk 9 5836 bulk29 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk15 : delta 10 [] (base.drop 15)=19486 :=
  chunk 5 4498 bulk20 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk10 : delta 10 [] (base.drop 10)=24716 :=
  chunk 5 5230 bulk15 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk5 : delta 10 [] (base.drop 5)=31225 :=
  chunk 5 6509 bulk10 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 10 [] (base.drop 0)=38442 :=
  chunk 5 7217 bulk5 (by decide +kernel)

lemma base_value : three (natKey (2+2*4)) base=-38442 := by
  rw [base_eq,show delta 10 [] base=38442 from bulk0]

def pre0 : List P := [(2,3,-1),(4,5,-1),(6,7,-1),(8,9,-1),(2,3,1),(4,5,1),(6,7,1),(8,9,1)]

private lemma part0at8 : delta 10 base (pre0.drop 8)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at3 : delta 10 base (pre0.drop 3)=10461 :=
  chunk 5 10461 part0at8 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 10 base (pre0.drop 0)=17368 :=
  chunk 3 6907 part0at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 2 (fun _ : Fin 4 => 1) (standard 4 0) 3=-76800 := by
  have h : raw 2 (fun _ : Fin 4 => 1) (standard 4 0)=pre0++base := by decide +kernel
  rw [unit_value 2 4 (standard 4 0) pre0 base (-38442) h (by decide) base_value,unit_scaled]
  rw [show delta 10 base pre0=17368 from part0at0]
  decide +kernel

def pre1 : List P := [(2,3,0),(4,5,-1),(6,7,-1),(8,9,-1),(4,5,1),(6,7,1),(8,9,1)]

private lemma part1at7 : delta 10 base (pre1.drop 7)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at3 : delta 10 base (pre1.drop 3)=8228 :=
  chunk 4 8228 part1at7 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 10 base (pre1.drop 0)=14874 :=
  chunk 3 6646 part1at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 2 (fun _ : Fin 4 => 1) (standard 4 1) 3=-63648 := by
  have h : raw 2 (fun _ : Fin 4 => 1) (standard 4 1)=pre1++base := by decide +kernel
  rw [unit_value 2 4 (standard 4 1) pre1 base (-38442) h (by decide) base_value,unit_scaled]
  rw [show delta 10 base pre1=14874 from part1at0]
  decide +kernel

def pre2 : List P := [(2,3,0),(4,5,0),(6,7,-1),(8,9,-1),(6,7,1),(8,9,1)]

private lemma part2at6 : delta 10 base (pre2.drop 6)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part2at3 : delta 10 base (pre2.drop 3)=6060 :=
  chunk 3 6060 part2at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part2at0 : delta 10 base (pre2.drop 0)=12450 :=
  chunk 3 6390 part2at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 2 (fun _ : Fin 4 => 1) (standard 4 2) 3=-51696 := by
  have h : raw 2 (fun _ : Fin 4 => 1) (standard 4 2)=pre2++base := by decide +kernel
  rw [unit_value 2 4 (standard 4 2) pre2 base (-38442) h (by decide) base_value,unit_scaled]
  rw [show delta 10 base pre2=12450 from part2at0]
  decide +kernel

def pre3 : List P := [(2,3,0),(4,5,0),(6,7,0),(8,9,-1),(8,9,1)]

private lemma part3at5 : delta 10 base (pre3.drop 5)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part3at0 : delta 10 base (pre3.drop 0)=10095 :=
  chunk 5 10095 part3at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value3 : SeatingRadixJets.compute 2 (fun _ : Fin 4 => 1) (standard 4 3) 3=-40896 := by
  have h : raw 2 (fun _ : Fin 4 => 1) (standard 4 3)=pre3++base := by decide +kernel
  rw [unit_value 2 4 (standard 4 3) pre3 base (-38442) h (by decide) base_value,unit_scaled]
  rw [show delta 10 base pre3=10095 from part3at0]
  decide +kernel

def pre4 : List P := [(2,3,0),(4,5,0),(6,7,0),(8,9,0)]

private lemma part4at4 : delta 10 base (pre4.drop 4)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part4at0 : delta 10 base (pre4.drop 0)=7808 :=
  chunk 4 7808 part4at4 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value4 : SeatingRadixJets.compute 2 (fun _ : Fin 4 => 1) (standard 4 4) 3=-31200 := by
  have h : raw 2 (fun _ : Fin 4 => 1) (standard 4 4)=pre4++base := by decide +kernel
  rw [unit_value 2 4 (standard 4 4) pre4 base (-38442) h (by decide) base_value,unit_scaled]
  rw [show delta 10 base pre4=7808 from part4at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => -76800
  | 1 => -63648
  | 2 => -51696
  | 3 => -40896
  | 4 => -31200
  | _ => 0

lemma checked (b : ℕ) (hb : b≤4) : SeatingRadixJets.compute 2 (fun _ : Fin 4 => 1) (standard 4 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2
  · exact value3
  · exact value4

end SeatingCase2x4

namespace SeatingCertifiedSamples

theorem s_0_3_2_4 : SeatingNumericSamples.integer 0 3 2 4=-836352 := by
  rw [certify 2 4 3 (by decide) SeatingCase2x4.values SeatingCase2x4.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase3x3

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0),(0,4,0),(1,4,0),(2,4,0),(0,5,0),(1,5,0),(2,5,0),(3,5,0),(0,6,0),(1,6,0),(2,6,0),(4,6,0),(0,7,0),(1,7,0),(2,7,0),(3,7,0),(5,7,0),(0,8,0),(1,8,0),(2,8,0),(4,8,0),(6,8,0),(0,3,-1),(1,3,-1),(2,3,-1),(0,4,-1),(1,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(2,5,-1),(3,5,-1),(0,6,-1),(1,6,-1),(2,6,-1),(4,6,-1),(0,7,-1),(1,7,-1),(2,7,-1),(3,7,-1),(5,7,-1),(0,8,-1),(1,8,-1),(2,8,-1),(4,8,-1),(6,8,-1),(3,5,1),(4,6,1),(3,7,1),(5,7,1),(4,8,1),(6,8,1)]

private lemma bulk57 : delta 9 [] (base.drop 57)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk43 : delta 9 [] (base.drop 43)=308 :=
  chunk 14 308 bulk57 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk28 : delta 9 [] (base.drop 28)=3377 :=
  chunk 15 3069 bulk43 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk19 : delta 9 [] (base.drop 19)=6752 :=
  chunk 9 3375 bulk28 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk10 : delta 9 [] (base.drop 10)=12334 :=
  chunk 9 5582 bulk19 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk5 : delta 9 [] (base.drop 5)=16624 :=
  chunk 5 4290 bulk10 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 9 [] (base.drop 0)=20961 :=
  chunk 5 4337 bulk5 (by decide +kernel)

lemma base_value : three (natKey (3+2*3)) base=-20961 := by
  rw [base_eq,show delta 9 [] base=20961 from bulk0]

def pre0 : List P := [(3,4,-1),(5,6,-1),(7,8,-1),(3,4,1),(5,6,1),(7,8,1)]

private lemma part0at6 : delta 9 base (pre0.drop 6)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at5 : delta 9 base (pre0.drop 5)=1260 :=
  chunk 1 1260 part0at6 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 9 base (pre0.drop 0)=8156 :=
  chunk 5 6896 part0at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 3 (fun _ : Fin 3 => 1) (standard 3 0) 3=-31632 := by
  have h : raw 3 (fun _ : Fin 3 => 1) (standard 3 0)=pre0++base := by decide +kernel
  rw [unit_value 3 3 (standard 3 0) pre0 base (-20961) h (by decide) base_value,unit_scaled]
  rw [show delta 9 base pre0=8156 from part0at0]
  decide +kernel

def pre1 : List P := [(3,4,0),(5,6,-1),(7,8,-1),(5,6,1),(7,8,1)]

private lemma part1at5 : delta 9 base (pre1.drop 5)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 9 base (pre1.drop 0)=6549 :=
  chunk 5 6549 part1at5 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 3 (fun _ : Fin 3 => 1) (standard 3 1) 3=-23904 := by
  have h : raw 3 (fun _ : Fin 3 => 1) (standard 3 1)=pre1++base := by decide +kernel
  rw [unit_value 3 3 (standard 3 1) pre1 base (-20961) h (by decide) base_value,unit_scaled]
  rw [show delta 9 base pre1=6549 from part1at0]
  decide +kernel

def pre2 : List P := [(3,4,0),(5,6,0),(7,8,-1),(7,8,1)]

private lemma part2at4 : delta 9 base (pre2.drop 4)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part2at0 : delta 9 base (pre2.drop 0)=4998 :=
  chunk 4 4998 part2at4 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 3 (fun _ : Fin 3 => 1) (standard 3 2) 3=-17136 := by
  have h : raw 3 (fun _ : Fin 3 => 1) (standard 3 2)=pre2++base := by decide +kernel
  rw [unit_value 3 3 (standard 3 2) pre2 base (-20961) h (by decide) base_value,unit_scaled]
  rw [show delta 9 base pre2=4998 from part2at0]
  decide +kernel

def pre3 : List P := [(3,4,0),(5,6,0),(7,8,0)]

private lemma part3at3 : delta 9 base (pre3.drop 3)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part3at0 : delta 9 base (pre3.drop 0)=3502 :=
  chunk 3 3502 part3at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value3 : SeatingRadixJets.compute 3 (fun _ : Fin 3 => 1) (standard 3 3) 3=-11280 := by
  have h : raw 3 (fun _ : Fin 3 => 1) (standard 3 3)=pre3++base := by decide +kernel
  rw [unit_value 3 3 (standard 3 3) pre3 base (-20961) h (by decide) base_value,unit_scaled]
  rw [show delta 9 base pre3=3502 from part3at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => -31632
  | 1 => -23904
  | 2 => -17136
  | 3 => -11280
  | _ => 0

lemma checked (b : ℕ) (hb : b≤3) : SeatingRadixJets.compute 3 (fun _ : Fin 3 => 1) (standard 3 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2
  · exact value3

end SeatingCase3x3

namespace SeatingCertifiedSamples

theorem s_0_3_3_3 : SeatingNumericSamples.integer 0 3 3 3=-166032 := by
  rw [certify 3 3 3 (by decide) SeatingCase3x3.values SeatingCase3x3.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase4x2

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0),(0,4,0),(1,4,0),(2,4,0),(3,4,0),(0,5,0),(1,5,0),(2,5,0),(3,5,0),(0,6,0),(1,6,0),(2,6,0),(3,6,0),(4,6,0),(0,7,0),(1,7,0),(2,7,0),(3,7,0),(5,7,0),(0,4,-1),(1,4,-1),(2,4,-1),(3,4,-1),(0,5,-1),(1,5,-1),(2,5,-1),(3,5,-1),(0,6,-1),(1,6,-1),(2,6,-1),(3,6,-1),(4,6,-1),(0,7,-1),(1,7,-1),(2,7,-1),(3,7,-1),(5,7,-1),(4,6,1),(5,7,1)]

private lemma bulk44 : delta 8 [] (base.drop 44)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk33 : delta 8 [] (base.drop 33)=144 :=
  chunk 11 144 bulk44 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk18 : delta 8 [] (base.drop 18)=2048 :=
  chunk 15 1904 bulk33 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk9 : delta 8 [] (base.drop 9)=5008 :=
  chunk 9 2960 bulk18 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 8 [] (base.drop 0)=9022 :=
  chunk 9 4014 bulk9 (by decide +kernel)

lemma base_value : three (natKey (4+2*2)) base=-9022 := by
  rw [base_eq,show delta 8 [] base=9022 from bulk0]

def pre0 : List P := [(4,5,-1),(6,7,-1),(4,5,1),(6,7,1)]

private lemma part0at4 : delta 8 base (pre0.drop 4)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 8 base (pre0.drop 0)=2808 :=
  chunk 4 2808 part0at4 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 4 (fun _ : Fin 2 => 1) (standard 2 0) 3=-672 := by
  have h : raw 4 (fun _ : Fin 2 => 1) (standard 2 0)=pre0++base := by decide +kernel
  rw [unit_value 4 2 (standard 2 0) pre0 base (-9022) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre0=2808 from part0at0]
  decide +kernel

def pre1 : List P := [(4,5,0),(6,7,-1),(6,7,1)]

private lemma part1at3 : delta 8 base (pre1.drop 3)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 8 base (pre1.drop 0)=1936 :=
  chunk 3 1936 part1at3 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 4 (fun _ : Fin 2 => 1) (standard 2 1) 3=1536 := by
  have h : raw 4 (fun _ : Fin 2 => 1) (standard 2 1)=pre1++base := by decide +kernel
  rw [unit_value 4 2 (standard 2 1) pre1 base (-9022) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre1=1936 from part1at0]
  decide +kernel

def pre2 : List P := [(4,5,0),(6,7,0)]

private lemma part2at2 : delta 8 base (pre2.drop 2)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part2at0 : delta 8 base (pre2.drop 0)=1105 :=
  chunk 2 1105 part2at2 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value2 : SeatingRadixJets.compute 4 (fun _ : Fin 2 => 1) (standard 2 2) 3=3120 := by
  have h : raw 4 (fun _ : Fin 2 => 1) (standard 2 2)=pre2++base := by decide +kernel
  rw [unit_value 4 2 (standard 2 2) pre2 base (-9022) h (by decide) base_value,unit_scaled]
  rw [show delta 8 base pre2=1105 from part2at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => -672
  | 1 => 1536
  | 2 => 3120
  | _ => 0

lemma checked (b : ℕ) (hb : b≤2) : SeatingRadixJets.compute 4 (fun _ : Fin 2 => 1) (standard 2 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1
  · exact value2

end SeatingCase4x2

namespace SeatingCertifiedSamples

theorem s_0_3_4_2 : SeatingNumericSamples.integer 0 3 4 2=5520 := by
  rw [certify 4 2 3 (by decide) SeatingCase4x2.values SeatingCase4x2.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

open SeatingPivotBlocks SeatingPivotMasks

namespace SeatingCase5x1

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0),(0,4,0),(1,4,0),(2,4,0),(3,4,0),(0,5,0),(1,5,0),(2,5,0),(3,5,0),(4,5,0),(0,6,0),(1,6,0),(2,6,0),(3,6,0),(4,6,0),(0,5,-1),(1,5,-1),(2,5,-1),(3,5,-1),(4,5,-1),(0,6,-1),(1,6,-1),(2,6,-1),(3,6,-1),(4,6,-1)]

private lemma bulk30 : delta 7 [] (base.drop 30)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma bulk15 : delta 7 [] (base.drop 15)=370 :=
  chunk 15 370 bulk30 (by decide +kernel)

set_option maxRecDepth 30000 in
private lemma bulk0 : delta 7 [] (base.drop 0)=2490 :=
  chunk 15 2120 bulk15 (by decide +kernel)

lemma base_value : three (natKey (5+2*1)) base=-2490 := by
  rw [base_eq,show delta 7 [] base=2490 from bulk0]

def pre0 : List P := [(5,6,-1),(5,6,1)]

private lemma part0at2 : delta 7 base (pre0.drop 2)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part0at0 : delta 7 base (pre0.drop 0)=490 :=
  chunk 2 490 part0at2 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 5 (fun _ : Fin 1 => 1) (standard 1 0) 3=3792 := by
  have h : raw 5 (fun _ : Fin 1 => 1) (standard 1 0)=pre0++base := by decide +kernel
  rw [unit_value 5 1 (standard 1 0) pre0 base (-2490) h (by decide) base_value,unit_scaled]
  rw [show delta 7 base pre0=490 from part0at0]
  decide +kernel

def pre1 : List P := [(5,6,0)]

private lemma part1at1 : delta 7 base (pre1.drop 1)=0 := last _ _ _ _ (by decide)

set_option maxRecDepth 30000 in
private lemma part1at0 : delta 7 base (pre1.drop 0)=155 :=
  chunk 1 155 part1at1 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value1 : SeatingRadixJets.compute 5 (fun _ : Fin 1 => 1) (standard 1 1) 3=2400 := by
  have h : raw 5 (fun _ : Fin 1 => 1) (standard 1 1)=pre1++base := by decide +kernel
  rw [unit_value 5 1 (standard 1 1) pre1 base (-2490) h (by decide) base_value,unit_scaled]
  rw [show delta 7 base pre1=155 from part1at0]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 3792
  | 1 => 2400
  | _ => 0

lemma checked (b : ℕ) (hb : b≤1) : SeatingRadixJets.compute 5 (fun _ : Fin 1 => 1) (standard 1 b) 3=values b := by
  interval_cases b
  · exact value0
  · exact value1

end SeatingCase5x1

namespace SeatingCertifiedSamples

theorem s_0_3_5_1 : SeatingNumericSamples.integer 0 3 5 1=6192 := by
  rw [certify 5 1 3 (by decide) SeatingCase5x1.values SeatingCase5x1.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSignOrbits SeatingOrderedSamples SeatingRadixJets SeatingPackedNaturals SeatingExactJet

namespace SeatingCase6x0

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0),(0,4,0),(1,4,0),(2,4,0),(3,4,0),(0,5,0),(1,5,0),(2,5,0),(3,5,0),(4,5,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma base_value : three (natKey (6+2*0)) base=-225 := by decide +kernel

def pre0 : List P := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma value0 : SeatingRadixJets.compute 6 (fun _ : Fin 0 => 1) (standard 0 0) 3=0 := by
  have h : raw 6 (fun _ : Fin 0 => 1) (standard 0 0)=pre0++base := by decide +kernel
  rw [unit_value 6 0 (standard 0 0) pre0 base (-225) h (by decide) base_value]
  decide +kernel

def values : ℕ → ℤ
  | 0 => 0
  | _ => 0

lemma checked (b : ℕ) (hb : b≤0) : SeatingRadixJets.compute 6 (fun _ : Fin 0 => 1) (standard 0 b) 3=values b := by
  interval_cases b
  · exact value0

end SeatingCase6x0

namespace SeatingCertifiedSamples

theorem s_0_3_6_0 : SeatingNumericSamples.integer 0 3 6 0=0 := by
  rw [certify 6 0 3 (by decide) SeatingCase6x0.values SeatingCase6x0.checked]
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingCertifiedSamples

theorem s_1_2_0_0 : SeatingNumericSamples.integer 1 2 0 0=0 := by
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase0x1

def base : List P := []

def pre0m : List P := [(0,1,0),(0,1,-2),(0,1,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 0 (weighted (lastExtra 1)) (signs 1 0 false) 2=-96 := by
  have h : raw 0 (weighted (lastExtra 1)) (signs 1 0 false)=pre0m++base := by decide +kernel
  refine (two_value 0 1 (weighted (lastExtra 1)) (signs 1 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(0,1,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 0 (weighted (lastExtra 1)) (signs 1 0 true) 2=192 := by
  have h : raw 0 (weighted (lastExtra 1)) (signs 1 0 true)=pre0p++base := by decide +kernel
  refine (two_value 0 1 (weighted (lastExtra 1)) (signs 1 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | _,false => -96
  | _,true => 192

lemma checked (b : ℕ) (hb : b≤1) (z : Bool) : compute 0 (weighted (lastExtra 1)) (signs 1 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · have eq : signs 1 1 false=signs 1 0 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 0 (weighted (lastExtra 1)) t 2) eq).trans val0m
  · have eq : signs 1 1 true=signs 1 0 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 0 (weighted (lastExtra 1)) t 2) eq).trans val0p

end SeatingExtraCase0x1

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_0_1 : SeatingNumericSamples.integer 1 2 0 1=96 := by
  refine (SeatingSingleExtra.certify 0 1 SeatingShapeCounts.c1 SeatingExtraCase0x1.values SeatingExtraCase0x1.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingCertifiedSamples

theorem s_1_2_1_0 : SeatingNumericSamples.integer 1 2 1 0=0 := by
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase0x2

def base : List P := [(0,2,0),(1,3,0),(0,2,-1),(1,3,-1),(0,2,1),(1,3,1),(0,2,-2),(1,3,-2)]

def pre0m : List P := [(2,3,0),(0,1,-1),(0,1,1),(2,3,-2),(2,3,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 0 (weighted (lastExtra 2)) (signs 2 0 false) 2=-144 := by
  have h : raw 0 (weighted (lastExtra 2)) (signs 2 0 false)=pre0m++base := by decide +kernel
  refine (two_value 0 2 (weighted (lastExtra 2)) (signs 2 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(2,3,0),(0,1,-1),(0,1,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 0 (weighted (lastExtra 2)) (signs 2 0 true) 2=-144 := by
  have h : raw 0 (weighted (lastExtra 2)) (signs 2 0 true)=pre0p++base := by decide +kernel
  refine (two_value 0 2 (weighted (lastExtra 2)) (signs 2 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1m : List P := [(0,1,0),(2,3,0),(2,3,-2),(2,3,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1m : compute 0 (weighted (lastExtra 2)) (signs 2 1 false) 2=-192 := by
  have h : raw 0 (weighted (lastExtra 2)) (signs 2 1 false)=pre1m++base := by decide +kernel
  refine (two_value 0 2 (weighted (lastExtra 2)) (signs 2 1 false) (pre1m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1p : List P := [(0,1,0),(2,3,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1p : compute 0 (weighted (lastExtra 2)) (signs 2 1 true) 2=-96 := by
  have h : raw 0 (weighted (lastExtra 2)) (signs 2 1 true)=pre1p++base := by decide +kernel
  refine (two_value 0 2 (weighted (lastExtra 2)) (signs 2 1 true) (pre1p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | 0,false => -144
  | 0,true => -144
  | _,false => -192
  | _,true => -96

lemma checked (b : ℕ) (hb : b≤2) (z : Bool) : compute 0 (weighted (lastExtra 2)) (signs 2 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · exact val1m
  · exact val1p
  · have eq : signs 2 2 false=signs 2 1 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 0 (weighted (lastExtra 2)) t 2) eq).trans val1m
  · have eq : signs 2 2 true=signs 2 1 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 0 (weighted (lastExtra 2)) t 2) eq).trans val1p

end SeatingExtraCase0x2

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_0_2 : SeatingNumericSamples.integer 1 2 0 2=-1152 := by
  refine (SeatingSingleExtra.certify 0 2 SeatingShapeCounts.c2 SeatingExtraCase0x2.values SeatingExtraCase0x2.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase1x1

def base : List P := [(0,1,0),(0,2,0),(0,1,-1),(0,2,-1),(0,1,-2),(0,2,-2)]

def pre0m : List P := [(1,2,0),(1,2,-2),(1,2,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 1 (weighted (lastExtra 1)) (signs 1 0 false) 2=-336 := by
  have h : raw 1 (weighted (lastExtra 1)) (signs 1 0 false)=pre0m++base := by decide +kernel
  refine (two_value 1 1 (weighted (lastExtra 1)) (signs 1 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(1,2,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 1 (weighted (lastExtra 1)) (signs 1 0 true) 2=-240 := by
  have h : raw 1 (weighted (lastExtra 1)) (signs 1 0 true)=pre0p++base := by decide +kernel
  refine (two_value 1 1 (weighted (lastExtra 1)) (signs 1 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | _,false => -336
  | _,true => -240

lemma checked (b : ℕ) (hb : b≤1) (z : Bool) : compute 1 (weighted (lastExtra 1)) (signs 1 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · have eq : signs 1 1 false=signs 1 0 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 1 (weighted (lastExtra 1)) t 2) eq).trans val0m
  · have eq : signs 1 1 true=signs 1 0 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 1 (weighted (lastExtra 1)) t 2) eq).trans val0p

end SeatingExtraCase1x1

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_1_1 : SeatingNumericSamples.integer 1 2 1 1=-576 := by
  refine (SeatingSingleExtra.certify 1 1 SeatingShapeCounts.c1 SeatingExtraCase1x1.values SeatingExtraCase1x1.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingCertifiedSamples

theorem s_1_2_2_0 : SeatingNumericSamples.integer 1 2 2 0=0 := by
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase0x3

def base : List P := [(0,2,0),(1,3,0),(0,4,0),(2,4,0),(1,5,0),(3,5,0),(0,2,-1),(1,3,-1),(0,4,-1),(2,4,-1),(1,5,-1),(3,5,-1),(0,2,1),(1,3,1),(0,4,1),(2,4,1),(1,5,1),(3,5,1),(0,4,-2),(2,4,-2),(1,5,-2),(3,5,-2)]

def pre0m : List P := [(4,5,0),(0,1,-1),(2,3,-1),(0,1,1),(2,3,1),(4,5,-2),(4,5,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 0 (weighted (lastExtra 3)) (signs 3 0 false) 2=384 := by
  have h : raw 0 (weighted (lastExtra 3)) (signs 3 0 false)=pre0m++base := by decide +kernel
  refine (two_value 0 3 (weighted (lastExtra 3)) (signs 3 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(4,5,0),(0,1,-1),(2,3,-1),(0,1,1),(2,3,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 0 (weighted (lastExtra 3)) (signs 3 0 true) 2=-96 := by
  have h : raw 0 (weighted (lastExtra 3)) (signs 3 0 true)=pre0p++base := by decide +kernel
  refine (two_value 0 3 (weighted (lastExtra 3)) (signs 3 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1m : List P := [(0,1,0),(4,5,0),(2,3,-1),(2,3,1),(4,5,-2),(4,5,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1m : compute 0 (weighted (lastExtra 3)) (signs 3 1 false) 2=96 := by
  have h : raw 0 (weighted (lastExtra 3)) (signs 3 1 false)=pre1m++base := by decide +kernel
  refine (two_value 0 3 (weighted (lastExtra 3)) (signs 3 1 false) (pre1m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1p : List P := [(0,1,0),(4,5,0),(2,3,-1),(2,3,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1p : compute 0 (weighted (lastExtra 3)) (signs 3 1 true) 2=-288 := by
  have h : raw 0 (weighted (lastExtra 3)) (signs 3 1 true)=pre1p++base := by decide +kernel
  refine (two_value 0 3 (weighted (lastExtra 3)) (signs 3 1 true) (pre1p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2m : List P := [(0,1,0),(2,3,0),(4,5,0),(4,5,-2),(4,5,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2m : compute 0 (weighted (lastExtra 3)) (signs 3 2 false) 2=-144 := by
  have h : raw 0 (weighted (lastExtra 3)) (signs 3 2 false)=pre2m++base := by decide +kernel
  refine (two_value 0 3 (weighted (lastExtra 3)) (signs 3 2 false) (pre2m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2p : List P := [(0,1,0),(2,3,0),(4,5,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2p : compute 0 (weighted (lastExtra 3)) (signs 3 2 true) 2=-432 := by
  have h : raw 0 (weighted (lastExtra 3)) (signs 3 2 true)=pre2p++base := by decide +kernel
  refine (two_value 0 3 (weighted (lastExtra 3)) (signs 3 2 true) (pre2p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | 0,false => 384
  | 0,true => -96
  | 1,false => 96
  | 1,true => -288
  | _,false => -144
  | _,true => -432

lemma checked (b : ℕ) (hb : b≤3) (z : Bool) : compute 0 (weighted (lastExtra 3)) (signs 3 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · exact val1m
  · exact val1p
  · exact val2m
  · exact val2p
  · have eq : signs 3 3 false=signs 3 2 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 0 (weighted (lastExtra 3)) t 2) eq).trans val2m
  · have eq : signs 3 3 true=signs 3 2 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 0 (weighted (lastExtra 3)) t 2) eq).trans val2p

end SeatingExtraCase0x3

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_0_3 : SeatingNumericSamples.integer 1 2 0 3=-2016 := by
  refine (SeatingSingleExtra.certify 0 3 SeatingShapeCounts.c3 SeatingExtraCase0x3.values SeatingExtraCase0x3.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase1x2

def base : List P := [(0,1,0),(0,2,0),(0,3,0),(1,3,0),(0,4,0),(2,4,0),(0,1,-1),(0,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(2,4,-1),(1,3,1),(2,4,1),(0,3,-2),(1,3,-2),(0,4,-2),(2,4,-2)]

def pre0m : List P := [(3,4,0),(1,2,-1),(1,2,1),(3,4,-2),(3,4,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 1 (weighted (lastExtra 2)) (signs 2 0 false) 2=240 := by
  have h : raw 1 (weighted (lastExtra 2)) (signs 2 0 false)=pre0m++base := by decide +kernel
  refine (two_value 1 2 (weighted (lastExtra 2)) (signs 2 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(3,4,0),(1,2,-1),(1,2,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 1 (weighted (lastExtra 2)) (signs 2 0 true) 2=-144 := by
  have h : raw 1 (weighted (lastExtra 2)) (signs 2 0 true)=pre0p++base := by decide +kernel
  refine (two_value 1 2 (weighted (lastExtra 2)) (signs 2 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1m : List P := [(1,2,0),(3,4,0),(3,4,-2),(3,4,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1m : compute 1 (weighted (lastExtra 2)) (signs 2 1 false) 2=-48 := by
  have h : raw 1 (weighted (lastExtra 2)) (signs 2 1 false)=pre1m++base := by decide +kernel
  refine (two_value 1 2 (weighted (lastExtra 2)) (signs 2 1 false) (pre1m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1p : List P := [(1,2,0),(3,4,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1p : compute 1 (weighted (lastExtra 2)) (signs 2 1 true) 2=-336 := by
  have h : raw 1 (weighted (lastExtra 2)) (signs 2 1 true)=pre1p++base := by decide +kernel
  refine (two_value 1 2 (weighted (lastExtra 2)) (signs 2 1 true) (pre1p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | 0,false => 240
  | 0,true => -144
  | _,false => -48
  | _,true => -336

lemma checked (b : ℕ) (hb : b≤2) (z : Bool) : compute 1 (weighted (lastExtra 2)) (signs 2 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · exact val1m
  · exact val1p
  · have eq : signs 2 2 false=signs 2 1 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 1 (weighted (lastExtra 2)) t 2) eq).trans val1m
  · have eq : signs 2 2 true=signs 2 1 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 1 (weighted (lastExtra 2)) t 2) eq).trans val1p

end SeatingExtraCase1x2

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_1_2 : SeatingNumericSamples.integer 1 2 1 2=-576 := by
  refine (SeatingSingleExtra.certify 1 2 SeatingShapeCounts.c2 SeatingExtraCase1x2.values SeatingExtraCase1x2.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase2x1

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(0,2,-1),(1,2,-1),(0,3,-1),(1,3,-1),(0,2,-2),(1,2,-2),(0,3,-2),(1,3,-2)]

def pre0m : List P := [(2,3,0),(2,3,-2),(2,3,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 2 (weighted (lastExtra 1)) (signs 1 0 false) 2=-288 := by
  have h : raw 2 (weighted (lastExtra 1)) (signs 1 0 false)=pre0m++base := by decide +kernel
  refine (two_value 2 1 (weighted (lastExtra 1)) (signs 1 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(2,3,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 2 (weighted (lastExtra 1)) (signs 1 0 true) 2=-384 := by
  have h : raw 2 (weighted (lastExtra 1)) (signs 1 0 true)=pre0p++base := by decide +kernel
  refine (two_value 2 1 (weighted (lastExtra 1)) (signs 1 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | _,false => -288
  | _,true => -384

lemma checked (b : ℕ) (hb : b≤1) (z : Bool) : compute 2 (weighted (lastExtra 1)) (signs 1 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · have eq : signs 1 1 false=signs 1 0 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 2 (weighted (lastExtra 1)) t 2) eq).trans val0m
  · have eq : signs 1 1 true=signs 1 0 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 2 (weighted (lastExtra 1)) t 2) eq).trans val0p

end SeatingExtraCase2x1

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_2_1 : SeatingNumericSamples.integer 1 2 2 1=-672 := by
  refine (SeatingSingleExtra.certify 2 1 SeatingShapeCounts.c1 SeatingExtraCase2x1.values SeatingExtraCase2x1.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingCertifiedSamples

theorem s_1_2_3_0 : SeatingNumericSamples.integer 1 2 3 0=0 := by
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase0x4

def base : List P := [(0,2,0),(1,3,0),(0,4,0),(2,4,0),(1,5,0),(3,5,0),(0,6,0),(2,6,0),(4,6,0),(1,7,0),(3,7,0),(5,7,0),(0,2,-1),(1,3,-1),(0,4,-1),(2,4,-1),(1,5,-1),(3,5,-1),(0,6,-1),(2,6,-1),(4,6,-1),(1,7,-1),(3,7,-1),(5,7,-1),(0,2,1),(1,3,1),(0,4,1),(2,4,1),(1,5,1),(3,5,1),(0,6,1),(2,6,1),(4,6,1),(1,7,1),(3,7,1),(5,7,1),(0,6,-2),(2,6,-2),(4,6,-2),(1,7,-2),(3,7,-2),(5,7,-2)]

def pre0m : List P := [(6,7,0),(0,1,-1),(2,3,-1),(4,5,-1),(0,1,1),(2,3,1),(4,5,1),(6,7,-2),(6,7,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 0 (weighted (lastExtra 4)) (signs 4 0 false) 2=2640 := by
  have h : raw 0 (weighted (lastExtra 4)) (signs 4 0 false)=pre0m++base := by decide +kernel
  refine (two_value 0 4 (weighted (lastExtra 4)) (signs 4 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(6,7,0),(0,1,-1),(2,3,-1),(4,5,-1),(0,1,1),(2,3,1),(4,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 0 (weighted (lastExtra 4)) (signs 4 0 true) 2=1488 := by
  have h : raw 0 (weighted (lastExtra 4)) (signs 4 0 true)=pre0p++base := by decide +kernel
  refine (two_value 0 4 (weighted (lastExtra 4)) (signs 4 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1m : List P := [(0,1,0),(6,7,0),(2,3,-1),(4,5,-1),(2,3,1),(4,5,1),(6,7,-2),(6,7,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1m : compute 0 (weighted (lastExtra 4)) (signs 4 1 false) 2=2016 := by
  have h : raw 0 (weighted (lastExtra 4)) (signs 4 1 false)=pre1m++base := by decide +kernel
  refine (two_value 0 4 (weighted (lastExtra 4)) (signs 4 1 false) (pre1m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1p : List P := [(0,1,0),(6,7,0),(2,3,-1),(4,5,-1),(2,3,1),(4,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1p : compute 0 (weighted (lastExtra 4)) (signs 4 1 true) 2=960 := by
  have h : raw 0 (weighted (lastExtra 4)) (signs 4 1 true)=pre1p++base := by decide +kernel
  refine (two_value 0 4 (weighted (lastExtra 4)) (signs 4 1 true) (pre1p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2m : List P := [(0,1,0),(2,3,0),(6,7,0),(4,5,-1),(4,5,1),(6,7,-2),(6,7,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2m : compute 0 (weighted (lastExtra 4)) (signs 4 2 false) 2=1440 := by
  have h : raw 0 (weighted (lastExtra 4)) (signs 4 2 false)=pre2m++base := by decide +kernel
  refine (two_value 0 4 (weighted (lastExtra 4)) (signs 4 2 false) (pre2m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2p : List P := [(0,1,0),(2,3,0),(6,7,0),(4,5,-1),(4,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2p : compute 0 (weighted (lastExtra 4)) (signs 4 2 true) 2=480 := by
  have h : raw 0 (weighted (lastExtra 4)) (signs 4 2 true)=pre2p++base := by decide +kernel
  refine (two_value 0 4 (weighted (lastExtra 4)) (signs 4 2 true) (pre2p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre3m : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,0),(6,7,-2),(6,7,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val3m : compute 0 (weighted (lastExtra 4)) (signs 4 3 false) 2=912 := by
  have h : raw 0 (weighted (lastExtra 4)) (signs 4 3 false)=pre3m++base := by decide +kernel
  refine (two_value 0 4 (weighted (lastExtra 4)) (signs 4 3 false) (pre3m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre3p : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val3p : compute 0 (weighted (lastExtra 4)) (signs 4 3 true) 2=48 := by
  have h : raw 0 (weighted (lastExtra 4)) (signs 4 3 true)=pre3p++base := by decide +kernel
  refine (two_value 0 4 (weighted (lastExtra 4)) (signs 4 3 true) (pre3p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | 0,false => 2640
  | 0,true => 1488
  | 1,false => 2016
  | 1,true => 960
  | 2,false => 1440
  | 2,true => 480
  | _,false => 912
  | _,true => 48

lemma checked (b : ℕ) (hb : b≤4) (z : Bool) : compute 0 (weighted (lastExtra 4)) (signs 4 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · exact val1m
  · exact val1p
  · exact val2m
  · exact val2p
  · exact val3m
  · exact val3p
  · have eq : signs 4 4 false=signs 4 3 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 0 (weighted (lastExtra 4)) t 2) eq).trans val3m
  · have eq : signs 4 4 true=signs 4 3 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 0 (weighted (lastExtra 4)) t 2) eq).trans val3p

end SeatingExtraCase0x4

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_0_4 : SeatingNumericSamples.integer 1 2 0 4=79104 := by
  refine (SeatingSingleExtra.certify 0 4 SeatingShapeCounts.c4 SeatingExtraCase0x4.values SeatingExtraCase0x4.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase1x3

def base : List P := [(0,1,0),(0,2,0),(0,3,0),(1,3,0),(0,4,0),(2,4,0),(0,5,0),(1,5,0),(3,5,0),(0,6,0),(2,6,0),(4,6,0),(0,1,-1),(0,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(3,5,-1),(0,6,-1),(2,6,-1),(4,6,-1),(1,3,1),(2,4,1),(1,5,1),(3,5,1),(2,6,1),(4,6,1),(0,5,-2),(1,5,-2),(3,5,-2),(0,6,-2),(2,6,-2),(4,6,-2)]

def pre0m : List P := [(5,6,0),(1,2,-1),(3,4,-1),(1,2,1),(3,4,1),(5,6,-2),(5,6,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 1 (weighted (lastExtra 3)) (signs 3 0 false) 2=2640 := by
  have h : raw 1 (weighted (lastExtra 3)) (signs 3 0 false)=pre0m++base := by decide +kernel
  refine (two_value 1 3 (weighted (lastExtra 3)) (signs 3 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(5,6,0),(1,2,-1),(3,4,-1),(1,2,1),(3,4,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 1 (weighted (lastExtra 3)) (signs 3 0 true) 2=1584 := by
  have h : raw 1 (weighted (lastExtra 3)) (signs 3 0 true)=pre0p++base := by decide +kernel
  refine (two_value 1 3 (weighted (lastExtra 3)) (signs 3 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1m : List P := [(1,2,0),(5,6,0),(3,4,-1),(3,4,1),(5,6,-2),(5,6,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1m : compute 1 (weighted (lastExtra 3)) (signs 3 1 false) 2=2016 := by
  have h : raw 1 (weighted (lastExtra 3)) (signs 3 1 false)=pre1m++base := by decide +kernel
  refine (two_value 1 3 (weighted (lastExtra 3)) (signs 3 1 false) (pre1m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1p : List P := [(1,2,0),(5,6,0),(3,4,-1),(3,4,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1p : compute 1 (weighted (lastExtra 3)) (signs 3 1 true) 2=1056 := by
  have h : raw 1 (weighted (lastExtra 3)) (signs 3 1 true)=pre1p++base := by decide +kernel
  refine (two_value 1 3 (weighted (lastExtra 3)) (signs 3 1 true) (pre1p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2m : List P := [(1,2,0),(3,4,0),(5,6,0),(5,6,-2),(5,6,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2m : compute 1 (weighted (lastExtra 3)) (signs 3 2 false) 2=1440 := by
  have h : raw 1 (weighted (lastExtra 3)) (signs 3 2 false)=pre2m++base := by decide +kernel
  refine (two_value 1 3 (weighted (lastExtra 3)) (signs 3 2 false) (pre2m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2p : List P := [(1,2,0),(3,4,0),(5,6,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2p : compute 1 (weighted (lastExtra 3)) (signs 3 2 true) 2=576 := by
  have h : raw 1 (weighted (lastExtra 3)) (signs 3 2 true)=pre2p++base := by decide +kernel
  refine (two_value 1 3 (weighted (lastExtra 3)) (signs 3 2 true) (pre2p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | 0,false => 2640
  | 0,true => 1584
  | 1,false => 2016
  | 1,true => 1056
  | _,false => 1440
  | _,true => 576

lemma checked (b : ℕ) (hb : b≤3) (z : Bool) : compute 1 (weighted (lastExtra 3)) (signs 3 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · exact val1m
  · exact val1p
  · exact val2m
  · exact val2p
  · have eq : signs 3 3 false=signs 3 2 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 1 (weighted (lastExtra 3)) t 2) eq).trans val2m
  · have eq : signs 3 3 true=signs 3 2 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 1 (weighted (lastExtra 3)) t 2) eq).trans val2p

end SeatingExtraCase1x3

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_1_3 : SeatingNumericSamples.integer 1 2 1 3=37152 := by
  refine (SeatingSingleExtra.certify 1 3 SeatingShapeCounts.c3 SeatingExtraCase1x3.values SeatingExtraCase1x3.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase2x2

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(0,4,0),(1,4,0),(2,4,0),(0,5,0),(1,5,0),(3,5,0),(0,2,-1),(1,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(1,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(3,5,-1),(2,4,1),(3,5,1),(0,4,-2),(1,4,-2),(2,4,-2),(0,5,-2),(1,5,-2),(3,5,-2)]

def pre0m : List P := [(4,5,0),(2,3,-1),(2,3,1),(4,5,-2),(4,5,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 2 (weighted (lastExtra 2)) (signs 2 0 false) 2=1584 := by
  have h : raw 2 (weighted (lastExtra 2)) (signs 2 0 false)=pre0m++base := by decide +kernel
  refine (two_value 2 2 (weighted (lastExtra 2)) (signs 2 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(4,5,0),(2,3,-1),(2,3,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 2 (weighted (lastExtra 2)) (signs 2 0 true) 2=816 := by
  have h : raw 2 (weighted (lastExtra 2)) (signs 2 0 true)=pre0p++base := by decide +kernel
  refine (two_value 2 2 (weighted (lastExtra 2)) (signs 2 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1m : List P := [(2,3,0),(4,5,0),(4,5,-2),(4,5,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1m : compute 2 (weighted (lastExtra 2)) (signs 2 1 false) 2=1056 := by
  have h : raw 2 (weighted (lastExtra 2)) (signs 2 1 false)=pre1m++base := by decide +kernel
  refine (two_value 2 2 (weighted (lastExtra 2)) (signs 2 1 false) (pre1m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1p : List P := [(2,3,0),(4,5,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1p : compute 2 (weighted (lastExtra 2)) (signs 2 1 true) 2=384 := by
  have h : raw 2 (weighted (lastExtra 2)) (signs 2 1 true)=pre1p++base := by decide +kernel
  refine (two_value 2 2 (weighted (lastExtra 2)) (signs 2 1 true) (pre1p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | 0,false => 1584
  | 0,true => 816
  | _,false => 1056
  | _,true => 384

lemma checked (b : ℕ) (hb : b≤2) (z : Bool) : compute 2 (weighted (lastExtra 2)) (signs 2 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · exact val1m
  · exact val1p
  · have eq : signs 2 2 false=signs 2 1 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 2 (weighted (lastExtra 2)) t 2) eq).trans val1m
  · have eq : signs 2 2 true=signs 2 1 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 2 (weighted (lastExtra 2)) t 2) eq).trans val1p

end SeatingExtraCase2x2

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_2_2 : SeatingNumericSamples.integer 1 2 2 2=7680 := by
  refine (SeatingSingleExtra.certify 2 2 SeatingShapeCounts.c2 SeatingExtraCase2x2.values SeatingExtraCase2x2.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase3x1

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0),(0,4,0),(1,4,0),(2,4,0),(0,3,-1),(1,3,-1),(2,3,-1),(0,4,-1),(1,4,-1),(2,4,-1),(0,3,-2),(1,3,-2),(2,3,-2),(0,4,-2),(1,4,-2),(2,4,-2)]

def pre0m : List P := [(3,4,0),(3,4,-2),(3,4,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 3 (weighted (lastExtra 1)) (signs 1 0 false) 2=48 := by
  have h : raw 3 (weighted (lastExtra 1)) (signs 1 0 false)=pre0m++base := by decide +kernel
  refine (two_value 3 1 (weighted (lastExtra 1)) (signs 1 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(3,4,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 3 (weighted (lastExtra 1)) (signs 1 0 true) 2=-240 := by
  have h : raw 3 (weighted (lastExtra 1)) (signs 1 0 true)=pre0p++base := by decide +kernel
  refine (two_value 3 1 (weighted (lastExtra 1)) (signs 1 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | _,false => 48
  | _,true => -240

lemma checked (b : ℕ) (hb : b≤1) (z : Bool) : compute 3 (weighted (lastExtra 1)) (signs 1 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · have eq : signs 1 1 false=signs 1 0 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 3 (weighted (lastExtra 1)) t 2) eq).trans val0m
  · have eq : signs 1 1 true=signs 1 0 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 3 (weighted (lastExtra 1)) t 2) eq).trans val0p

end SeatingExtraCase3x1

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_3_1 : SeatingNumericSamples.integer 1 2 3 1=-192 := by
  refine (SeatingSingleExtra.certify 3 1 SeatingShapeCounts.c1 SeatingExtraCase3x1.values SeatingExtraCase3x1.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingCertifiedSamples

theorem s_1_2_4_0 : SeatingNumericSamples.integer 1 2 4 0=0 := by
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase0x5

def base : List P := [(0,2,0),(1,3,0),(0,4,0),(2,4,0),(1,5,0),(3,5,0),(0,6,0),(2,6,0),(4,6,0),(1,7,0),(3,7,0),(5,7,0),(0,8,0),(2,8,0),(4,8,0),(6,8,0),(1,9,0),(3,9,0),(5,9,0),(7,9,0),(0,2,-1),(1,3,-1),(0,4,-1),(2,4,-1),(1,5,-1),(3,5,-1),(0,6,-1),(2,6,-1),(4,6,-1),(1,7,-1),(3,7,-1),(5,7,-1),(0,8,-1),(2,8,-1),(4,8,-1),(6,8,-1),(1,9,-1),(3,9,-1),(5,9,-1),(7,9,-1),(0,2,1),(1,3,1),(0,4,1),(2,4,1),(1,5,1),(3,5,1),(0,6,1),(2,6,1),(4,6,1),(1,7,1),(3,7,1),(5,7,1),(0,8,1),(2,8,1),(4,8,1),(6,8,1),(1,9,1),(3,9,1),(5,9,1),(7,9,1),(0,8,-2),(2,8,-2),(4,8,-2),(6,8,-2),(1,9,-2),(3,9,-2),(5,9,-2),(7,9,-2)]

def pre0m : List P := [(8,9,0),(0,1,-1),(2,3,-1),(4,5,-1),(6,7,-1),(0,1,1),(2,3,1),(4,5,1),(6,7,1),(8,9,-2),(8,9,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 0 (weighted (lastExtra 5)) (signs 5 0 false) 2=8352 := by
  have h : raw 0 (weighted (lastExtra 5)) (signs 5 0 false)=pre0m++base := by decide +kernel
  refine (two_value 0 5 (weighted (lastExtra 5)) (signs 5 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(8,9,0),(0,1,-1),(2,3,-1),(4,5,-1),(6,7,-1),(0,1,1),(2,3,1),(4,5,1),(6,7,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 0 (weighted (lastExtra 5)) (signs 5 0 true) 2=6336 := by
  have h : raw 0 (weighted (lastExtra 5)) (signs 5 0 true)=pre0p++base := by decide +kernel
  refine (two_value 0 5 (weighted (lastExtra 5)) (signs 5 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1m : List P := [(0,1,0),(8,9,0),(2,3,-1),(4,5,-1),(6,7,-1),(2,3,1),(4,5,1),(6,7,1),(8,9,-2),(8,9,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1m : compute 0 (weighted (lastExtra 5)) (signs 5 1 false) 2=7296 := by
  have h : raw 0 (weighted (lastExtra 5)) (signs 5 1 false)=pre1m++base := by decide +kernel
  refine (two_value 0 5 (weighted (lastExtra 5)) (signs 5 1 false) (pre1m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1p : List P := [(0,1,0),(8,9,0),(2,3,-1),(4,5,-1),(6,7,-1),(2,3,1),(4,5,1),(6,7,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1p : compute 0 (weighted (lastExtra 5)) (signs 5 1 true) 2=5376 := by
  have h : raw 0 (weighted (lastExtra 5)) (signs 5 1 true)=pre1p++base := by decide +kernel
  refine (two_value 0 5 (weighted (lastExtra 5)) (signs 5 1 true) (pre1p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2m : List P := [(0,1,0),(2,3,0),(8,9,0),(4,5,-1),(6,7,-1),(4,5,1),(6,7,1),(8,9,-2),(8,9,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2m : compute 0 (weighted (lastExtra 5)) (signs 5 2 false) 2=6288 := by
  have h : raw 0 (weighted (lastExtra 5)) (signs 5 2 false)=pre2m++base := by decide +kernel
  refine (two_value 0 5 (weighted (lastExtra 5)) (signs 5 2 false) (pre2m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2p : List P := [(0,1,0),(2,3,0),(8,9,0),(4,5,-1),(6,7,-1),(4,5,1),(6,7,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2p : compute 0 (weighted (lastExtra 5)) (signs 5 2 true) 2=4464 := by
  have h : raw 0 (weighted (lastExtra 5)) (signs 5 2 true)=pre2p++base := by decide +kernel
  refine (two_value 0 5 (weighted (lastExtra 5)) (signs 5 2 true) (pre2p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre3m : List P := [(0,1,0),(2,3,0),(4,5,0),(8,9,0),(6,7,-1),(6,7,1),(8,9,-2),(8,9,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val3m : compute 0 (weighted (lastExtra 5)) (signs 5 3 false) 2=5328 := by
  have h : raw 0 (weighted (lastExtra 5)) (signs 5 3 false)=pre3m++base := by decide +kernel
  refine (two_value 0 5 (weighted (lastExtra 5)) (signs 5 3 false) (pre3m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre3p : List P := [(0,1,0),(2,3,0),(4,5,0),(8,9,0),(6,7,-1),(6,7,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val3p : compute 0 (weighted (lastExtra 5)) (signs 5 3 true) 2=3600 := by
  have h : raw 0 (weighted (lastExtra 5)) (signs 5 3 true)=pre3p++base := by decide +kernel
  refine (two_value 0 5 (weighted (lastExtra 5)) (signs 5 3 true) (pre3p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre4m : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,0),(8,9,0),(8,9,-2),(8,9,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val4m : compute 0 (weighted (lastExtra 5)) (signs 5 4 false) 2=4416 := by
  have h : raw 0 (weighted (lastExtra 5)) (signs 5 4 false)=pre4m++base := by decide +kernel
  refine (two_value 0 5 (weighted (lastExtra 5)) (signs 5 4 false) (pre4m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre4p : List P := [(0,1,0),(2,3,0),(4,5,0),(6,7,0),(8,9,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val4p : compute 0 (weighted (lastExtra 5)) (signs 5 4 true) 2=2784 := by
  have h : raw 0 (weighted (lastExtra 5)) (signs 5 4 true)=pre4p++base := by decide +kernel
  refine (two_value 0 5 (weighted (lastExtra 5)) (signs 5 4 true) (pre4p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | 0,false => 8352
  | 0,true => 6336
  | 1,false => 7296
  | 1,true => 5376
  | 2,false => 6288
  | 2,true => 4464
  | 3,false => 5328
  | 3,true => 3600
  | _,false => 4416
  | _,true => 2784

lemma checked (b : ℕ) (hb : b≤5) (z : Bool) : compute 0 (weighted (lastExtra 5)) (signs 5 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · exact val1m
  · exact val1p
  · exact val2m
  · exact val2p
  · exact val3m
  · exact val3p
  · exact val4m
  · exact val4p
  · have eq : signs 5 5 false=signs 5 4 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 0 (weighted (lastExtra 5)) t 2) eq).trans val4m
  · have eq : signs 5 5 true=signs 5 4 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 0 (weighted (lastExtra 5)) t 2) eq).trans val4p

end SeatingExtraCase0x5

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_0_5 : SeatingNumericSamples.integer 1 2 0 5=864000 := by
  refine (SeatingSingleExtra.certify 0 5 SeatingShapeCounts.c5 SeatingExtraCase0x5.values SeatingExtraCase0x5.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase1x4

def base : List P := [(0,1,0),(0,2,0),(0,3,0),(1,3,0),(0,4,0),(2,4,0),(0,5,0),(1,5,0),(3,5,0),(0,6,0),(2,6,0),(4,6,0),(0,7,0),(1,7,0),(3,7,0),(5,7,0),(0,8,0),(2,8,0),(4,8,0),(6,8,0),(0,1,-1),(0,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(3,5,-1),(0,6,-1),(2,6,-1),(4,6,-1),(0,7,-1),(1,7,-1),(3,7,-1),(5,7,-1),(0,8,-1),(2,8,-1),(4,8,-1),(6,8,-1),(1,3,1),(2,4,1),(1,5,1),(3,5,1),(2,6,1),(4,6,1),(1,7,1),(3,7,1),(5,7,1),(2,8,1),(4,8,1),(6,8,1),(0,7,-2),(1,7,-2),(3,7,-2),(5,7,-2),(0,8,-2),(2,8,-2),(4,8,-2),(6,8,-2)]

def pre0m : List P := [(7,8,0),(1,2,-1),(3,4,-1),(5,6,-1),(1,2,1),(3,4,1),(5,6,1),(7,8,-2),(7,8,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 1 (weighted (lastExtra 4)) (signs 4 0 false) 2=8592 := by
  have h : raw 1 (weighted (lastExtra 4)) (signs 4 0 false)=pre0m++base := by decide +kernel
  refine (two_value 1 4 (weighted (lastExtra 4)) (signs 4 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(7,8,0),(1,2,-1),(3,4,-1),(5,6,-1),(1,2,1),(3,4,1),(5,6,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 1 (weighted (lastExtra 4)) (signs 4 0 true) 2=6672 := by
  have h : raw 1 (weighted (lastExtra 4)) (signs 4 0 true)=pre0p++base := by decide +kernel
  refine (two_value 1 4 (weighted (lastExtra 4)) (signs 4 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1m : List P := [(1,2,0),(7,8,0),(3,4,-1),(5,6,-1),(3,4,1),(5,6,1),(7,8,-2),(7,8,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1m : compute 1 (weighted (lastExtra 4)) (signs 4 1 false) 2=7536 := by
  have h : raw 1 (weighted (lastExtra 4)) (signs 4 1 false)=pre1m++base := by decide +kernel
  refine (two_value 1 4 (weighted (lastExtra 4)) (signs 4 1 false) (pre1m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1p : List P := [(1,2,0),(7,8,0),(3,4,-1),(5,6,-1),(3,4,1),(5,6,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1p : compute 1 (weighted (lastExtra 4)) (signs 4 1 true) 2=5712 := by
  have h : raw 1 (weighted (lastExtra 4)) (signs 4 1 true)=pre1p++base := by decide +kernel
  refine (two_value 1 4 (weighted (lastExtra 4)) (signs 4 1 true) (pre1p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2m : List P := [(1,2,0),(3,4,0),(7,8,0),(5,6,-1),(5,6,1),(7,8,-2),(7,8,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2m : compute 1 (weighted (lastExtra 4)) (signs 4 2 false) 2=6528 := by
  have h : raw 1 (weighted (lastExtra 4)) (signs 4 2 false)=pre2m++base := by decide +kernel
  refine (two_value 1 4 (weighted (lastExtra 4)) (signs 4 2 false) (pre2m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2p : List P := [(1,2,0),(3,4,0),(7,8,0),(5,6,-1),(5,6,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2p : compute 1 (weighted (lastExtra 4)) (signs 4 2 true) 2=4800 := by
  have h : raw 1 (weighted (lastExtra 4)) (signs 4 2 true)=pre2p++base := by decide +kernel
  refine (two_value 1 4 (weighted (lastExtra 4)) (signs 4 2 true) (pre2p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre3m : List P := [(1,2,0),(3,4,0),(5,6,0),(7,8,0),(7,8,-2),(7,8,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val3m : compute 1 (weighted (lastExtra 4)) (signs 4 3 false) 2=5568 := by
  have h : raw 1 (weighted (lastExtra 4)) (signs 4 3 false)=pre3m++base := by decide +kernel
  refine (two_value 1 4 (weighted (lastExtra 4)) (signs 4 3 false) (pre3m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre3p : List P := [(1,2,0),(3,4,0),(5,6,0),(7,8,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val3p : compute 1 (weighted (lastExtra 4)) (signs 4 3 true) 2=3936 := by
  have h : raw 1 (weighted (lastExtra 4)) (signs 4 3 true)=pre3p++base := by decide +kernel
  refine (two_value 1 4 (weighted (lastExtra 4)) (signs 4 3 true) (pre3p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | 0,false => 8592
  | 0,true => 6672
  | 1,false => 7536
  | 1,true => 5712
  | 2,false => 6528
  | 2,true => 4800
  | _,false => 5568
  | _,true => 3936

lemma checked (b : ℕ) (hb : b≤4) (z : Bool) : compute 1 (weighted (lastExtra 4)) (signs 4 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · exact val1m
  · exact val1p
  · exact val2m
  · exact val2p
  · exact val3m
  · exact val3p
  · have eq : signs 4 4 false=signs 4 3 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 1 (weighted (lastExtra 4)) t 2) eq).trans val3m
  · have eq : signs 4 4 true=signs 4 3 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 1 (weighted (lastExtra 4)) t 2) eq).trans val3p

end SeatingExtraCase1x4

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_1_4 : SeatingNumericSamples.integer 1 2 1 4=393984 := by
  refine (SeatingSingleExtra.certify 1 4 SeatingShapeCounts.c4 SeatingExtraCase1x4.values SeatingExtraCase1x4.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase2x3

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(0,4,0),(1,4,0),(2,4,0),(0,5,0),(1,5,0),(3,5,0),(0,6,0),(1,6,0),(2,6,0),(4,6,0),(0,7,0),(1,7,0),(3,7,0),(5,7,0),(0,2,-1),(1,2,-1),(0,3,-1),(1,3,-1),(0,4,-1),(1,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(3,5,-1),(0,6,-1),(1,6,-1),(2,6,-1),(4,6,-1),(0,7,-1),(1,7,-1),(3,7,-1),(5,7,-1),(2,4,1),(3,5,1),(2,6,1),(4,6,1),(3,7,1),(5,7,1),(0,6,-2),(1,6,-2),(2,6,-2),(4,6,-2),(0,7,-2),(1,7,-2),(3,7,-2),(5,7,-2)]

def pre0m : List P := [(6,7,0),(2,3,-1),(4,5,-1),(2,3,1),(4,5,1),(6,7,-2),(6,7,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 2 (weighted (lastExtra 3)) (signs 3 0 false) 2=6912 := by
  have h : raw 2 (weighted (lastExtra 3)) (signs 3 0 false)=pre0m++base := by decide +kernel
  refine (two_value 2 3 (weighted (lastExtra 3)) (signs 3 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(6,7,0),(2,3,-1),(4,5,-1),(2,3,1),(4,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 2 (weighted (lastExtra 3)) (signs 3 0 true) 2=5280 := by
  have h : raw 2 (weighted (lastExtra 3)) (signs 3 0 true)=pre0p++base := by decide +kernel
  refine (two_value 2 3 (weighted (lastExtra 3)) (signs 3 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1m : List P := [(2,3,0),(6,7,0),(4,5,-1),(4,5,1),(6,7,-2),(6,7,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1m : compute 2 (weighted (lastExtra 3)) (signs 3 1 false) 2=5952 := by
  have h : raw 2 (weighted (lastExtra 3)) (signs 3 1 false)=pre1m++base := by decide +kernel
  refine (two_value 2 3 (weighted (lastExtra 3)) (signs 3 1 false) (pre1m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1p : List P := [(2,3,0),(6,7,0),(4,5,-1),(4,5,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1p : compute 2 (weighted (lastExtra 3)) (signs 3 1 true) 2=4416 := by
  have h : raw 2 (weighted (lastExtra 3)) (signs 3 1 true)=pre1p++base := by decide +kernel
  refine (two_value 2 3 (weighted (lastExtra 3)) (signs 3 1 true) (pre1p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2m : List P := [(2,3,0),(4,5,0),(6,7,0),(6,7,-2),(6,7,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2m : compute 2 (weighted (lastExtra 3)) (signs 3 2 false) 2=5040 := by
  have h : raw 2 (weighted (lastExtra 3)) (signs 3 2 false)=pre2m++base := by decide +kernel
  refine (two_value 2 3 (weighted (lastExtra 3)) (signs 3 2 false) (pre2m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre2p : List P := [(2,3,0),(4,5,0),(6,7,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val2p : compute 2 (weighted (lastExtra 3)) (signs 3 2 true) 2=3600 := by
  have h : raw 2 (weighted (lastExtra 3)) (signs 3 2 true)=pre2p++base := by decide +kernel
  refine (two_value 2 3 (weighted (lastExtra 3)) (signs 3 2 true) (pre2p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | 0,false => 6912
  | 0,true => 5280
  | 1,false => 5952
  | 1,true => 4416
  | _,false => 5040
  | _,true => 3600

lemma checked (b : ℕ) (hb : b≤3) (z : Bool) : compute 2 (weighted (lastExtra 3)) (signs 3 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · exact val1m
  · exact val1p
  · exact val2m
  · exact val2p
  · have eq : signs 3 3 false=signs 3 2 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 2 (weighted (lastExtra 3)) t 2) eq).trans val2m
  · have eq : signs 3 3 true=signs 3 2 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 2 (weighted (lastExtra 3)) t 2) eq).trans val2p

end SeatingExtraCase2x3

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_2_3 : SeatingNumericSamples.integer 1 2 2 3=124704 := by
  refine (SeatingSingleExtra.certify 2 3 SeatingShapeCounts.c3 SeatingExtraCase2x3.values SeatingExtraCase2x3.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase3x2

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0),(0,4,0),(1,4,0),(2,4,0),(0,5,0),(1,5,0),(2,5,0),(3,5,0),(0,6,0),(1,6,0),(2,6,0),(4,6,0),(0,3,-1),(1,3,-1),(2,3,-1),(0,4,-1),(1,4,-1),(2,4,-1),(0,5,-1),(1,5,-1),(2,5,-1),(3,5,-1),(0,6,-1),(1,6,-1),(2,6,-1),(4,6,-1),(3,5,1),(4,6,1),(0,5,-2),(1,5,-2),(2,5,-2),(3,5,-2),(0,6,-2),(1,6,-2),(2,6,-2),(4,6,-2)]

def pre0m : List P := [(5,6,0),(3,4,-1),(3,4,1),(5,6,-2),(5,6,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 3 (weighted (lastExtra 2)) (signs 2 0 false) 2=3888 := by
  have h : raw 3 (weighted (lastExtra 2)) (signs 2 0 false)=pre0m++base := by decide +kernel
  refine (two_value 3 2 (weighted (lastExtra 2)) (signs 2 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(5,6,0),(3,4,-1),(3,4,1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 3 (weighted (lastExtra 2)) (signs 2 0 true) 2=2736 := by
  have h : raw 3 (weighted (lastExtra 2)) (signs 2 0 true)=pre0p++base := by decide +kernel
  refine (two_value 3 2 (weighted (lastExtra 2)) (signs 2 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1m : List P := [(3,4,0),(5,6,0),(5,6,-2),(5,6,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1m : compute 3 (weighted (lastExtra 2)) (signs 2 1 false) 2=3120 := by
  have h : raw 3 (weighted (lastExtra 2)) (signs 2 1 false)=pre1m++base := by decide +kernel
  refine (two_value 3 2 (weighted (lastExtra 2)) (signs 2 1 false) (pre1m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre1p : List P := [(3,4,0),(5,6,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val1p : compute 3 (weighted (lastExtra 2)) (signs 2 1 true) 2=2064 := by
  have h : raw 3 (weighted (lastExtra 2)) (signs 2 1 true)=pre1p++base := by decide +kernel
  refine (two_value 3 2 (weighted (lastExtra 2)) (signs 2 1 true) (pre1p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | 0,false => 3888
  | 0,true => 2736
  | _,false => 3120
  | _,true => 2064

lemma checked (b : ℕ) (hb : b≤2) (z : Bool) : compute 3 (weighted (lastExtra 2)) (signs 2 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · exact val1m
  · exact val1p
  · have eq : signs 2 2 false=signs 2 1 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 3 (weighted (lastExtra 2)) t 2) eq).trans val1m
  · have eq : signs 2 2 true=signs 2 1 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 3 (weighted (lastExtra 2)) t 2) eq).trans val1p

end SeatingExtraCase3x2

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_3_2 : SeatingNumericSamples.integer 1 2 3 2=23616 := by
  refine (SeatingSingleExtra.certify 3 2 SeatingShapeCounts.c2 SeatingExtraCase3x2.values SeatingExtraCase3x2.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingExtraCase4x1

def base : List P := [(0,1,0),(0,2,0),(1,2,0),(0,3,0),(1,3,0),(2,3,0),(0,4,0),(1,4,0),(2,4,0),(3,4,0),(0,5,0),(1,5,0),(2,5,0),(3,5,0),(0,4,-1),(1,4,-1),(2,4,-1),(3,4,-1),(0,5,-1),(1,5,-1),(2,5,-1),(3,5,-1),(0,4,-2),(1,4,-2),(2,4,-2),(3,4,-2),(0,5,-2),(1,5,-2),(2,5,-2),(3,5,-2)]

def pre0m : List P := [(4,5,0),(4,5,-2),(4,5,2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0m : compute 4 (weighted (lastExtra 1)) (signs 1 0 false) 2=672 := by
  have h : raw 4 (weighted (lastExtra 1)) (signs 1 0 false)=pre0m++base := by decide +kernel
  refine (two_value 4 1 (weighted (lastExtra 1)) (signs 1 0 false) (pre0m++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def pre0p : List P := [(4,5,0)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
lemma val0p : compute 4 (weighted (lastExtra 1)) (signs 1 0 true) 2=192 := by
  have h : raw 4 (weighted (lastExtra 1)) (signs 1 0 true)=pre0p++base := by decide +kernel
  refine (two_value 4 1 (weighted (lastExtra 1)) (signs 1 0 true) (pre0p++base) h (by decide)).trans ?_
  dsimp only
  rw [←SeatingPivotMasks.correct]
  decide +kernel

def values : ℕ → Bool → ℤ
  | _,false => 672
  | _,true => 192

lemma checked (b : ℕ) (hb : b≤1) (z : Bool) : compute 4 (weighted (lastExtra 1)) (signs 1 b z) 2=values b z := by
  interval_cases b <;> cases z
  · exact val0m
  · exact val0p
  · have eq : signs 1 1 false=signs 1 0 false := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 4 (weighted (lastExtra 1)) t 2) eq).trans val0m
  · have eq : signs 1 1 true=signs 1 0 true := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun t => compute 4 (weighted (lastExtra 1)) t 2) eq).trans val0p

end SeatingExtraCase4x1

namespace SeatingCertifiedSamples

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem s_1_2_4_1 : SeatingNumericSamples.integer 1 2 4 1=864 := by
  refine (SeatingSingleExtra.certify 4 1 SeatingShapeCounts.c1 SeatingExtraCase4x1.values SeatingExtraCase4x1.checked).trans ?_
  decide +kernel

end SeatingCertifiedSamples

end

section

open SeatingSharedBase SeatingSingleExtra SeatingRadixJets

namespace SeatingCertifiedSamples

theorem s_1_2_5_0 : SeatingNumericSamples.integer 1 2 5 0=0 := by
  decide +kernel

end SeatingCertifiedSamples

end

section

open Finset SeatingCoefficientTransform SeatingRationalTable SeatingCertifiedSamples

namespace SeatingThirdCorrection

def values0 : ℕ → ℕ → ℤ
  | 0,0 => 0
  | 0,1 => -48
  | 1,0 => 0
  | 0,2 => 912
  | 1,1 => 48
  | 2,0 => 0
  | 0,3 => 6192
  | 1,2 => 4944
  | 2,1 => 720
  | 3,0 => 0
  | 0,4 => -3840
  | 1,3 => 10224
  | 2,2 => 10128
  | 3,1 => 1968
  | 4,0 => 0
  | 0,5 => -439680
  | 1,4 => -194304
  | 2,3 => -31824
  | 3,2 => 11856
  | 4,1 => 3792
  | 5,0 => 0
  | 0,6 => -4651776
  | 1,5 => -2375040
  | 2,4 => -836352
  | 3,3 => -166032
  | 4,2 => 5520
  | 5,1 => 6192
  | 6,0 => 0
  | _,_ => 0

lemma checked0 (r c : ℕ) (h : r+c≤0+2*3) : SeatingNumericSamples.integer 0 3 r c=values0 r c := by
  have hr : r≤6 := by omega
  interval_cases r
  · have hc : c≤6 := by omega
    interval_cases c
    · exact s_0_3_0_0
    · exact s_0_3_0_1
    · exact s_0_3_0_2
    · exact s_0_3_0_3
    · exact s_0_3_0_4
    · exact s_0_3_0_5
    · exact s_0_3_0_6
  · have hc : c≤5 := by omega
    interval_cases c
    · exact s_0_3_1_0
    · exact s_0_3_1_1
    · exact s_0_3_1_2
    · exact s_0_3_1_3
    · exact s_0_3_1_4
    · exact s_0_3_1_5
  · have hc : c≤4 := by omega
    interval_cases c
    · exact s_0_3_2_0
    · exact s_0_3_2_1
    · exact s_0_3_2_2
    · exact s_0_3_2_3
    · exact s_0_3_2_4
  · have hc : c≤3 := by omega
    interval_cases c
    · exact s_0_3_3_0
    · exact s_0_3_3_1
    · exact s_0_3_3_2
    · exact s_0_3_3_3
  · have hc : c≤2 := by omega
    interval_cases c
    · exact s_0_3_4_0
    · exact s_0_3_4_1
    · exact s_0_3_4_2
  · have hc : c≤1 := by omega
    interval_cases c
    · exact s_0_3_5_0
    · exact s_0_3_5_1
  · have hc : c≤0 := by omega
    interval_cases c
    · exact s_0_3_6_0

set_option maxHeartbeats 1800000 in
theorem part0 : contribution 0 3=80/3 := by
  rw [closed 0 3 (by decide) values0 checked0]
  have h := SeatingFractionArithmetic.certify values0 (0+2*3) (80) 3 (by decide) (by decide +kernel)
  rw [h]; norm_num

def values1 : ℕ → ℕ → ℤ
  | 0,0 => 0
  | 0,1 => 96
  | 1,0 => 0
  | 0,2 => -1152
  | 1,1 => -576
  | 2,0 => 0
  | 0,3 => -2016
  | 1,2 => -576
  | 2,1 => -672
  | 3,0 => 0
  | 0,4 => 79104
  | 1,3 => 37152
  | 2,2 => 7680
  | 3,1 => -192
  | 4,0 => 0
  | 0,5 => 864000
  | 1,4 => 393984
  | 2,3 => 124704
  | 3,2 => 23616
  | 4,1 => 864
  | 5,0 => 0
  | _,_ => 0

lemma checked1 (r c : ℕ) (h : r+c≤1+2*2) : SeatingNumericSamples.integer 1 2 r c=values1 r c := by
  have hr : r≤5 := by omega
  interval_cases r
  · have hc : c≤5 := by omega
    interval_cases c
    · exact s_1_2_0_0
    · exact s_1_2_0_1
    · exact s_1_2_0_2
    · exact s_1_2_0_3
    · exact s_1_2_0_4
    · exact s_1_2_0_5
  · have hc : c≤4 := by omega
    interval_cases c
    · exact s_1_2_1_0
    · exact s_1_2_1_1
    · exact s_1_2_1_2
    · exact s_1_2_1_3
    · exact s_1_2_1_4
  · have hc : c≤3 := by omega
    interval_cases c
    · exact s_1_2_2_0
    · exact s_1_2_2_1
    · exact s_1_2_2_2
    · exact s_1_2_2_3
  · have hc : c≤2 := by omega
    interval_cases c
    · exact s_1_2_3_0
    · exact s_1_2_3_1
    · exact s_1_2_3_2
  · have hc : c≤1 := by omega
    interval_cases c
    · exact s_1_2_4_0
    · exact s_1_2_4_1
  · have hc : c≤0 := by omega
    interval_cases c
    · exact s_1_2_5_0

set_option maxHeartbeats 1800000 in
theorem part1 : contribution 1 2=-23 := by
  rw [closed 1 2 (by decide) values1 checked1]
  have h := SeatingFractionArithmetic.certify values1 (1+2*2) (23) 1 (by decide) (by decide +kernel)
  rw [h]; norm_num

def values2 : ℕ → ℕ → ℤ
  | 0,0 => 0
  | 0,1 => 336
  | 1,0 => 0
  | 0,2 => 576
  | 1,1 => -48
  | 2,0 => 0
  | 0,3 => -8064
  | 1,2 => -2880
  | 2,1 => -432
  | 3,0 => 0
  | 0,4 => -76800
  | 1,3 => -26496
  | 2,2 => -6336
  | 3,1 => -816
  | 4,0 => 0
  | _,_ => 0

lemma checked2 (r c : ℕ) (h : r+c≤2+2*1) : SeatingNumericSamples.integer 2 1 r c=values2 r c := by
  have hr : r≤4 := by omega
  interval_cases r
  · have hc : c≤4 := by omega
    interval_cases c
    · exact s_2_1_0_0
    · exact s_2_1_0_1
    · exact s_2_1_0_2
    · exact s_2_1_0_3
    · exact s_2_1_0_4
  · have hc : c≤3 := by omega
    interval_cases c
    · exact s_2_1_1_0
    · exact s_2_1_1_1
    · exact s_2_1_1_2
    · exact s_2_1_1_3
  · have hc : c≤2 := by omega
    interval_cases c
    · exact s_2_1_2_0
    · exact s_2_1_2_1
    · exact s_2_1_2_2
  · have hc : c≤1 := by omega
    interval_cases c
    · exact s_2_1_3_0
    · exact s_2_1_3_1
  · have hc : c≤0 := by omega
    interval_cases c
    · exact s_2_1_4_0

set_option maxHeartbeats 1800000 in
theorem part2 : contribution 2 1=7 := by
  rw [closed 2 1 (by decide) values2 checked2]
  have h := SeatingFractionArithmetic.certify values2 (2+2*1) (7) 1 (by decide) (by decide +kernel)
  rw [h]; norm_num

def values3 : ℕ → ℕ → ℤ
  | 0,0 => 0
  | 0,1 => 96
  | 1,0 => 0
  | 0,2 => 768
  | 1,1 => 96
  | 2,0 => 0
  | 0,3 => 3840
  | 1,2 => 768
  | 2,1 => 96
  | 3,0 => 0
  | _,_ => 0

lemma checked3 (r c : ℕ) (h : r+c≤3+2*0) : SeatingNumericSamples.integer 3 0 r c=values3 r c := by
  have hr : r≤3 := by omega
  interval_cases r
  · have hc : c≤3 := by omega
    interval_cases c
    · exact s_3_0_0_0
    · exact s_3_0_0_1
    · exact s_3_0_0_2
    · exact s_3_0_0_3
  · have hc : c≤2 := by omega
    interval_cases c
    · exact s_3_0_1_0
    · exact s_3_0_1_1
    · exact s_3_0_1_2
  · have hc : c≤1 := by omega
    interval_cases c
    · exact s_3_0_2_0
    · exact s_3_0_2_1
  · have hc : c≤0 := by omega
    interval_cases c
    · exact s_3_0_3_0

set_option maxHeartbeats 1800000 in
theorem part3 : contribution 3 0=-(2/3) := by
  rw [closed 3 0 (by decide) values3 checked3]
  have h := SeatingFractionArithmetic.certify values3 (3+2*0) (2) 3 (by decide) (by decide +kernel)
  rw [h]; norm_num

theorem third : SeatingAllOrders.coefficient 3=10 := by
  rw [SeatingCoefficientTransform.coefficient 3 (by decide)]
  norm_num [Finset.sum_range_succ,part0,part1,part2,part3]

end SeatingThirdCorrection
namespace A393831Uniq
open Filter Topology

private lemma asymp_eq {p a b : ℕ → ℝ} {k : ℕ}
    (ha : ∀ m ≤ k, Tendsto (fun n : ℕ => (n : ℝ) ^ m * (p n - ∑ j ∈ Finset.range (m + 1), a j / (n : ℝ) ^ j)) atTop (𝓝 0))
    (hb : ∀ m ≤ k, Tendsto (fun n : ℕ => (n : ℝ) ^ m * (p n - ∑ j ∈ Finset.range (m + 1), b j / (n : ℝ) ^ j)) atTop (𝓝 0)) :
    ∀ m ≤ k, b m = a m := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hdiff := (ha m hm).sub (hb m hm)
    rw [sub_zero] at hdiff
    have hconst : Tendsto (fun _ : ℕ => b m - a m) atTop (𝓝 0) := by
      refine hdiff.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hsum : ∑ j ∈ Finset.range (m + 1), b j / (n : ℝ) ^ j -
          ∑ j ∈ Finset.range (m + 1), a j / (n : ℝ) ^ j = (b m - a m) / (n : ℝ) ^ m := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hprev : ∑ j ∈ Finset.range m, b j / (n : ℝ) ^ j = ∑ j ∈ Finset.range m, a j / (n : ℝ) ^ j := by
          apply Finset.sum_congr rfl
          intro j hj
          have hjm : j < m := Finset.mem_range.mp hj
          rw [ih j hjm (by omega)]
        rw [hprev]
        ring
      have hfactor : (n : ℝ) ^ m * (p n - ∑ j ∈ Finset.range (m + 1), a j / (n : ℝ) ^ j) -
          (n : ℝ) ^ m * (p n - ∑ j ∈ Finset.range (m + 1), b j / (n : ℝ) ^ j) =
          (n : ℝ) ^ m * (∑ j ∈ Finset.range (m + 1), b j / (n : ℝ) ^ j -
            ∑ j ∈ Finset.range (m + 1), a j / (n : ℝ) ^ j) := by ring
      rw [hfactor, hsum]
      have hpow : (n : ℝ) ^ m ≠ 0 := pow_ne_zero m hn0
      field_simp [hpow]
    have h0 : b m - a m = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
    linarith

end A393831Uniq

theorem OMA.solution : OMA.R_oeis_a393831_R1.H2 := by
  intro b hb
  have heq := A393831Uniq.asymp_eq (k := 3)
    (fun m _ => SeatingAllOrders.normalized m) hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (heq 0 (by decide)).trans SeatingLeadingTerm.leading
  · exact (heq 1 (by decide)).trans SeatingFirstCorrection.first
  · exact (heq 2 (by decide)).trans SeatingSecondCorrection.second
  · exact (heq 3 (by decide)).trans SeatingThirdCorrection.third
