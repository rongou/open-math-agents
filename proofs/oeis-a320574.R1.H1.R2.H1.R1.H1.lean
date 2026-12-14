import OMAReductions.R_oeis_a320574_R1_H1_R2_H1_R1
-- Credit: @mathceo


/-! Weighted upper bound for squared distances on an involutive rook board. -/
namespace H1WeightedGap

abbrev Edge (n : Nat) := Fin n × Fin n
variable {n : Nat}

def gap (i j : Fin n) : Nat := (i.val-j.val) + (j.val-i.val)

def label (p : Fin n → Fin n) (e : Edge n) : Nat :=
  (gap e.1 e.2)^2 + (gap (p e.1) (p e.2))^2

def rowWeight (w : Nat → Nat) (e : Edge n) : Nat := w (gap e.1 e.2)

def orderedEdges (n : Nat) : List (Edge n) := (List.finRange n).flatMap fun i =>
  ((List.finRange n).filter fun j => decide (i ≠ j)).map fun j => (i,j)

def rowBudget (n : Nat) (w : Nat → Nat) : Nat := ((orderedEdges n).map (rowWeight w)).sum

def orbitCost (w : Nat → Nat) (a b : Nat) : Nat :=
  if a = b then w a + w b else 2*(w a+w b)

private theorem gap_comm (i j : Fin n) : gap i j = gap j i := Nat.add_comm ..

private theorem gap_bounds {i j : Fin n} (h : i ≠ j) : 0 < gap i j ∧ gap i j < n := by
  have ne : i.val ≠ j.val := fun eq => h (Fin.ext eq)
  have hi := i.isLt
  have hj := j.isLt
  unfold gap
  omega

private theorem mem_ordered {i j : Fin n} : (i,j) ∈ orderedEdges n ↔ i ≠ j := by
  constructor
  · intro h
    obtain ⟨a,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp h
    cases eq
    simpa using (List.mem_filter.mp hb).2
  · intro h
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr
      ⟨j,List.mem_filter.mpr ⟨List.mem_finRange j,by simpa using h⟩,rfl⟩⟩

private def both (i j : Fin n) : List (Edge n) := [(i,j),(j,i)]

private theorem both_cases {i j : Fin n} {e : Edge n} (m : e ∈ both i j) :
    e = (i,j) ∨ e = (j,i) := by simpa [both] using m

private theorem both_facts (p : Fin n → Fin n) (w : Nat → Nat) {i j : Fin n} (ne : i ≠ j) :
    (both i j).Nodup ∧ both i j ⊆ orderedEdges n ∧
    (∀ e ∈ both i j, label p e = label p (i,j)) ∧
    (∀ e ∈ both i j, gap e.1 e.2 = gap i j) ∧
    ((both i j).map (rowWeight w)).sum = 2*w (gap i j) := by
  refine ⟨by simp [both,List.nodup_cons,ne],?_,?_,?_,?_⟩
  · intro e he
    rcases both_cases he with rfl | rfl
    · exact mem_ordered.mpr ne
    · exact mem_ordered.mpr (Ne.symm ne)
  · intro e he
    rcases both_cases he with rfl | rfl
    · rfl
    · simp only [label,gap_comm j i,gap_comm (p j) (p i)]
  · intro e he
    rcases both_cases he with rfl | rfl
    · rfl
    · exact gap_comm _ _
  · simp [both,rowWeight,gap_comm j i,Nat.two_mul]

private theorem orbit_pays (p : Fin n → Fin n) (w : Nat → Nat) (invol : ∀ i, p (p i) = i)
    {i j : Fin n} (ne : i ≠ j) :
    ∃ es : List (Edge n), es.Nodup ∧ es ⊆ orderedEdges n ∧
      (∀ e ∈ es, label p e = label p (i,j)) ∧
      orbitCost w (gap i j) (gap (p i) (p j)) = (es.map (rowWeight w)).sum := by
  obtain ⟨nd₁,sub₁,lab₁,gap₁,sum₁⟩ := both_facts p w ne
  by_cases same : gap i j = gap (p i) (p j)
  · refine ⟨both i j,nd₁,sub₁,lab₁,?_⟩
    rw [sum₁,orbitCost,if_pos same,← same,Nat.two_mul]
  · have pne : p i ≠ p j := fun eq => ne (by simpa only [invol] using congrArg p eq)
    obtain ⟨nd₂,sub₂,lab₂,gap₂,sum₂⟩ := both_facts p w pne
    have reflect : label p (p i,p j) = label p (i,j) := by
      simp only [label,invol,Nat.add_comm]
    refine ⟨both i j ++ both (p i) (p j),?_,?_,?_,?_⟩
    · apply List.nodup_append.mpr
      refine ⟨nd₁,nd₂,?_⟩
      intro a ha b hb eq
      subst b
      exact same ((gap₁ a ha).symm.trans (gap₂ a hb))
    · intro e he
      exact (List.mem_append.mp he).elim (fun h => sub₁ h) (fun h => sub₂ h)
    · intro e he
      rcases List.mem_append.mp he with ha | hb
      · exact lab₁ e ha
      · exact (lab₂ e hb).trans reflect
    · rw [orbitCost,if_neg same,List.map_append,List.sum_append_nat,sum₁,sum₂,Nat.mul_add]

private theorem subset_cost {α : Type} (fee : α → Nat) (small large : List α)
    (distinct : small.Nodup) (sub : small ⊆ large) :
    (small.map fee).sum ≤ (large.map fee).sum := by
  induction small generalizing large with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨left,right,rfl⟩ := List.append_of_mem (sub (by simp : x ∈ x :: xs))
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp distinct
    have rest : xs ⊆ left ++ right := by
      intro y hy
      have h := sub (List.mem_cons_of_mem x hy)
      have ne : y ≠ x := fun eq => absent (eq ▸ hy)
      simpa only [List.mem_append,List.mem_cons,ne,false_or] using h
    have count := ih (left ++ right) tail rest
    simp only [List.map_cons,List.map_append,List.sum_append_nat,List.sum_cons] at count ⊢
    omega

private theorem collect {α : Type} (lab fee : α → Nat) (price : Nat → Nat)
    (all : List α) (ds : List Nat) (distinct : ds.Nodup)
    (paid : ∀ d ∈ ds, ∃ g : List α, g.Nodup ∧ g ⊆ all ∧
        (∀ e ∈ g, lab e = d) ∧ price d ≤ (g.map fee).sum) :
    ∃ u : List α, u.Nodup ∧ u ⊆ all ∧ (∀ e ∈ u, lab e ∈ ds) ∧
      (ds.map price).sum ≤ (u.map fee).sum := by
  induction ds with
  | nil => exact ⟨[],by simp,by simp,by simp,by simp⟩
  | cons d ds ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp distinct
    obtain ⟨g,gd,gs,gl,gc⟩ := paid d (by simp)
    obtain ⟨u,ud,us,ul,uc⟩ := ih tail (fun x hx => paid x (List.mem_cons_of_mem d hx))
    refine ⟨g ++ u,?_,?_,?_,?_⟩
    · apply List.nodup_append.mpr
      refine ⟨gd,ud,?_⟩
      intro a ha b hb eq
      subst b
      exact absent (gl a ha ▸ ul a hb)
    · intro e he
      exact (List.mem_append.mp he).elim (fun h => gs h) (fun h => us h)
    · intro e he
      rcases List.mem_append.mp he with hg | hu
      · exact List.mem_cons.mpr (.inl (gl e hg))
      · exact List.mem_cons_of_mem _ (ul e hu)
    · simp only [List.map_cons,List.sum_cons,List.map_append,List.sum_append_nat]
      exact Nat.add_le_add gc uc

/-- The prices of any distinct realized squared distances on an involution
sum to at most the row budget. The weight and price functions are arbitrary
natural-valued functions satisfying the indicated finite gap inequalities. -/
theorem weighted_upper (p : Fin n → Fin n) (invol : ∀ i, p (p i) = i)
    (w price : Nat → Nat)
    (admissible : ∀ a b, 0 < a → a < n → 0 < b → b < n →
      price (a^2+b^2) ≤ orbitCost w a b)
    (ds : List Nat) (distinct : ds.Nodup)
    (realized : ∀ d ∈ ds, ∃ i j : Fin n, i ≠ j ∧ label p (i,j) = d) :
    (ds.map price).sum ≤ rowBudget n w := by
  have paid : ∀ d ∈ ds, ∃ g : List (Edge n), g.Nodup ∧ g ⊆ orderedEdges n ∧
      (∀ e ∈ g, label p e = d) ∧ price d ≤ (g.map (rowWeight w)).sum := by
    intro d hd
    obtain ⟨i,j,ne,rfl⟩ := realized d hd
    have pne : p i ≠ p j := fun eq => ne (by simpa only [invol] using congrArg p eq)
    obtain ⟨lo₁,hi₁⟩ := gap_bounds ne
    obtain ⟨lo₂,hi₂⟩ := gap_bounds pne
    obtain ⟨g,nd,sub,same,cost⟩ := orbit_pays p w invol ne
    exact ⟨g,nd,sub,same,cost ▸ admissible _ _ lo₁ hi₁ lo₂ hi₂⟩
  obtain ⟨u,nd,sub,_,count⟩ := collect (label p) (rowWeight w) price (orderedEdges n) ds distinct paid
  exact Nat.le_trans count (subset_cost (rowWeight w) u (orderedEdges n) nd sub)

end H1WeightedGap

namespace H1WeightedGap
open Finset OMA.S_oeis_a320574

/-- Squared distances in natural numbers, using the same upper triangle as OMA. -/
def values {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset ℕ :=
  ((univ : Finset (Fin n × Fin n)).filter fun e => e.1 < e.2).image (label p)

private theorem gap_sq {n : ℕ} (a b : Fin n) :
    ((gap a b : ℕ) : ℤ)^2 = ((a : ℤ) - b)^2 := by
  unfold gap
  by_cases h : a.val ≤ b.val
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h]
    ring
  · have h' := le_of_not_ge h
    rw [Nat.sub_eq_zero_of_le h', Nat.add_zero, Nat.cast_sub h']

theorem values_card {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (values p).card = numD n p := by
  have E : (values p).image (fun q : ℕ => (q : ℤ)) =
      ((univ : Finset (Fin n × Fin n)).filter fun e => e.1 < e.2).image
        (fun e => ((e.1 : ℤ) - e.2)^2 + ((p e.1 : ℤ) - p e.2)^2) := by
    unfold values
    rw [image_image]
    apply image_congr
    intro e _
    simp only [Function.comp_apply, label, Nat.cast_add, Nat.cast_pow, gap_sq]
  unfold numD
  rw [← E, card_image_of_injective _ Nat.cast_injective]

/-- A price cutoff changes the weighted orbit bound into a bound on the
    official score. The universe may contain unattained squared distances. -/
theorem cutoff {n : ℕ} (p : Equiv.Perm (Fin n)) (sym : p⁻¹ = p)
    (w price : ℕ → ℕ) (L : ℕ) (U : Finset ℕ) (hu : values p ⊆ U)
    (adm : ∀ a b, 0 < a → a < n → 0 < b → b < n →
      price (a^2+b^2) ≤ orbitCost w a b) :
    L * numD n p ≤ rowBudget n w + ∑ d ∈ U, (L - price d) := by
  classical
  have inv (i : Fin n) : p (p i) = i := by
    have h : p⁻¹ (p i) = i := p.symm_apply_apply i
    rwa [sym] at h
  have realized : ∀ d ∈ (values p).toList, ∃ i j : Fin n, i ≠ j ∧ label p (i,j) = d := by
    intro d hd
    obtain ⟨⟨i,j⟩, h, eq⟩ := mem_image.mp (mem_toList.mp hd : d ∈ values p)
    exact ⟨i, j, (mem_filter.mp h).2.ne, eq⟩
  have paid := weighted_upper p inv w price adm (values p).toList (values p).nodup_toList realized
  have total : ∑ d ∈ values p, price d ≤ rowBudget n w := by
    simpa only [Finset.sum_map_toList] using paid
  have slack := sum_le_sum_of_subset_of_nonneg hu
    (fun d _ _ => Nat.zero_le (L - price d))
  rw [← values_card, Nat.mul_comm]
  calc
    (values p).card * L = ∑ _d ∈ values p, L := by simp
    _ ≤ ∑ d ∈ values p, (price d + (L - price d)) := sum_le_sum (fun d _ => by omega)
    _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add total slack

/-- A certificate checked once against a comparison board then handles all
    involutions of that size. The universe uses positive leg lengths only. -/
def possible (n : ℕ) : Finset ℕ :=
  (((Ico 1 n) ×ˢ (Ico 1 n)) : Finset (ℕ × ℕ)).image (fun ab => ab.1^2 + ab.2^2)

theorem improve {n : ℕ} (q : Equiv.Perm (Fin n)) (w price : ℕ → ℕ) (L : ℕ)
    (adm : ∀ a b, 0 < a → a < n → 0 < b → b < n →
      price (a^2+b^2) ≤ orbitCost w a b)
    (certificate : rowBudget n w + ∑ d ∈ possible n, (L - price d) < L * numD n q)
    (p : Equiv.Perm (Fin n)) (sym : p⁻¹ = p) : numD n p < numD n q := by
  have hu : values p ⊆ possible n := by
    intro d hd
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := mem_image.mp hd
    have h : i ≠ j := (mem_filter.mp hij).2.ne
    have bounds {a b : Fin n} (ne : a ≠ b) : 1 ≤ gap a b ∧ gap a b < n := by
      have h' : a.val ≠ b.val := fun eq => ne (Fin.ext eq)
      have ha := a.isLt
      have hb := b.isLt
      unfold gap
      omega
    apply mem_image.mpr
    exact ⟨(gap i j, gap (p i) (p j)), mem_product.mpr
      ⟨mem_Ico.mpr (bounds h), mem_Ico.mpr (bounds (p.injective.ne h))⟩, rfl⟩
  have lt := lt_of_le_of_lt (cutoff p sym w price L (possible n) hu adm) certificate
  by_contra! h
  exact (not_lt_of_ge (Nat.mul_le_mul_left L h)) lt

/-- Binary gap prices. Outside the short square each norm must charge at
    least two ordered long row gaps on an involution. -/
theorem short_bound {n : ℕ} (p : Equiv.Perm (Fin n)) (sym : p⁻¹ = p) (h : ℕ) :
    2 * numD n p ≤ rowBudget n (fun a => if h < a then 1 else 0) +
      2 * (possible (h+1)).card := by
  classical
  let S := possible (h+1)
  let w := fun a : ℕ => if h < a then 1 else 0
  let price := fun d : ℕ => if d ∈ S then 0 else 2
  have adm (a b : ℕ) (ha : 0 < a) (_ : a < n) (hb : 0 < b) (_ : b < n) :
      price (a^2+b^2) ≤ orbitCost w a b := by
    by_cases ha' : h < a <;> by_cases hb' : h < b
    · by_cases eq : a = b <;> simp [price, orbitCost, w, ha', hb', eq] <;> split <;> omega
    · have ne : a ≠ b := by omega
      simp [price, orbitCost, w, ne, ha', hb']; split <;> omega
    · have ne : a ≠ b := by omega
      simp [price, orbitCost, w, ne, ha', hb']; split <;> omega
    · have mem : a^2+b^2 ∈ S := mem_image.mpr
        ⟨(a,b), mem_product.mpr ⟨mem_Ico.mpr ⟨ha, by omega⟩, mem_Ico.mpr ⟨hb, by omega⟩⟩, rfl⟩
      simp [price, mem]
  have le := cutoff p sym w price 2 (values p ∪ S) subset_union_left adm
  have slack : ∑ d ∈ values p ∪ S, (2 - price d) = 2 * S.card := by
    calc
      _ = ∑ d ∈ S, (2 - price d) := by
        symm
        apply sum_subset subset_union_right
        intro d _ hd
        simp [price, hd]
      _ = ∑ _d ∈ S, 2 := sum_congr rfl (fun d hd => by simp [price, hd])
      _ = _ := by simp [Nat.mul_comm]
  simpa only [slack] using le

def countLabels (xs : List ℕ) : ℕ := (Std.TreeSet.ofList xs compare).size

private theorem countLabels_eq (xs : List ℕ) : countLabels xs = xs.toFinset.card := by
  let t := Std.TreeSet.ofList xs compare
  have nodup : t.toList.Nodup :=
    t.distinct_toList.imp (by intro a b h e; subst b; exact h (by simp))
  let s : Finset ℕ := ⟨t.toList,nodup⟩
  have eq : s = xs.toFinset := by
    ext d
    change d ∈ t.toList ↔ d ∈ xs.toFinset
    rw [Std.TreeSet.mem_toList, show t = _ from rfl, Std.TreeSet.mem_ofList]
    simp
  change t.size = xs.toFinset.card
  rw [← eq, ← t.length_toList]
  rfl

def shortCount (h : ℕ) : ℕ :=
  let a := (List.range h).map Nat.succ
  countLabels (a.flatMap fun i => a.map fun j => i^2+j^2)

private theorem shortCount_eq (h : ℕ) : shortCount h = (possible (h+1)).card := by
  unfold shortCount
  rw [countLabels_eq]
  congr 1
  ext d
  simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_range, possible,
    mem_image, mem_product, mem_Ico, Prod.exists]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨a+1,b+1,⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,rfl⟩
  · rintro ⟨a,b,⟨⟨ha,ha'⟩,⟨hb,hb'⟩⟩,rfl⟩
    exact ⟨a,⟨a-1,by omega,by omega⟩,b,⟨b-1,by omega,by omega⟩,rfl⟩

def witnessScore {n : ℕ} (q : Fin n → Fin n) : ℕ :=
  countLabels ((List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i < j)).map fun j => label q (i,j))

private theorem witnessScore_eq {n : ℕ} (q : Equiv.Perm (Fin n)) : witnessScore q = numD n q := by
  rw [← values_card]
  unfold witnessScore
  rw [countLabels_eq]
  congr 1
  ext d
  simp [values, List.mem_flatMap, Prod.exists]

theorem short_improve {n : ℕ} (q : Equiv.Perm (Fin n)) (h : ℕ)
    (checked : rowBudget n (fun a => if h < a then 1 else 0) + 2 * shortCount h <
      2 * witnessScore q) (p : Equiv.Perm (Fin n)) (sym : p⁻¹ = p) : numD n p < numD n q := by
  rw [shortCount_eq, witnessScore_eq] at checked
  have le := short_bound p sym h
  omega

/-- Every remaining orbit consists of the first free row and its image.
    The two writes agree when the row is fixed. -/
def visit {n : ℕ} (T : ℕ) : ℕ → List (Fin n) → (Fin n → Fin n) → Bool
  | _, [], f => decide (witnessScore f < T)
  | 0, _ :: _, _ => false
  | fuel+1, i :: rest, f => (i :: rest).all fun j =>
    visit T fuel (rest.filter fun k => decide (k ≠ i ∧ k ≠ j))
      (fun k => if k = i then j else if k = j then i else f k)

private theorem visit_sound {n T : ℕ} (p : Equiv.Perm (Fin n)) (sym : p⁻¹ = p)
    (fuel : ℕ) (todo : List (Fin n)) (f : Fin n → Fin n)
    (closed : ∀ i ∈ todo, p i ∈ todo) (known : ∀ i ∉ todo, f i = p i)
    (ok : visit T fuel todo f = true) : numD n p < T := by
  induction fuel generalizing todo f with
  | zero =>
    cases todo with
    | nil => simpa [visit, show f = ⇑p from funext (fun k => known k (by simp)), witnessScore_eq] using ok
    | cons => simp [visit] at ok
  | succ fuel ih =>
    cases todo with
    | nil => simpa [visit, show f = ⇑p from funext (fun k => known k (by simp)), witnessScore_eq] using ok
    | cons i rest =>
      have inv (a : Fin n) : p (p a) = a := by
        have e : p⁻¹ (p a) = a := p.symm_apply_apply a
        rwa [sym] at e
      have pj := closed i (List.mem_cons_self ..)
      have next := List.all_eq_true.mp ok (p i) pj
      apply ih _ _ _ _ next
      · intro k hk
        obtain ⟨mem,ki,kj⟩ := (show k ∈ rest ∧ k ≠ i ∧ k ≠ p i by simpa using hk)
        have old := closed k (List.mem_cons_of_mem i mem)
        have n₁ : p k ≠ i := fun e => kj (by rw [← e, inv])
        have n₂ : p k ≠ p i := p.injective.ne ki
        simpa [n₁,n₂] using ((List.mem_cons.mp old).resolve_left n₁)
      · intro k hk
        by_cases ki : k = i
        · simp [ki]
        by_cases kj : k = p i
        · simp [kj,inv]
        have outside : k ∉ i :: rest := by simpa [ki,kj] using hk
        simp [ki,kj,known k outside]

theorem small_improve {n : ℕ} (q : Equiv.Perm (Fin n))
    (ok : visit (witnessScore q) n (List.finRange n) id = true)
    (p : Equiv.Perm (Fin n)) (sym : p⁻¹ = p) : numD n p < numD n q := by
  rw [← witnessScore_eq q]
  exact visit_sound p sym n (List.finRange n) id (by simp) (by simp) ok

def branch {n : ℕ} (T : ℕ) (next : List (Fin n) → (Fin n → Fin n) → Bool)
    (todo : List (Fin n)) (f : Fin n → Fin n) (j : Fin n) : Bool :=
  match todo with
  | [] => decide (witnessScore f < T)
  | i :: rest => if j ∈ i :: rest then
      next (rest.filter fun k => decide (k ≠ i ∧ k ≠ j))
        (fun k => if k = i then j else if k = j then i else f k)
    else true

private theorem combine {n T fuel : ℕ} (row : Fin n) (todo : List (Fin n))
    (f : Fin n → Fin n) (ok : ∀ j, branch T (visit T fuel) todo f j = true) :
    visit T (fuel+1) todo f = true := by
  cases todo with
  | nil => simpa [visit, branch] using ok row
  | cons i rest =>
    apply List.all_eq_true.mpr
    intro j hj
    simpa only [branch, if_pos hj] using ok j

def firstTwo {n : ℕ} (T : ℕ) (j k : Fin n) : Bool :=
  branch T (fun rest f => branch T (visit T n) rest f k) (List.finRange n) id j

theorem two_checked {n : ℕ} [NeZero n] (q : Equiv.Perm (Fin n)) (T : ℕ)
    (lower : T ≤ witnessScore q) (ok : ∀ j k : Fin n, firstTwo T j k = true)
    (p : Equiv.Perm (Fin n)) (sym : p⁻¹ = p) : numD n p < numD n q := by
  have first (j : Fin n) : branch T (visit T (n+1)) (List.finRange n) id j = true := by
    have allk := ok j
    unfold firstTwo at allk
    cases eq : List.finRange n with
    | nil => simpa only [eq, branch] using allk 0
    | cons i rest =>
      by_cases mem : j ∈ i :: rest
      · simp only [branch, if_pos mem]
        apply combine j
        intro k
        simpa only [eq, branch, if_pos mem] using allk k
      · simp [branch,mem]
  have all := combine (0 : Fin n) (List.finRange n) id first
  have bound := visit_sound p sym (n+1+1) (List.finRange n) id (by simp) (by simp) all
  rw [witnessScore_eq] at lower
  omega

end H1WeightedGap

namespace OMAHalfTurnPrice

open Finset OMA.S_oeis_a320574

abbrev Edge (n : ℕ) := Fin n × Fin n

def edges (n : ℕ) : Finset (Edge n) := univ.filter fun e => e.1 < e.2

def gap {n : ℕ} (i j : Fin n) : ℕ := (i.val-j.val) + (j.val-i.val)

def label {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Edge n) : ℤ :=
  ((e.1 : ℤ) - e.2)^2 + ((p e.1 : ℤ) - p e.2)^2

def colors {n : ℕ} (p : Equiv.Perm (Fin n)) := (edges n).image (label p)

/-- The extra copy of an antipodal edge pays for its singleton half-turn orbit. -/
def rowFee {n : ℕ} (w : ℕ → ℕ) (e : Edge n) : ℕ :=
  if e.1.val + e.2.val + 1 = n then 2 * w (gap e.1 e.2) else w (gap e.1 e.2)

def rowBudget (n : ℕ) (w : ℕ → ℕ) := ∑ e : Edge n, rowFee w e

private def cost {n : ℕ} (p : Equiv.Perm (Fin n)) (w : ℕ → ℕ) (e : Edge n) :=
  rowFee w e + rowFee w (p e.1, p e.2)

private theorem commutes {n : ℕ} {p : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * p * Fin.revPerm = p) (i : Fin n) : p i.rev = (p i).rev := by
  have a := DFunLike.congr_fun h i.rev
  change (p i.rev.rev).rev = p i.rev at a
  simpa only [Fin.rev_rev] using a.symm

private theorem opposite {n : ℕ} (i j : Fin n) :
    i.val + j.val + 1 = n ↔ j = i.rev := by
  rw [Fin.ext_iff, Fin.val_rev]
  have := i.isLt
  omega

private theorem gap_rev {n : ℕ} (i j : Fin n) : gap j.rev i.rev = gap i j := by
  unfold gap
  rw [Fin.val_rev, Fin.val_rev]
  have := i.isLt
  have := j.isLt
  omega

private theorem fee_swap {n : ℕ} (w : ℕ → ℕ) (i j : Fin n) :
    rowFee w (j,i) = rowFee w (i,j) := by simp [rowFee, gap, Nat.add_comm]

private theorem fee_rev {n : ℕ} (w : ℕ → ℕ) (i j : Fin n) :
    rowFee w (j.rev,i.rev) = rowFee w (i,j) := by
  simp only [rowFee, gap_rev, opposite, Fin.rev_rev]
  by_cases h : j = i.rev <;> simp [h, eq_comm]

private theorem label_rev {n : ℕ} {p : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * p * Fin.revPerm = p) (i j : Fin n) :
    label p (j.rev,i.rev) = label p (i,j) := by
  have rev (a : Fin n) : ((a.rev : ℕ) : ℤ) = (n : ℤ) - 1 - a := by
    have := a.isLt
    rw [Fin.val_rev]
    omega
  simp only [label, commutes h, rev]
  ring

private theorem oriented_budget {n : ℕ} (p : Equiv.Perm (Fin n)) (w : ℕ → ℕ) :
    (∑ e ∈ edges n, cost p w e) ≤ rowBudget n w := by
  let E := edges n
  let R := E.image Prod.swap
  have dis : Disjoint E R := by
    rw [Finset.disjoint_left]
    intro e he hr
    obtain ⟨⟨i,j⟩, h, rfl⟩ := mem_image.mp hr
    exact (mem_filter.mp he).2.not_gt (mem_filter.mp h).2
  have same : (∑ e ∈ R, cost p w e) = ∑ e ∈ E, cost p w e := by
    rw [show R = E.image Prod.swap from rfl, sum_image (fun _ _ _ _ eq => Prod.swap_injective eq)]
    apply sum_congr rfl
    rintro ⟨i,j⟩ _
    simp only [cost, Prod.swap, fee_swap w j i, fee_swap w (p j) (p i)]
  have le : (∑ e ∈ E ∪ R, cost p w e) ≤ ∑ e : Edge n, cost p w e :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_union dis, same] at le
  have perm := (p.prodCongr p).sum_comp (rowFee w)
  change (∑ e : Edge n, rowFee w (p e.1,p e.2)) = rowBudget n w at perm
  simp only [cost, sum_add_distrib, perm] at le
  change (∑ e ∈ E, (rowFee w e + rowFee w (p e.1,p e.2))) ≤ rowBudget n w
  rw [sum_add_distrib]
  change _ ≤ (∑ e : Edge n, rowFee w e) + rowBudget n w at le
  unfold rowBudget at *
  omega

/-- Sum of the prices of distinct distances in the actual OMA board.
The kernel checks the budget uniformly in the board size and all weights. -/
theorem price_bound {n : ℕ} (p : Equiv.Perm (Fin n))
    (h : Fin.revPerm * p * Fin.revPerm = p) (w : ℕ → ℕ) (price : ℤ → ℕ)
    (valid : ∀ i j : Fin n, i < j →
      price (label p (i,j)) ≤ w (gap i j) + w (gap (p i) (p j))) :
    2 * (∑ d ∈ colors p, price d) ≤ rowBudget n w := by
  have paid (d : ℤ) (hd : d ∈ colors p) :
      2 * price d ≤ ∑ e ∈ (edges n).filter (fun e => label p e = d), cost p w e := by
    obtain ⟨⟨i,j⟩, he, rfl⟩ := mem_image.mp hd
    have ij : i < j := (mem_filter.mp he).2
    let S := (edges n).filter (fun e => label p e = label p (i,j))
    have mem : (i,j) ∈ S := mem_filter.mpr ⟨he,rfl⟩
    have lower := valid i j ij
    by_cases anti : j = i.rev
    · change 2 * price (label p (i,j)) ≤ ∑ e ∈ S, cost p w e
      have c : cost p w (i,j) = 2*w (gap i j) + 2*w (gap (p i) (p j)) := by
        simp only [cost,rowFee,opposite,anti,commutes h,if_true]
      exact (by omega : 2 * price (label p (i,j)) ≤ cost p w (i,j)) |>.trans
        (single_le_sum (f := cost p w) (fun a _ => Nat.zero_le _) mem)
    · have mirror : (j.rev,i.rev) ∈ S := mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,Fin.rev_lt_rev.mpr ij⟩,label_rev h i j⟩
      have ne : (i,j) ≠ (j.rev,i.rev) := fun eq => anti (congrArg Prod.snd eq)
      have sub : {(i,j),(j.rev,i.rev)} ⊆ S := by
        intro e he'
        rcases mem_insert.mp he' with rfl | tail
        · exact mem
        · simp only [mem_singleton] at tail
          exact tail ▸ mirror
      have two := sum_le_sum_of_subset (f := cost p w) sub
      rw [sum_insert (by simpa using ne), sum_singleton] at two
      have mc : cost p w (j.rev,i.rev) = cost p w (i,j) := by
        simp only [cost,commutes h,fee_rev]
      rw [mc] at two
      have pn : p j ≠ (p i).rev := fun eq => anti (p.injective (eq.trans (commutes h i).symm))
      have c : cost p w (i,j) = w (gap i j) + w (gap (p i) (p j)) := by
        simp only [cost,rowFee,opposite,anti,pn,if_false]
      rw [c] at two
      change 2 * price (label p (i,j)) ≤ ∑ e ∈ S, cost p w e
      omega
  have bound := sum_le_sum paid
  rw [sum_fiberwise_of_maps_to (s := edges n) (t := colors p)
    (fun e he => mem_image_of_mem (label p) he) (cost p w)] at bound
  simpa only [two_mul, sum_add_distrib] using bound.trans (oriented_budget p w)

theorem label_eq {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    label p (i,j) = ((gap i j ^ 2 + gap (p i) (p j) ^ 2 : ℕ) : ℤ) := by
  have sq (a b : Fin n) : ((a : ℤ) - b)^2 = (gap a b : ℤ)^2 := by
    by_cases ab : a.val ≤ b.val
    · have e : (gap a b : ℤ) = (b : ℤ) - a := by unfold gap; omega
      rw [e]; ring
    · have e : (gap a b : ℤ) = (a : ℤ) - b := by unfold gap; omega
      rw [e]
  simp only [label, Nat.cast_add, Nat.cast_pow, sq]

/-- A finite certificate consists of a penalty on length labels. Every pair of
gaps must pay the threshold from its two weights and its label penalty. Only
the sum of the penalties enters the board-independent upper bound. -/
theorem certificate_bound {n : ℕ} (p : Equiv.Perm (Fin n))
    (h : Fin.revPerm * p * Fin.revPerm = p) (w : ℕ → ℕ)
    (T : ℕ) (penalty : ℤ → ℕ) (bins : Finset ℤ)
    (supported : ∀ d, d ∉ bins → penalty d = 0)
    (valid : ∀ a b : Fin n, 0 < a.val → 0 < b.val →
      T ≤ w a.val + w b.val + penalty ((a.val^2+b.val^2 : ℕ) : ℤ)) :
    2 * (numD n p * T) ≤ rowBudget n w + 2 * ∑ d ∈ bins, penalty d := by
  let price (d : ℤ) := T - penalty d
  have positive (a b : Fin n) (ne : a ≠ b) : 0 < gap a b ∧ gap a b < n := by
    have va := a.isLt
    have vb := b.isLt
    have ve : a.val ≠ b.val := fun eq => ne (Fin.ext eq)
    unfold gap
    omega
  have bound := price_bound p h w price (by
    intro i j ij
    have x := positive i j ij.ne
    have y := positive (p i) (p j) (p.injective.ne ij.ne)
    have cap := valid ⟨_,x.2⟩ ⟨_,y.2⟩ x.1 y.1
    dsimp only at cap
    simp only [price,label_eq]
    omega)
  let ds := colors p
  have cap : ds.card * T ≤ (∑ d ∈ ds, price d) + ∑ d ∈ ds, penalty d := by
    rw [← sum_add_distrib]
    have each (d : ℤ) (_ : d ∈ ds) : T ≤ price d + penalty d := by dsimp [price]; omega
    simpa only [sum_const,smul_eq_mul] using sum_le_sum each
  have ext : (∑ d ∈ ds, penalty d) ≤ ∑ d ∈ bins, penalty d := by
    calc
      _ = ∑ d ∈ ds ∩ bins, penalty d := by
        symm
        exact sum_subset inter_subset_left (by
          intro d hd hn
          exact supported d (fun hb => hn (mem_inter.mpr ⟨hd,hb⟩)))
      _ ≤ _ := sum_le_sum_of_subset inter_subset_right
  change 2 * (ds.card * T) ≤ _
  change 2 * (∑ d ∈ ds, price d) ≤ _ at bound
  omega


end OMAHalfTurnPrice

namespace H2MaskVerifier
open Finset OMAHalfTurnPrice OMA.S_oeis_a320574

def ones (a : ℕ) : ℕ :=
  let b := a-((a >>> 1) &&& 85)
  let c := (b &&& 51)+((b >>> 2) &&& 51)
  (c+(c >>> 4)) &&& 15

def count : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k+1, m, acc => count k (m >>> 8) (acc+ones (m%256))

def bitSum (m len : ℕ) := ∑ i ∈ range len, (m.testBit i).toNat

private theorem byte : ∀ i : Fin 256, ones i.val = bitSum i.val 8 := by decide +kernel

theorem count_spec (k m acc : ℕ) : count k m acc = acc + bitSum m (8*k) := by
  induction k generalizing m acc with
  | zero => simp [count,bitSum]
  | succ k ih =>
    have head : ones (m%256) = bitSum m 8 := by
      rw [byte ⟨m%256,Nat.mod_lt _ (by decide)⟩]
      apply sum_congr rfl
      intro i hi
      have bound := mem_range.mp hi
      change ((m % 256).testBit i).toNat = (m.testBit i).toNat
      rw [show 256 = 2^8 by decide,Nat.testBit_mod_two_pow]
      simp [bound]
    rw [count,ih,head]
    simp only [bitSum, Nat.mul_succ]
    rw [show 8*k+8=8+8*k by omega,sum_range_add]
    simp only [Nat.testBit_shiftRight,add_assoc]

def support (m len : ℕ) := (range len).filter (fun d => m.testBit d)

theorem support_card (m len : ℕ) : (support m len).card = bitSum m len := by
  unfold support bitSum
  rw [show ((range len).filter (fun d => m.testBit d)).card =
      ∑ _i ∈ (range len).filter (fun d => m.testBit d), (1:ℕ) by simp,sum_filter]
  apply sum_congr rfl
  intro d _
  cases h : m.testBit d <;> simp [h]

def collect {α : Type} (xs : List α) (f : α → ℕ) (seed : ℕ := 0) :=
  xs.foldl (fun m x => m ||| f x) seed

private theorem collect_bit {α : Type} (xs : List α) (f : α → ℕ) (seed d : ℕ) :
    (collect xs f seed).testBit d ↔ seed.testBit d ∨ ∃ x ∈ xs, (f x).testBit d := by
  induction xs generalizing seed with
  | nil => simp [collect]
  | cons x xs ih =>
    change (collect xs f (seed ||| f x)).testBit d ↔ _
    rw [ih,Nat.testBit_or]
    simp [or_assoc]

private theorem collect_zero {α : Type} (xs : List α) (f : α → ℕ) (d : ℕ) :
    (collect xs f).testBit d ↔ ∃ x ∈ xs, (f x).testBit d := by
  rw [collect_bit]
  simp

private theorem singleton_bit (x d : ℕ) : (1 <<< x).testBit d ↔ x=d := by
  simp [Nat.one_shiftLeft,Nat.testBit_two_pow]

def rawGap (x y : ℕ) := x-y+(y-x)

def scoreMask (n : ℕ) (v : ℕ → ℕ) := collect (List.range n) fun i =>
  collect (List.range i) fun j => 1 <<< ((i-j)^2 + (rawGap (v i) (v j))^2)

theorem score_lower {n : ℕ} (p : Equiv.Perm (Fin n)) (v : ℕ → ℕ)
    (agree : ∀ i : Fin n, v i.val=(p i).val) (k : ℕ) :
    count k (scoreMask n v) 0 ≤ numD n p := by
  rw [count_spec,zero_add,← support_card]
  change (support _ _).card ≤ (colors p).card
  apply card_le_card_of_injOn (fun d : ℕ => (d:ℤ))
  · intro d hd
    obtain ⟨_,hit⟩ := mem_filter.mp hd
    rw [scoreMask,collect_zero] at hit
    obtain ⟨i,hi,hit⟩ := hit
    rw [collect_zero] at hit
    obtain ⟨j,hj,eq⟩ := hit
    have iN := List.mem_range.mp hi
    have ji := List.mem_range.mp hj
    let a : Fin n := ⟨j,ji.trans iN⟩
    let b : Fin n := ⟨i,iN⟩
    refine mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,ji⟩,?_⟩
    rw [label_eq]
    have h := (singleton_bit _ _).mp eq
    have va : v j = (p a).val := agree a
    have vb : v i = (p b).val := agree b
    rw [va,vb] at h
    have ab : gap a b=i-j := by dsimp [a,b,gap]; omega
    have cd : gap (p a) (p b)=rawGap (p b).val (p a).val := by unfold gap rawGap;omega
    rw [ab,cd,h]
  · intro i _ j _ e; change (i:ℤ)=(j:ℤ) at e; exact_mod_cast e

def sqMask (g : ℕ) := collect (List.range g) fun i => 1 <<< ((i+1)^2)
def cutMask (g : ℕ) := collect (List.range g) fun i => sqMask g <<< ((i+1)^2)

theorem short_hit {a b g : ℕ} (pa : 0<a) (pb : 0<b) (ha : a≤g) (hb : b≤g) :
    (cutMask g).testBit (a^2+b^2) := by
  unfold cutMask
  rw [collect_zero]
  refine ⟨a-1,List.mem_range.mpr (by omega),?_⟩
  rw [show a-1+1=a by omega,Nat.testBit_shiftLeft]
  have sub : a^2+b^2-a^2=b^2 := by omega
  simp only [Nat.le_add_right,decide_true,Bool.true_and,sub]
  unfold sqMask
  rw [collect_zero]
  refine ⟨b-1,List.mem_range.mpr (by omega),?_⟩
  exact (singleton_bit _ _).mpr (by rw [show b-1+1=b by omega])


def fee (n : ℕ) (w : ℕ → ℕ) (i j : ℕ) :=
  if i+j+1=n then 2*w (rawGap i j) else w (rawGap i j)

def feeSum (n : ℕ) (w : ℕ → ℕ) :=
  ((List.range n).map fun i => ((List.range n).map (fee n w i)).sum).sum

private theorem sum_range_list (n : ℕ) (f : ℕ → ℕ) :
    (∑ i : Fin n, f i.val) = ((List.range n).map f).sum := by
  rw [← List.sum_toFinset f List.nodup_range]
  apply sum_bij (fun i _ => i.val)
  · intro i _; simpa using i.isLt
  · intro a _ b _ eq; exact Fin.ext eq
  · intro b hb; have lt : b<n := by simpa using hb
    exact ⟨⟨b,lt⟩,mem_univ _,rfl⟩
  · intro _ _; rfl

theorem feeSum_eq (n : ℕ) (w : ℕ → ℕ) : rowBudget n w = feeSum n w := by
  unfold rowBudget
  rw [← univ_product_univ,sum_product]
  change (∑ i : Fin n, ∑ j : Fin n, fee n w i.val j.val) = _
  simp_rw [sum_range_list]
  exact sum_range_list n (fun i => ((List.range n).map (fee n w i)).sum)

def cutWeight (g a : ℕ) := if g<a then 1 else 0

theorem cut_upper {n : ℕ} (σ : Equiv.Perm (Fin n)) (turn : Fin.revPerm*σ*Fin.revPerm=σ)
    (g k : ℕ) (fits : 2*g^2 < 8*k) :
    2*numD n σ ≤ feeSum n (cutWeight g)+2*count k (cutMask g) 0 := by
  let S := support (cutMask g) (8*k)
  let Z := S.image (fun d : ℕ => (d:ℤ))
  let penalty (d : ℤ) := if d∈Z then 1 else 0
  have bound := certificate_bound σ turn (cutWeight g) 1 penalty Z
    (fun d h => if_neg h) (by
      intro a b ap bp
      by_cases ha : g<a.val
      · rw [show cutWeight g a.val=1 from if_pos ha]; omega
      by_cases hb : g<b.val
      · rw [show cutWeight g b.val=1 from if_pos hb]; omega
      have inS : a.val^2+b.val^2∈S := by
        apply mem_filter.mpr
        have aa := Nat.pow_le_pow_left (le_of_not_gt ha) 2
        have bb := Nat.pow_le_pow_left (le_of_not_gt hb) 2
        exact ⟨mem_range.mpr (by omega),short_hit ap bp (le_of_not_gt ha) (le_of_not_gt hb)⟩
      have inside := mem_image_of_mem (fun d : ℕ => (d:ℤ)) inS
      change ((a.val^2+b.val^2:ℕ):ℤ) ∈ Z at inside
      have paid : penalty ((a.val^2+b.val^2:ℕ):ℤ)=1 := if_pos inside
      omega)
  have sum : (∑ d ∈ Z, penalty d) = Z.card := by
    have eq := sum_congr (s₁:=Z) (s₂:=Z) (f:=penalty) (g:=fun _ => 1) rfl (fun d hd => if_pos hd)
    simpa using eq
  have size : Z.card = S.card := card_image_of_injective S Nat.cast_injective
  rw [mul_one,feeSum_eq,sum,size] at bound
  simpa [count_spec,support_card,S] using bound

theorem cut_beats {n : ℕ} (p : Equiv.Perm (Fin n)) (v : ℕ → ℕ)
    (agree : ∀ i : Fin n, v i.val=(p i).val) (g k : ℕ) (fits : 2*g^2 < 8*k)
    (check : feeSum n (cutWeight g)+2*count k (cutMask g) 0 < 2*count k (scoreMask n v) 0) :
    ∀ σ : Equiv.Perm (Fin n), Fin.revPerm*σ*Fin.revPerm=σ → numD n σ < numD n p := by
  intro σ hs
  have upper := cut_upper σ hs g k fits
  have lower := score_lower p v agree k
  omega


def rampMask (n g t : ℕ) := collect (List.range (n-1)) fun i =>
  let a := i+1
  if a-g ≤ t then sqMask (min (n-1) (g+(t-(a-g)))) <<< (a^2) else 0

theorem ramp_hit {n a b g t : ℕ} (pa : 0<a) (pb : 0<b) (an : a<n) (bn : b<n)
    (cheap : (a-g)+(b-g) ≤ t) : (rampMask n g t).testBit (a^2+b^2) := by
  unfold rampMask
  rw [collect_zero]
  refine ⟨a-1,List.mem_range.mpr (by omega),?_⟩
  simp only [show a-1+1=a by omega,show a-g≤t by omega,if_true,Nat.testBit_shiftLeft,
    Nat.le_add_right,decide_true,Bool.true_and,show a^2+b^2-a^2=b^2 by omega,sqMask]
  rw [collect_zero]
  refine ⟨b-1,List.mem_range.mpr (by omega),?_⟩
  exact (singleton_bit _ _).mpr (by rw [show b-1+1=b by omega])

def rampCost (n g T k : ℕ) := ∑ t ∈ range T, count k (rampMask n g t) 0

theorem ramp_upper {n : ℕ} (σ : Equiv.Perm (Fin n)) (turn : Fin.revPerm*σ*Fin.revPerm=σ)
    (g T k : ℕ) (fits : 2*(n-1)^2 < 8*k) :
    2*(numD n σ*T) ≤ feeSum n (fun a => a-g)+2*rampCost n g T k := by
  let S (t : ℕ) := support (rampMask n g t) (8*k)
  let Z (t : ℕ) := (S t).image (fun d : ℕ => (d:ℤ))
  let bins := (range T).biUnion Z
  let penalty (d : ℤ) := ∑ t ∈ range T, if d∈Z t then 1 else 0
  have bound := certificate_bound σ turn (fun a => a-g) T penalty bins (by
    intro d hd
    apply sum_eq_zero
    intro t ht
    exact if_neg (fun h => hd (mem_biUnion.mpr ⟨t,ht,h⟩))) (by
      intro a b ap bp
      let price := (a.val-g)+(b.val-g)
      let d : ℕ := a.val^2+b.val^2
      have room : d < 8*k := by
        have aa := Nat.pow_le_pow_left (show a.val ≤ n-1 by have := a.isLt; omega) 2
        have bb := Nat.pow_le_pow_left (show b.val ≤ n-1 by have := b.isLt; omega) 2
        dsimp [d]; omega
      have hit (t : ℕ) (ht : price≤t) : (d:ℤ)∈Z t := by
        apply mem_image_of_mem
        exact mem_filter.mpr ⟨mem_range.mpr room,ramp_hit ap bp a.isLt b.isLt ht⟩
      let good := (range T).filter (fun t => price≤t)
      have interval : good = Ico price T := by ext t; simp [good,and_comm]
      have cover : good ⊆ (range T).filter (fun t => (d:ℤ)∈Z t) := by
        intro t ht
        obtain ⟨rt,priced⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨rt,hit t priced⟩
      have penal : penalty (d:ℤ) = ((range T).filter (fun t => (d:ℤ)∈Z t)).card := by
        unfold penalty
        rw [← sum_filter]
        simp
      have num := card_le_card cover
      rw [interval,Nat.card_Ico,← penal] at num
      change T ≤ price+penalty (d:ℤ)
      omega)
  have total : (∑ d ∈ bins, penalty d) = rampCost n g T k := by
    dsimp only [penalty,rampCost]
    rw [sum_comm]
    apply sum_congr rfl
    intro t ht
    rw [← sum_filter]
    have same : bins.filter (fun d => d∈Z t)=Z t := by
      ext d
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_biUnion.mpr ⟨t,ht,h⟩,h⟩⟩
    rw [same]
    have sz : (Z t).card=(S t).card := card_image_of_injective _ Nat.cast_injective
    simpa [count_spec,S,support_card] using sz
  rwa [feeSum_eq,total] at bound

theorem ramp_beats {n : ℕ} (p : Equiv.Perm (Fin n)) (v : ℕ → ℕ)
    (agree : ∀ i : Fin n, v i.val=(p i).val) (g T k : ℕ) (fits : 2*(n-1)^2 < 8*k)
    (check : feeSum n (fun a => a-g)+2*rampCost n g T k < 2*(count k (scoreMask n v) 0*T)) :
    ∀ σ : Equiv.Perm (Fin n), Fin.revPerm*σ*Fin.revPerm=σ → numD n σ < numD n p := by
  intro σ hs
  have upper := ramp_upper σ hs g T k fits
  have lower := score_lower p v agree k
  by_contra! bad
  exact (upper.trans_lt check).not_ge (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right T (lower.trans bad)))

end H2MaskVerifier

namespace H1WeightedGap
open Finset H2MaskVerifier OMA.S_oeis_a320574

theorem mask_improve {n : ℕ} (q : Equiv.Perm (Fin n)) (v : ℕ → ℕ)
    (agree : ∀ i : Fin n, v i.val = (q i).val) (h bytes : ℕ)
    (fits : 2*h^2 < 8*bytes)
    (ok : rowBudget n (fun a => if h < a then 1 else 0) + 2 * count bytes (cutMask h) 0 <
      2 * count bytes (scoreMask n v) 0)
    (p : Equiv.Perm (Fin n)) (sym : p⁻¹ = p) : numD n p < numD n q := by
  have sub : possible (h+1) ⊆ support (cutMask h) (8*bytes) := by
    intro d hd
    obtain ⟨⟨a,b⟩,ab,rfl⟩ := mem_image.mp hd
    obtain ⟨ha,hb⟩ := mem_product.mp ab
    obtain ⟨pa,ua⟩ := mem_Ico.mp ha
    obtain ⟨pb,ub⟩ := mem_Ico.mp hb
    have aa := Nat.pow_le_pow_left (show a ≤ h by omega) 2
    have bb := Nat.pow_le_pow_left (show b ≤ h by omega) 2
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),short_hit pa pb (by omega) (by omega)⟩
  have upper := card_le_card sub
  rw [support_card, ← Nat.zero_add (bitSum _ _), ← count_spec] at upper
  have lower := score_lower q v agree bytes
  have symBound := short_bound p sym h
  omega
end H1WeightedGap
namespace H1WeightedInstances
open OMA.S_oeis_a320574
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_4_0 : ∀ k : Fin 4,
    H1WeightedGap.firstTwo 4 (0 : Fin 4) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_4_1 : ∀ k : Fin 4,
    H1WeightedGap.firstTwo 4 (1 : Fin 4) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_4_2 : ∀ k : Fin 4,
    H1WeightedGap.firstTwo 4 (2 : Fin 4) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_4_3 : ∀ k : Fin 4,
    H1WeightedGap.firstTwo 4 (3 : Fin 4) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_4 : ∃ q : Equiv.Perm (Fin 4), ∀ p : Equiv.Perm (Fin 4),
    p⁻¹ = p → numD 4 p < numD 4 q := by
  let v (i : ℕ) := (0x1030200 >>> (8*i)) % 256
  let f (i : Fin 4) := Fin.ofNat 4 (v i.val)
  let g (i : Fin 4) := Fin.ofNat 4 ((0x2010300 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 4) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  apply H1WeightedGap.two_checked q 4 (by decide +kernel)
  intro j
  fin_cases j
  · exact first_4_0
  · exact first_4_1
  · exact first_4_2
  · exact first_4_3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_5_0 : ∀ k : Fin 5,
    H1WeightedGap.firstTwo 8 (0 : Fin 5) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_5_1 : ∀ k : Fin 5,
    H1WeightedGap.firstTwo 8 (1 : Fin 5) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_5_2 : ∀ k : Fin 5,
    H1WeightedGap.firstTwo 8 (2 : Fin 5) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_5_3 : ∀ k : Fin 5,
    H1WeightedGap.firstTwo 8 (3 : Fin 5) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_5_4 : ∀ k : Fin 5,
    H1WeightedGap.firstTwo 8 (4 : Fin 5) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_5 : ∃ q : Equiv.Perm (Fin 5), ∀ p : Equiv.Perm (Fin 5),
    p⁻¹ = p → numD 5 p < numD 5 q := by
  let v (i : ℕ) := (0x204030001 >>> (8*i)) % 256
  let f (i : Fin 5) := Fin.ofNat 5 (v i.val)
  let g (i : Fin 5) := Fin.ofNat 5 ((0x302040001 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 5) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  apply H1WeightedGap.two_checked q 8 (by decide +kernel)
  intro j
  fin_cases j
  · exact first_5_0
  · exact first_5_1
  · exact first_5_2
  · exact first_5_3
  · exact first_5_4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_6_0 : ∀ k : Fin 6,
    H1WeightedGap.firstTwo 11 (0 : Fin 6) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_6_1 : ∀ k : Fin 6,
    H1WeightedGap.firstTwo 11 (1 : Fin 6) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_6_2 : ∀ k : Fin 6,
    H1WeightedGap.firstTwo 11 (2 : Fin 6) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_6_3 : ∀ k : Fin 6,
    H1WeightedGap.firstTwo 11 (3 : Fin 6) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_6_4 : ∀ k : Fin 6,
    H1WeightedGap.firstTwo 11 (4 : Fin 6) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_6_5 : ∀ k : Fin 6,
    H1WeightedGap.firstTwo 11 (5 : Fin 6) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_6 : ∃ q : Equiv.Perm (Fin 6), ∀ p : Equiv.Perm (Fin 6),
    p⁻¹ = p → numD 6 p < numD 6 q := by
  let v (i : ℕ) := (0x20503040100 >>> (8*i)) % 256
  let f (i : Fin 6) := Fin.ofNat 6 (v i.val)
  let g (i : Fin 6) := Fin.ofNat 6 ((0x40203050100 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 6) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  apply H1WeightedGap.two_checked q 11 (by decide +kernel)
  intro j
  fin_cases j
  · exact first_6_0
  · exact first_6_1
  · exact first_6_2
  · exact first_6_3
  · exact first_6_4
  · exact first_6_5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_7_0 : ∀ k : Fin 7,
    H1WeightedGap.firstTwo 15 (0 : Fin 7) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_7_1 : ∀ k : Fin 7,
    H1WeightedGap.firstTwo 15 (1 : Fin 7) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_7_2 : ∀ k : Fin 7,
    H1WeightedGap.firstTwo 15 (2 : Fin 7) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_7_3 : ∀ k : Fin 7,
    H1WeightedGap.firstTwo 15 (3 : Fin 7) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_7_4 : ∀ k : Fin 7,
    H1WeightedGap.firstTwo 15 (4 : Fin 7) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_7_5 : ∀ k : Fin 7,
    H1WeightedGap.firstTwo 15 (5 : Fin 7) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_7_6 : ∀ k : Fin 7,
    H1WeightedGap.firstTwo 15 (6 : Fin 7) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_7 : ∃ q : Equiv.Perm (Fin 7), ∀ p : Equiv.Perm (Fin 7),
    p⁻¹ = p → numD 7 p < numD 7 q := by
  let v (i : ℕ) := (0x3050604020100 >>> (8*i)) % 256
  let f (i : Fin 7) := Fin.ofNat 7 (v i.val)
  let g (i : Fin 7) := Fin.ofNat 7 ((0x4050306020100 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 7) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  apply H1WeightedGap.two_checked q 15 (by decide +kernel)
  intro j
  fin_cases j
  · exact first_7_0
  · exact first_7_1
  · exact first_7_2
  · exact first_7_3
  · exact first_7_4
  · exact first_7_5
  · exact first_7_6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_8_0 : ∀ k : Fin 8,
    H1WeightedGap.firstTwo 20 (0 : Fin 8) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_8_1 : ∀ k : Fin 8,
    H1WeightedGap.firstTwo 20 (1 : Fin 8) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_8_2 : ∀ k : Fin 8,
    H1WeightedGap.firstTwo 20 (2 : Fin 8) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_8_3 : ∀ k : Fin 8,
    H1WeightedGap.firstTwo 20 (3 : Fin 8) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_8_4 : ∀ k : Fin 8,
    H1WeightedGap.firstTwo 20 (4 : Fin 8) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_8_5 : ∀ k : Fin 8,
    H1WeightedGap.firstTwo 20 (5 : Fin 8) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_8_6 : ∀ k : Fin 8,
    H1WeightedGap.firstTwo 20 (6 : Fin 8) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_8_7 : ∀ k : Fin 8,
    H1WeightedGap.firstTwo 20 (7 : Fin 8) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_8 : ∃ q : Equiv.Perm (Fin 8), ∀ p : Equiv.Perm (Fin 8),
    p⁻¹ = p → numD 8 p < numD 8 q := by
  let v (i : ℕ) := (0x203070405060100 >>> (8*i)) % 256
  let f (i : Fin 8) := Fin.ofNat 8 (v i.val)
  let g (i : Fin 8) := Fin.ofNat 8 ((0x502030406070100 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 8) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  apply H1WeightedGap.two_checked q 20 (by decide +kernel)
  intro j
  fin_cases j
  · exact first_8_0
  · exact first_8_1
  · exact first_8_2
  · exact first_8_3
  · exact first_8_4
  · exact first_8_5
  · exact first_8_6
  · exact first_8_7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_9_0 : ∀ k : Fin 9,
    H1WeightedGap.firstTwo 25 (0 : Fin 9) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_9_1 : ∀ k : Fin 9,
    H1WeightedGap.firstTwo 25 (1 : Fin 9) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_9_2 : ∀ k : Fin 9,
    H1WeightedGap.firstTwo 25 (2 : Fin 9) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_9_3 : ∀ k : Fin 9,
    H1WeightedGap.firstTwo 25 (3 : Fin 9) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_9_4 : ∀ k : Fin 9,
    H1WeightedGap.firstTwo 25 (4 : Fin 9) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_9_5 : ∀ k : Fin 9,
    H1WeightedGap.firstTwo 25 (5 : Fin 9) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_9_6 : ∀ k : Fin 9,
    H1WeightedGap.firstTwo 25 (6 : Fin 9) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_9_7 : ∀ k : Fin 9,
    H1WeightedGap.firstTwo 25 (7 : Fin 9) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem first_9_8 : ∀ k : Fin 9,
    H1WeightedGap.firstTwo 25 (8 : Fin 9) k = true := by
  intro k
  fin_cases k <;> decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_9 : ∃ q : Equiv.Perm (Fin 9), ∀ p : Equiv.Perm (Fin 9),
    p⁻¹ = p → numD 9 p < numD 9 q := by
  let v (i : ℕ) := (0x30408050607020100 >>> (8*i)) % 256
  let f (i : Fin 9) := Fin.ofNat 9 (v i.val)
  let g (i : Fin 9) := Fin.ofNat 9 ((0x60304050708020100 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 9) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  apply H1WeightedGap.two_checked q 25 (by decide +kernel)
  intro j
  fin_cases j
  · exact first_9_0
  · exact first_9_1
  · exact first_9_2
  · exact first_9_3
  · exact first_9_4
  · exact first_9_5
  · exact first_9_6
  · exact first_9_7
  · exact first_9_8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_10 : ∃ q : Equiv.Perm (Fin 10), ∀ p : Equiv.Perm (Fin 10),
    p⁻¹ = p → numD 10 p < numD 10 q := by
  let v (i : ℕ) := (0x5070408090006030201 >>> (8*i)) % 256
  let f (i : Fin 10) := Fin.ofNat 10 (v i.val)
  let g (i : Fin 10) := Fin.ofNat 10 ((0x5060803090702010004 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 10) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 3 21 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_11 : ∃ q : Equiv.Perm (Fin 11), ∀ p : Equiv.Perm (Fin 11),
    p⁻¹ = p → numD 11 p < numD 11 q := by
  let v (i : ℕ) := (0xa05070408090006030201 >>> (8*i)) % 256
  let f (i : Fin 11) := Fin.ofNat 11 (v i.val)
  let g (i : Fin 11) := Fin.ofNat 11 ((0xa05060803090702010004 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 11) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 3 26 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_12 : ∃ q : Equiv.Perm (Fin 12), ∀ p : Equiv.Perm (Fin 12),
    p⁻¹ = p → numD 12 p < numD 12 q := by
  let v (i : ℕ) := (0x10a0b080300020906040705 >>> (8*i)) % 256
  let f (i : Fin 12) := Fin.ofNat 12 (v i.val)
  let g (i : Fin 12) := Fin.ofNat 12 ((0x90a04080103000207050b06 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 12) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 4 31 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_13 : ∃ q : Equiv.Perm (Fin 13), ∀ p : Equiv.Perm (Fin 13),
    p⁻¹ = p → numD 13 p < numD 13 q := by
  let v (i : ℕ) := (0xc090a01020400080703060b05 >>> (8*i)) % 256
  let f (i : Fin 13) := Fin.ofNat 13 (v i.val)
  let g (i : Fin 13) := Fin.ofNat 13 ((0xc010a0b050402000703080906 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 13) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 5 37 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_14 : ∃ q : Equiv.Perm (Fin 14), ∀ p : Equiv.Perm (Fin 14),
    p⁻¹ = p → numD 14 p < numD 14 q := by
  let v (i : ℕ) := (0xd0c090a01020400080703060b05 >>> (8*i)) % 256
  let f (i : Fin 14) := Fin.ofNat 14 (v i.val)
  let g (i : Fin 14) := Fin.ofNat 14 ((0xd0c010a0b050402000703080906 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 14) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 5 43 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_15 : ∃ q : Equiv.Perm (Fin 15), ∀ p : Equiv.Perm (Fin 15),
    p⁻¹ = p → numD 15 p < numD 15 q := by
  let v (i : ℕ) := (0xe0d0c090a01020400080703060b05 >>> (8*i)) % 256
  let f (i : Fin 15) := Fin.ofNat 15 (v i.val)
  let g (i : Fin 15) := Fin.ofNat 15 ((0xe0d0c010a0b050402000703080906 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 15) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 5 50 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_16 : ∃ q : Equiv.Perm (Fin 16), ∀ p : Equiv.Perm (Fin 16),
    p⁻¹ = p → numD 16 p < numD 16 q := by
  let v (i : ℕ) := (0xf0e0d0c090a01020400080703060b05 >>> (8*i)) % 256
  let f (i : Fin 16) := Fin.ofNat 16 (v i.val)
  let g (i : Fin 16) := Fin.ofNat 16 ((0xf0e0d0c010a0b050402000703080906 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 16) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 6 57 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_17 : ∃ q : Equiv.Perm (Fin 17), ∀ p : Equiv.Perm (Fin 17),
    p⁻¹ = p → numD 17 p < numD 17 q := by
  let v (i : ℕ) := (0x100f0e0d0c090a01020400080703060b05 >>> (8*i)) % 256
  let f (i : Fin 17) := Fin.ofNat 17 (v i.val)
  let g (i : Fin 17) := Fin.ofNat 17 ((0x100f0e0d0c010a0b050402000703080906 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 17) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 7 65 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_18 : ∃ q : Equiv.Perm (Fin 18), ∀ p : Equiv.Perm (Fin 18),
    p⁻¹ = p → numD 18 p < numD 18 q := by
  let v (i : ℕ) := (0x7040f0e0d0c090a01021000081103060b05 >>> (8*i)) % 256
  let f (i : Fin 18) := Fin.ofNat 18 (v i.val)
  let g (i : Fin 18) := Fin.ofNat 18 ((0x4070f0e0d0c010a0b051102001003080906 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 18) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 7 73 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_19 : ∃ q : Equiv.Perm (Fin 19), ∀ p : Equiv.Perm (Fin 19),
    p⁻¹ = p → numD 19 p < numD 19 q := by
  let v (i : ℕ) := (0x91207041103020c0d0f0e100600050b080a01 >>> (8*i)) % 256
  let f (i : Fin 19) := Fin.ofNat 19 (v i.val)
  let g (i : Fin 19) := Fin.ofNat 19 ((0x110e0709080a0b030112021006040f0d0c0005 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 19) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 8 82 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_20 : ∃ q : Equiv.Perm (Fin 20), ∀ p : Equiv.Perm (Fin 20),
    p⁻¹ = p → numD 20 p < numD 20 q := by
  let v (i : ℕ) := (0x131207040f0e0d0c090a01021000081103060b05 >>> (8*i)) % 256
  let f (i : Fin 20) := Fin.ofNat 20 (v i.val)
  let g (i : Fin 20) := Fin.ofNat 20 ((0x131204070f0e0d0c010a0b051102001003080906 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 20) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 8 91 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_21 : ∃ q : Equiv.Perm (Fin 21), ∀ p : Equiv.Perm (Fin 21),
    p⁻¹ = p → numD 21 p < numD 21 q := by
  let v (i : ℕ) := (0x3131207040f0e0d0c090a01141000081102060b05 >>> (8*i)) % 256
  let f (i : Fin 21) := Fin.ofNat 21 (v i.val)
  let g (i : Fin 21) := Fin.ofNat 21 ((0x8131204070f0e0d0c010a0b051102001014030906 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 21) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 9 101 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_22 : ∃ q : Equiv.Perm (Fin 22), ∀ p : Equiv.Perm (Fin 22),
    p⁻¹ = p → numD 22 p < numD 22 q := by
  let v (i : ℕ) := (0x1503131207040f0e0d0c090a01141000081102060b05 >>> (8*i)) % 256
  let f (i : Fin 22) := Fin.ofNat 22 (v i.val)
  let g (i : Fin 22) := Fin.ofNat 22 ((0x1508131204070f0e0d0c010a0b051102001014030906 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 22) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 9 111 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_23 : ∃ q : Equiv.Perm (Fin 23), ∀ p : Equiv.Perm (Fin 23),
    p⁻¹ = p → numD 23 p < numD 23 q := by
  let v (i : ℕ) := (0x161503131207040f0e0d0c090a01141000081102060b05 >>> (8*i)) % 256
  let f (i : Fin 23) := Fin.ofNat 23 (v i.val)
  let g (i : Fin 23) := Fin.ofNat 23 ((0x161508131204070f0e0d0c010a0b051102001014030906 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 23) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 10 122 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_24 : ∃ q : Equiv.Perm (Fin 24), ∀ p : Equiv.Perm (Fin 24),
    p⁻¹ = p → numD 24 p < numD 24 q := by
  let v (i : ℕ) := (0x17161503131207040f0e0d0c090a01141000081102060b05 >>> (8*i)) % 256
  let f (i : Fin 24) := Fin.ofNat 24 (v i.val)
  let g (i : Fin 24) := Fin.ofNat 24 ((0x17161508131204070f0e0d0c010a0b051102001014030906 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 24) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 10 133 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_25 : ∃ q : Equiv.Perm (Fin 25), ∀ p : Equiv.Perm (Fin 25),
    p⁻¹ = p → numD 25 p < numD 25 q := by
  let v (i : ℕ) := (0x1817161503131207040f0e0d0c090a01141000081102060b05 >>> (8*i)) % 256
  let f (i : Fin 25) := Fin.ofNat 25 (v i.val)
  let g (i : Fin 25) := Fin.ofNat 25 ((0x1817161508131204070f0e0d0c010a0b051102001014030906 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 25) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 10 145 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_26 : ∃ q : Equiv.Perm (Fin 26), ∀ p : Equiv.Perm (Fin 26),
    p⁻¹ = p → numD 26 p < numD 26 q := by
  let v (i : ℕ) := (0x191817161503131207040f0e0d0c090a01141000081102060b05 >>> (8*i)) % 256
  let f (i : Fin 26) := Fin.ofNat 26 (v i.val)
  let g (i : Fin 26) := Fin.ofNat 26 ((0x191817161508131204070f0e0d0c010a0b051102001014030906 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 26) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 11 157 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_27 : ∃ q : Equiv.Perm (Fin 27), ∀ p : Equiv.Perm (Fin 27),
    p⁻¹ = p → numD 27 p < numD 27 q := by
  let v (i : ℕ) := (0x1a191817161503131207040f0e0d0c090a01141000081102060b05 >>> (8*i)) % 256
  let f (i : Fin 27) := Fin.ofNat 27 (v i.val)
  let g (i : Fin 27) := Fin.ofNat 27 ((0x1a191817161508131204070f0e0d0c010a0b051102001014030906 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 27) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 11 170 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_28 : ∃ q : Equiv.Perm (Fin 28), ∀ p : Equiv.Perm (Fin 28),
    p⁻¹ = p → numD 28 p < numD 28 q := by
  let v (i : ℕ) := (0x1b1a191817161503131207040f0e0d0c090a01141000081102060b05 >>> (8*i)) % 256
  let f (i : Fin 28) := Fin.ofNat 28 (v i.val)
  let g (i : Fin 28) := Fin.ofNat 28 ((0x1b1a191817161508131204070f0e0d0c010a0b051102001014030906 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 28) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 12 183 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_29 : ∃ q : Equiv.Perm (Fin 29), ∀ p : Equiv.Perm (Fin 29),
    p⁻¹ = p → numD 29 p < numD 29 q := by
  let v (i : ℕ) := (0x141b1c071819161503131a0a04090e0d170f12010c1000081102060b05 >>> (8*i)) % 256
  let f (i : Fin 29) := Fin.ofNat 29 (v i.val)
  let g (i : Fin 29) := Fin.ofNat 29 ((0x1a1b1217180c16151c130a04070b0e0d0801110f051902001014030906 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 29) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 13 197 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_30 : ∃ q : Equiv.Perm (Fin 30), ∀ p : Equiv.Perm (Fin 30),
    p⁻¹ = p → numD 30 p < numD 30 q := by
  let v (i : ℕ) := (0x1d141b1c071819161503131a0a04090e0d170f12010c1000081102060b05 >>> (8*i)) % 256
  let f (i : Fin 30) := Fin.ofNat 30 (v i.val)
  let g (i : Fin 30) := Fin.ofNat 30 ((0x1d1a1b1217180c16151c130a04070b0e0d0801110f051902001014030906 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 30) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 13 211 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_31 : ∃ q : Equiv.Perm (Fin 31), ∀ p : Equiv.Perm (Fin 31),
    p⁻¹ = p → numD 31 p < numD 31 q := by
  let v (i : ℕ) := (0x1e1d141b1c071819161503131a0a04090e0d170f12010c1000081102060b05 >>> (8*i)) % 256
  let f (i : Fin 31) := Fin.ofNat 31 (v i.val)
  let g (i : Fin 31) := Fin.ofNat 31 ((0x1e1d1a1b1217180c16151c130a04070b0e0d0801110f051902001014030906 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 31) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 14 226 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_32 : ∃ q : Equiv.Perm (Fin 32), ∀ p : Equiv.Perm (Fin 32),
    p⁻¹ = p → numD 32 p < numD 32 q := by
  let v (i : ℕ) := (0x1f1e1d141b1c071819161503131a0a04090e0d170f12010c1000081102060b05 >>> (8*i)) % 256
  let f (i : Fin 32) := Fin.ofNat 32 (v i.val)
  let g (i : Fin 32) := Fin.ofNat 32 ((0x1f1e1d1a1b1217180c16151c130a04070b0e0d0801110f051902001014030906 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 32) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 14 241 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_33 : ∃ q : Equiv.Perm (Fin 33), ∀ p : Equiv.Perm (Fin 33),
    p⁻¹ = p → numD 33 p < numD 33 q := by
  let v (i : ℕ) := (0x2014031d0b1b070c1819161500131c120409080d171a1e010f100a0e1102061f05 >>> (8*i)) % 256
  let f (i : Fin 33) := Fin.ofNat 33 (v i.val)
  let g (i : Fin 33) := Fin.ofNat 33 ((0x20010a1d121b0b17180c16151f1311040708050d191c060f0e1a0200101e030914 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 33) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 15 257 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_34 : ∃ q : Equiv.Perm (Fin 34), ∀ p : Equiv.Perm (Fin 34),
    p⁻¹ = p → numD 34 p < numD 34 q := by
  let v (i : ℕ) := (0x212014031d0b1b070c1819161500131c120409080d171a1e010f100a0e1102061f05 >>> (8*i)) % 256
  let f (i : Fin 34) := Fin.ofNat 34 (v i.val)
  let g (i : Fin 34) := Fin.ofNat 34 ((0x2120010a1d121b0b17180c16151f1311040708050d191c060f0e1a0200101e030914 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 34) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 16 273 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_35 : ∃ q : Equiv.Perm (Fin 35), ∀ p : Equiv.Perm (Fin 35),
    p⁻¹ = p → numD 35 p < numD 35 q := by
  let v (i : ℕ) := (0x22212014031d0b1b070c1819161500131c120409080d171a1e010f100a0e1102061f05 >>> (8*i)) % 256
  let f (i : Fin 35) := Fin.ofNat 35 (v i.val)
  let g (i : Fin 35) := Fin.ofNat 35 ((0x222120010a1d121b0b17180c16151f1311040708050d191c060f0e1a0200101e030914 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 35) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 16 290 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_36 : ∃ q : Equiv.Perm (Fin 36), ∀ p : Equiv.Perm (Fin 36),
    p⁻¹ = p → numD 36 p < numD 36 q := by
  let v (i : ℕ) := (0x2322212014031d0b1b070c1819161500131c120409080d1a171e010f100a0e1102061f05 >>> (8*i)) % 256
  let f (i : Fin 36) := Fin.ofNat 36 (v i.val)
  let g (i : Fin 36) := Fin.ofNat 36 ((0x23222120010a1d121b0c17180b16151f1311040708050d191c060f0e1a0200101e030914 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 36) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 17 307 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_37 : ∃ q : Equiv.Perm (Fin 37), ∀ p : Equiv.Perm (Fin 37),
    p⁻¹ = p → numD 37 p < numD 37 q := by
  let v (i : ℕ) := (0x24231516051f0a1d0b1e1a021c200700030818221b14190d0612090121040f17110c100e13 >>> (8*i)) % 256
  let f (i : Fin 37) := Fin.ofNat 37 (v i.val)
  let g (i : Fin 37) := Fin.ofNat 37 ((0x24231108171f1b1d18101a0e120521220f000b040206010d031c1e0a13160c200714190915 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 37) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 17 325 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_38 : ∃ q : Equiv.Perm (Fin 38), ∀ p : Equiv.Perm (Fin 38),
    p⁻¹ = p → numD 38 p < numD 38 q := by
  let v (i : ℕ) := (0x2524231516051f0a1d0b1e1a021c200700030818221b14190d0612090121040f17110c100e13 >>> (8*i)) % 256
  let f (i : Fin 38) := Fin.ofNat 38 (v i.val)
  let g (i : Fin 38) := Fin.ofNat 38 ((0x2524231108171f1b1d18101a0e120521220f000b040206010d031c1e0a13160c200714190915 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 38) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 18 343 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_39 : ∃ q : Equiv.Perm (Fin 39), ∀ p : Equiv.Perm (Fin 39),
    p⁻¹ = p → numD 39 p < numD 39 q := by
  let v (i : ℕ) := (0x262524231516051f0a1d0b1e1a021c200700030818221b14190d0612090121040f17110c100e13 >>> (8*i)) % 256
  let f (i : Fin 39) := Fin.ofNat 39 (v i.val)
  let g (i : Fin 39) := Fin.ofNat 39 ((0x262524231108171f1b1d18101a0e120521220f000b040206010d031c1e0a13160c200714190915 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 39) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 18 362 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_40 : ∃ q : Equiv.Perm (Fin 40), ∀ p : Equiv.Perm (Fin 40),
    p⁻¹ = p → numD 40 p < numD 40 q := by
  let v (i : ℕ) := (0x27262524231516051f0a1d0b1e1a021c200700030818221b14190d0612090121040f17110c100e13 >>> (8*i)) % 256
  let f (i : Fin 40) := Fin.ofNat 40 (v i.val)
  let g (i : Fin 40) := Fin.ofNat 40 ((0x27262524231108171f1b1d18101a0e120521220f000b040206010d031c1e0a13160c200714190915 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 40) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 18 381 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_41 : ∃ q : Equiv.Perm (Fin 41), ∀ p : Equiv.Perm (Fin 41),
    p⁻¹ = p → numD 41 p < numD 41 q := by
  let v (i : ℕ) := (0x2827262524231516051f0a1d0b1e1a021c200700030818221b14190d0612090121040f17110c100e13 >>> (8*i)) % 256
  let f (i : Fin 41) := Fin.ofNat 41 (v i.val)
  let g (i : Fin 41) := Fin.ofNat 41 ((0x2827262524231108171f1b1d18101a0e120521220f000b040206010d031c1e0a13160c200714190915 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 41) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 19 401 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_42 : ∃ q : Equiv.Perm (Fin 42), ∀ p : Equiv.Perm (Fin 42),
    p⁻¹ = p → numD 42 p < numD 42 q := by
  let v (i : ℕ) := (0x292827262524231516051f0a1d0b1e1a021c200700030818221b14190d0612090121040f17110c100e13 >>> (8*i)) % 256
  let f (i : Fin 42) := Fin.ofNat 42 (v i.val)
  let g (i : Fin 42) := Fin.ofNat 42 ((0x292827262524231108171f1b1d18101a0e120521220f000b040206010d031c1e0a13160c200714190915 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 42) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 19 421 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_43 : ∃ q : Equiv.Perm (Fin 43), ∀ p : Equiv.Perm (Fin 43),
    p⁻¹ = p → numD 43 p < numD 43 q := by
  let v (i : ℕ) := (0x2a292827262524231516051f0a1d0b1e1a021c200700030818221b14190d0612090121040f17110c100e13 >>> (8*i)) % 256
  let f (i : Fin 43) := Fin.ofNat 43 (v i.val)
  let g (i : Fin 43) := Fin.ofNat 43 ((0x2a292827262524231108171f1b1d18101a0e120521220f000b040206010d031c1e0a13160c200714190915 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 43) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 20 442 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_44 : ∃ q : Equiv.Perm (Fin 44), ∀ p : Equiv.Perm (Fin 44),
    p⁻¹ = p → numD 44 p < numD 44 q := by
  let v (i : ℕ) := (0x2b2a292827262524231516051f0a1d0b1e1a021c200700030818221b14190d0612090121040f17110c100e13 >>> (8*i)) % 256
  let f (i : Fin 44) := Fin.ofNat 44 (v i.val)
  let g (i : Fin 44) := Fin.ofNat 44 ((0x2b2a292827262524231108171f1b1d18101a0e120521220f000b040206010d031c1e0a13160c200714190915 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 44) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 21 463 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_45 : ∃ q : Equiv.Perm (Fin 45), ∀ p : Equiv.Perm (Fin 45),
    p⁻¹ = p → numD 45 p < numD 45 q := by
  let v (i : ℕ) := (0x2c2b2a29281c26251f11151605240a1d0b1e1a0227200700030818221714190d0612090121041b0f230c100e13 >>> (8*i)) % 256
  let f (i : Fin 45) := Fin.ofNat 45 (v i.val)
  let g (i : Fin 45) := Fin.ofNat 45 ((0x2c2b2a29281826251f04110817241b1d27061a0e121021220f000b230205010d031c1e0a13160c200714190915 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 45) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 22 485 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_46 : ∃ q : Equiv.Perm (Fin 46), ∀ p : Equiv.Perm (Fin 46),
    p⁻¹ = p → numD 46 p < numD 46 q := by
  let v (i : ℕ) := (0x2d2c2b2a29281c26251f11151605240a1d0b1e1a0227200700030818221714190d0612090121041b0f230c100e13 >>> (8*i)) % 256
  let f (i : Fin 46) := Fin.ofNat 46 (v i.val)
  let g (i : Fin 46) := Fin.ofNat 46 ((0x2d2c2b2a29281826251f04110817241b1d27061a0e121021220f000b230205010d031c1e0a13160c200714190915 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 46) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 22 507 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_47 : ∃ q : Equiv.Perm (Fin 47), ∀ p : Equiv.Perm (Fin 47),
    p⁻¹ = p → numD 47 p < numD 47 q := by
  let v (i : ℕ) := (0x1d2c282313022d1e271f0e170f11191a06291c26221b2e0721002a05242b090d0b1804012508201012160c15140a03 >>> (8*i)) % 256
  let f (i : Fin 47) := Fin.ofNat 47 (v i.val)
  let g (i : Fin 47) := Fin.ofNat 47 ((0x18282d11141d2c261b0a122b1a160825272e1c191f200d230503022a06210722240f040e011009171e130c00290b15 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 47) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 23 530 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_48 : ∃ q : Equiv.Perm (Fin 48), ∀ p : Equiv.Perm (Fin 48),
    p⁻¹ = p → numD 48 p < numD 48 q := by
  let v (i : ℕ) := (0x2f1d2c28230a022d1e271f0e170f11191a06291c26221b2e0721002a13242b090d0b1804012508201012160c15140503 >>> (8*i)) % 256
  let f (i : Fin 48) := Fin.ofNat 48 (v i.val)
  let g (i : Fin 48) := Fin.ofNat 48 ((0x2f18282d11141d2c261b0a122b1a160825272e1c191f200d230503021306210722240f040e2a1009171e010c00290b15 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 48) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 23 553 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_49 : ∃ q : Equiv.Perm (Fin 49), ∀ p : Equiv.Perm (Fin 49),
    p⁻¹ = p → numD 49 p < numD 49 q := by
  let v (i : ℕ) := (0x160c1d1c280f22252d23242e200713301e180b292b2f19100a15270d0617021b03001f1a2a012c082614211109120e0504 >>> (8*i)) % 256
  let f (i : Fin 49) := Fin.ofNat 49 (v i.val)
  let g (i : Fin 49) := Fin.ofNat 49 ((0x211b25280a1c0c1d2c16082926272a06240e202e2d110d1a1f13301707220305192b02152f1e1804092314010010120b0f >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 49) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 23 577 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_50 : ∃ q : Equiv.Perm (Fin 50), ∀ p : Equiv.Perm (Fin 50),
    p⁻¹ = p → numD 50 p < numD 50 q := by
  let v (i : ℕ) := (0x7160c291c240f0b252d23282e13310e301e201d222b2f0a151910270d0617021b03001f1a2a012c08261421110912180504 >>> (8*i)) % 256
  let f (i : Fin 50) := Fin.ofNat 50 (v i.val)
  let g (i : Fin 50) := Fin.ofNat 50 ((0x23211b25280a1c0c2e261608292c271d061f0e201e2d110d180213301907240305172b22152f2a1a04093114010010120b0f >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 50) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 24 601 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_51 : ∃ q : Equiv.Perm (Fin 51), ∀ p : Equiv.Perm (Fin 51),
    p⁻¹ = p → numD 51 p < numD 51 q := by
  let v (i : ℕ) := (0x3207160c291c120f0b252d23282e131a0e301e2019222b2f0a151d10270d0617021b03001f312a012c08261421110924180504 >>> (8*i)) % 256
  let f (i : Fin 51) := Fin.ofNat 51 (v i.val)
  let g (i : Fin 51) := Fin.ofNat 51 ((0x320d211b25280a1c0c2e2616082903271d061f0e20182d11231e0213301907242c05172b22152f2a1a04093114010010120b0f >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 51) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 25 626 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_52 : ∃ q : Equiv.Perm (Fin 52), ∀ p : Equiv.Perm (Fin 52),
    p⁻¹ = p → numD 52 p < numD 52 q := by
  let v (i : ℕ) := (0x1e2f072931322a2b300f212512220a2716140533021a0b00240d03110115132d1c2306101d261b0920182e0c081f04170e19282c >>> (8*i)) % 256
  let f (i : Fin 52) := Fin.ofNat 52 (v i.val)
  let g (i : Fin 52) := Fin.ofNat 52 ((0x202e2f2b320914002c2d3001240e281b1226290b06330f130d1e020a04231622152718102a031a081d250c0731112105191f171c >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 52) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 26 651 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_53 : ∃ q : Equiv.Perm (Fin 53), ∀ p : Equiv.Perm (Fin 53),
    p⁻¹ = p → numD 53 p < numD 53 q := by
  let v (i : ℕ) := (0x724060c10211b2c27233411322e0f1f17301a2a0d2f262d2529200a16330b091422042819011500310e121d1c1e0803182b051302 >>> (8*i)) % 256
  let f (i : Fin 53) := Fin.ofNat 53 (v i.val)
  let g (i : Fin 53) := Fin.ofNat 53 ((0x2a17280c231f271d2d03211b112c1e1c332b132f1a250709082e22100424180e14010a2930260b2031161915063432021205000f0d >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 53) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 26 677 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_54 : ∃ q : Equiv.Perm (Fin 54), ∀ p : Equiv.Perm (Fin 54),
    p⁻¹ = p → numD 54 p < numD 54 q := by
  let v (i : ℕ) := (0x2f1e24082805312533232d221a11202619272b21061b091617041f140b29100a351815300c0e0d0301121d2a34130f00322c1c02072e >>> (8*i)) % 256
  let f (i : Fin 54) := Fin.ofNat 54 (v i.val)
  let g (i : Fin 54) := Fin.ofNat 54 ((0x15092d052f1235002b04230a183124262e332c2a22271b340b03202925141d1e131a080c281707100f1119161f320121301c0e020d06 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 54) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 27 703 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_55 : ∃ q : Equiv.Perm (Fin 55), ∀ p : Equiv.Perm (Fin 55),
    p⁻¹ = p → numD 55 p < numD 55 q := by
  let v (i : ℕ) := (0x292e253615312830032b23130f34271c320016042a33121910020c2605141b0e35242c0822090d0117112d1f1e211d18061a2f200b0a07 >>> (8*i)) % 256
  let f (i : Fin 55) := Fin.ofNat 55 (v i.val)
  let g (i : Fin 55) := Fin.ofNat 55 ((0x3316292126312f04350c142d223630281b34152c1209030b0a082718051f070e2432192b200d1e2a17101c0201111300061a232e1d0f25 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 55) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 27 730 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_56 : ∃ q : Equiv.Perm (Fin 56), ∀ p : Equiv.Perm (Fin 56),
    p⁻¹ = p → numD 56 p < numD 56 q := by
  let v (i : ℕ) := (0x37293421361531283003191f250f2e1e24050004162a33201b10260c143212170e351c2c0822090d0123112d13272b1d1806022f1a0b0a07 >>> (8*i)) % 256
  let f (i : Fin 56) := Fin.ofNat 56 (v i.val)
  let g (i : Fin 56) := Fin.ofNat 56 ((0x37331635211a312f04290c14092236300a1d2b270e1234202c2808151f032d071823321b0b190d1e2a17101c02011113000626242e050f25 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 56) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 28 757 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_57 : ∃ q : Equiv.Perm (Fin 57), ∀ p : Equiv.Perm (Fin 57),
    p⁻¹ = p → numD 57 p < numD 57 q := by
  let v (i : ℕ) := (0x3837293421361531283003191f250f2e1e24050004162a33201b10260c143212170e351c2c0822090d012311132d272b1d1806022f1a0b0a07 >>> (8*i)) % 256
  let f (i : Fin 57) := Fin.ofNat 57 (v i.val)
  let g (i : Fin 57) := Fin.ofNat 57 ((0x3837331635211a312f04290b14092236300a1d2b270e1234202c2808151f032d071823321b0c190d1e2a17101c02011113000626242e050f25 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 57) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 28 785 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_58 : ∃ q : Equiv.Perm (Fin 58), ∀ p : Equiv.Perm (Fin 58),
    p⁻¹ = p → numD 58 p < numD 58 q := by
  let v (i : ℕ) := (0x393837293421361531283003191f250f2e1e24050004162a33201b10260c143212170e351c2c0822090d012311132d272b1d1806022f1a0b0a07 >>> (8*i)) % 256
  let f (i : Fin 58) := Fin.ofNat 58 (v i.val)
  let g (i : Fin 58) := Fin.ofNat 58 ((0x393837331635211a312f04290b14092236300a1d2b270e1234202c2808151f032d071823321b0c190d1e2a17101c02011113000626242e050f25 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 58) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 29 813 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_59 : ∃ q : Equiv.Perm (Fin 59), ∀ p : Equiv.Perm (Fin 59),
    p⁻¹ = p → numD 59 p < numD 59 q := by
  let v (i : ℕ) := (0x3a393837293421361531283003191f250f2e1e24050004162a33201b10260c143212170e351c2c0822090d012311132d272b1d1806022f1a0b0a07 >>> (8*i)) % 256
  let f (i : Fin 59) := Fin.ofNat 59 (v i.val)
  let g (i : Fin 59) := Fin.ofNat 59 ((0x3a393837331635211a312f04290b14092236300a1d2b270e1234202c2808151f032d071823321b0c190d1e2a17101c02011113000626242e050f25 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 59) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 29 842 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_60 : ∃ q : Equiv.Perm (Fin 60), ∀ p : Equiv.Perm (Fin 60),
    p⁻¹ = p → numD 60 p < numD 60 q := by
  let v (i : ℕ) := (0x3b2b393837293421361531283003271f250f2e1e24050004262a33201b10162c143212170e351c0c0822090d012311132d193a1d1806022f1a0b0a07 >>> (8*i)) % 256
  let f (i : Fin 60) := Fin.ofNat 60 (v i.val)
  let g (i : Fin 60) := Fin.ofNat 60 ((0x3b09393837331635211a312f04290b1c3a2236302d232b270e1234202c2808151f030a07181d321b0c190d1e2a17101402011113000626242e050f25 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 60) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 30 871 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_61 : ∃ q : Equiv.Perm (Fin 61), ∀ p : Equiv.Perm (Fin 61),
    p⁻¹ = p → numD 61 p < numD 61 q := by
  let v (i : ℕ) := (0x3c3b2b3938172934213615312830032716250f2e1e24050004262a33201b101f2c0e32113714351c0a0822090d01230c132d193a1d1806022f1a0b1207 >>> (8*i)) % 256
  let f (i : Fin 61) := Fin.ofNat 61 (v i.val)
  let g (i : Fin 61) := Fin.ofNat 61 ((0x3c3b09393818331635211a312f04290b1c3a2236302d232b270e1234201d2808151f030a07372c32170c01191e2a1b100d02141113000626242e050f25 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 61) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 31 901 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_62 : ∃ q : Equiv.Perm (Fin 62), ∀ p : Equiv.Perm (Fin 62),
    p⁻¹ = p → numD 62 p < numD 62 q := by
  let v (i : ℕ) := (0x373c3b2b393817293401361531281d03273225302e1e24050004262a33201b101f2c0e160f3d1435110a0822090d21230c132d193a1a1806022f1c0b1207 >>> (8*i)) % 256
  let f (i : Fin 62) := Fin.ofNat 62 (v i.val)
  let g (i : Fin 62) := Fin.ofNat 62 ((0x183c3b0939383d331635212c312a04290b1c3a2236302d232b270e120f201d282f031f080a07371a32170c01151e191b100d02141113000626242e053425 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 62) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 31 931 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_63 : ∃ q : Equiv.Perm (Fin 63), ∀ p : Equiv.Perm (Fin 63),
    p⁻¹ = p → numD 63 p < numD 63 q := by
  let v (i : ℕ) := (0x53804131a1e03160c143a0217210b3d0a343e093908191c3300311f23100f1d0e3212221126012b2d352a0d2e2707303c2f1b37182036252c28293b152406 >>> (8*i)) % 256
  let f (i : Fin 63) := Fin.ofNat 63 (v i.val)
  let g (i : Fin 63) := Fin.ofNat 63 ((0x2c2f0e03342a3d0b08152d261d240f0d1216061714040511190701221b310923391f270c3a280a323702353b1c1a21201e1336302e2b2910003e3c38331825 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 63) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 32 962 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_64 : ∃ q : Equiv.Perm (Fin 64), ∀ p : Equiv.Perm (Fin 64),
    p⁻¹ = p → numD 64 p < numD 64 q := by
  let v (i : ℕ) := (0x20c380b3f22252a073e142f1e171d1a200f2d3921263a1b3b37232c1f000118270e34122913312e243235300d103d0305091c3c0a0816112b33280619043615 >>> (8*i)) % 256
  let f (i : Fin 64) := Fin.ofNat 64 (v i.val)
  let g (i : Fin 64) := Fin.ofNat 64 ((0x3b36110c27292c3d2601151d0616191434182d2407381b051f2a3917253a2b2f2333310d28300320320900351a1c08122e1e133e3c0b0e0a37040f02103f2122 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 64) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 32 993 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_65 : ∃ q : Equiv.Perm (Fin 65), ∀ p : Equiv.Perm (Fin 65),
    p⁻¹ = p → numD 65 p < numD 65 q := by
  let v (i : ℕ) := (0x1c18080907161734020d28110f0e120539201410031d303d3c3e260106292215250b132c3f273b231b1f2d211a0c400033192f350a372b042e1e2a31362438323a >>> (8*i)) % 256
  let f (i : Fin 65) := Fin.ofNat 65 (v i.val)
  let g (i : Fin 65) := Fin.ofNat 65 ((0x121c2729281a0030020b040d391001052a0e08161d0a0623361b2620031922152f17072b4018140f3f3a3b212e1e32352d343337131f0c3d3e3c2431092c382511 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 65) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 32 1025 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_66 : ∃ q : Equiv.Perm (Fin 66), ∀ p : Equiv.Perm (Fin 66),
    p⁻¹ = p → numD 66 p < numD 66 q := by
  let v (i : ℕ) := (0x411c18080907161734020d28390f27210511201410031b303d3c3e260106293115250b132c3f2d19231d331f121a0c403b0e1e2f350a372b042e002a22362438323a >>> (8*i)) % 256
  let f (i : Fin 66) := Fin.ofNat 66 (v i.val)
  let g (i : Fin 66) := Fin.ofNat 66 ((0x41121c272928110035020b040d391701222a0e081b1d0a062336332620031905322f160f18402b141a3f3a3b212e1e15302d341037131f0c3d3e3c2431092c382507 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 66) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 33 1057 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_67 : ∃ q : Equiv.Perm (Fin 67), ∀ p : Equiv.Perm (Fin 67),
    p⁻¹ = p → numD 67 p < numD 67 q := by
  let v (i : ℕ) := (0x12411c0e0809071f0a2b020d281d0f16290511201410031b303d3c3e260c131a323f250b062c152d19273933232142014035181e2f3b173734042e002a22362438313a >>> (8*i)) % 256
  let f (i : Fin 67) := Fin.ofNat 67 (v i.val)
  let g (i : Fin 67) := Fin.ofNat 67 ((0x144112212729280d0018020b04110a1722012a0e081b1d39063236192620031605152f3b0f35402b231a100c331c2e2442302d343f37251f3a3d3e3c1e31092c381307 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 67) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 34 1090 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_68 : ∃ q : Equiv.Perm (Fin 68), ∀ p : Equiv.Perm (Fin 68),
    p⁻¹ = p → numD 68 p < numD 68 q := by
  let v (i : ℕ) := (0x110c2a3b2c0f31061a12281e24163714262108070b0d1d43092f1f00051704133330203e3d0e36272e010a1c1839192b2232231b29033c15022d4010254134383a3f4235 >>> (8*i)) % 256
  let f (i : Fin 68) := Fin.ofNat 68 (v i.val)
  let g (i : Fin 68) := Fin.ofNat 68 ((0x2c01060902201f0d40031604351d000523123d222a1b0a3f14410f391c3307371113322129382d18103b151726360c34243a43083e1e2e422f192b31303c27250e0b1a28 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 68) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 34 1123 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_69 : ∃ q : Equiv.Perm (Fin 69), ∀ p : Equiv.Perm (Fin 69),
    p⁻¹ = p → numD 69 p < numD 69 q := by
  let v (i : ℕ) := (0x34110c2a3b2c0f31021a12281e24163714262108070b0d1d43092f1f00051704133330203e3d0e36272e010a1c1839192b2232231b29033c15062d4010254144383a3f4235 >>> (8*i)) % 256
  let f (i : Fin 69) := Fin.ofNat 69 (v i.val)
  let g (i : Fin 69) := Fin.ofNat 69 ((0x52c01060902201f0d40031604351d004423123d222a1b0a3f14410f391c3307371113322129382d18103b151726360c34243a43083e1e2e422f192b31300b27250e3c1a28 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 69) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 35 1157 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_70 : ∃ q : Equiv.Perm (Fin 70), ∀ p : Equiv.Perm (Fin 70),
    p⁻¹ = p → numD 70 p < numD 70 q := by
  let v (i : ℕ) := (0x204237150e1c0811243d0709160a1e3503250c2c23001912182f051a271331323c3410141d04280b171b3b2b3f022e1f413e39384330444021293a2d06360f2a0d2201453326 >>> (8*i)) % 256
  let f (i : Fin 70) := Fin.ofNat 70 (v i.val)
  let g (i : Fin 70) := Fin.ofNat 70 ((0x20f1144150e19143c251b0b131243083624012627102c170a321a060c1f2900343d31040d45163721401c2a2f2d1d394222282e3e23074105331e383a3f3b092b2035180330 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 70) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 35 1191 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_71 : ∃ q : Equiv.Perm (Fin 71), ∀ p : Equiv.Perm (Fin 71),
    p⁻¹ = p → numD 71 p < numD 71 q := by
  let v (i : ℕ) := (0x24170d25060e073a21091c0115321b4638160f0310183c0c021234281e0a0b1a14083127204511292305333d4441401913302e37262c002a431f2f352d3f2b2204421d3b363e39 >>> (8*i)) % 256
  let f (i : Fin 71) := Fin.ofNat 71 (v i.val)
  let g (i : Fin 71) := Fin.ofNat 71 ((0x37211a0e05191809011b30033f003613020b2c1c3924150c140a11080f1f2b231243461e073e220d2a043c3827173145353a26162d20323441442f28293d2540421d06332e3b10 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 71) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 36 1226 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_72 : ∃ q : Equiv.Perm (Fin 72), ∀ p : Equiv.Perm (Fin 72),
    p⁻¹ = p → numD 72 p < numD 72 q := by
  let v (i : ℕ) := (0x3a391d32423109303e1c292d143c340e221e0027151b24332b3f3544064526471a2c200c2e041f370b233d2f100228112a18460338010f0d053b21254107401736080a1612431913 >>> (8*i)) % 256
  let f (i : Fin 72) := Fin.ofNat 72 (v i.val)
  let g (i : Fin 72) := Fin.ofNat 72 ((0x28152a2c02430b092e3f1d3a0e47461320072d39304442401c233c262f173d1934290c311e370d252136453e322701160804333b0003181b113810241f0541060a2b0f22141a1235 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 72) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 37 1261 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_73 : ∃ q : Equiv.Perm (Fin 73), ∀ p : Equiv.Perm (Fin 73),
    p⁻¹ = p → numD 73 p < numD 73 q := by
  let v (i : ℕ) := (0x43444023190f46313c3a06372d472a3645412b3f3e1025333d38052739421d1a34120148090b2e2632291f28242c04182f073530081c16020e150c1322003b141721031b0a0d201e11 >>> (8*i)) % 256
  let f (i : Fin 73) := Fin.ofNat 73 (v i.val)
  let g (i : Fin 73) := Fin.ofNat 73 ((0x253b423847482b3746353430400a3f2c2f3d3916283120411518223c1b363a1f1d2d21321c450c07021e012a130529441908120f090d2700334310030e23042414173e2e1a0611260b >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 73) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 37 1297 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_74 : ∃ q : Equiv.Perm (Fin 74), ∀ p : Equiv.Perm (Fin 74),
    p⁻¹ = p → numD 74 p < numD 74 q := by
  let v (i : ℕ) := (0x362b19292a1d3d343122464021381c10323911482e4335333c2f3e1e25134144232c2d0630270c283b184916140f47240d1720081b1f03450900123f040e07264205150b0a023a01371a >>> (8*i)) % 256
  let f (i : Fin 74) := Fin.ofNat 74 (v i.val)
  let g (i : Fin 74) := Fin.ofNat 74 ((0x1f361b3f122a34092b3e0e2f43312103383c01493342323941253035272848454622240a2d1a29403d17142e443b15004720181e071d2c0f373a1c0c1923060511160b26080d13040210 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 74) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 38 1333 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_75 : ∃ q : Equiv.Perm (Fin 75), ∀ p : Equiv.Perm (Fin 75),
    p⁻¹ = p → numD 75 p < numD 75 q := by
  let v (i : ℕ) := (0x1d33414a1e3118211410092822234036380b163f2e302f3a2646472748423b4332252a451c193c492b17341a070224293e0d1f12152d3d1139010637350e00202c1b051304030c0a44080f >>> (8*i)) % 256
  let f (i : Fin 75) := Fin.ofNat 75 (v i.val)
  let g (i : Fin 75) := Fin.ofNat 75 ((0x47232e303127022b2d483c371a14242c33123a0f3b0e20492a45353436150a22281b3f2f32291c3d3e430b18464a26091f25442138164207171341000d1904390340011e100806051d110c >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 75) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 38 1370 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_76 : ∃ q : Equiv.Perm (Fin 76), ∀ p : Equiv.Perm (Fin 76),
    p⁻¹ = p → numD 76 p < numD 76 q := by
  let v (i : ℕ) := (0x42283b1500272d4a0d0a363f351f3432222c21430c1329462649031748332524232e301d413a161a451c012b4b11472a123e3837443c0f180539090e4031102f0807043d0220060b141b1e19 >>> (8*i)) % 256
  let f (i : Fin 76) := Fin.ofNat 76 (v i.val)
  let g (i : Fin 76) := Fin.ofNat 76 ((0x1f44322f1d342317384b270f401a08164926121918413f3d2e3c0e290c2a453a201c354a46332d2c2b3b39063e0128220224001430254803361b1e0d151043370442110b0a05130931072147 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 76) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 39 1407 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_77 : ∃ q : Equiv.Perm (Fin 77), ∀ p : Equiv.Perm (Fin 77),
    p⁻¹ = p → numD 77 p < numD 77 q := by
  let v (i : ℕ) := (0x2d191d2e48474b012c490b05002730463307082b04060e411302380911102f1f1c22211223171e3d162937442025264c0f3a3c45182839404a14033135360c1b2a4324150d0a1a3f42323b3e34 >>> (8*i)) % 256
  let f (i : Fin 77) := Fin.ofNat 77 (v i.val)
  let g (i : Fin 77) := Fin.ofNat 77 ((0x1d46144348473d19210b0435150501251a021b1632220f10003c03113e2e494c44390c23173f1e1f0a282b2a202d264a2c0d064b18272409133429302f1c36080e4207313a3b37413812334540 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 77) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 39 1445 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_78 : ∃ q : Equiv.Perm (Fin 78), ∀ p : Equiv.Perm (Fin 78),
    p⁻¹ = p → numD 78 p < numD 78 q := by
  let v (i : ℕ) := (0x4d2d191d2e48474b012c490b05002730463307082b04060e411302380911102f1f1c22211223171e3d162937442025264c0f3a3c45182839404a14033135360c1b2a4324150d0a1a3f42323b3e34 >>> (8*i)) % 256
  let f (i : Fin 78) := Fin.ofNat 78 (v i.val)
  let g (i : Fin 78) := Fin.ofNat 78 ((0x4d1d46144348473d19210b0435150501251a021b1632220f10003c03113e2e494c44390c23173f1e1f0a282b2a202d264a2c0d064b18272409133429302f1c36080e4207313a3b37413812334540 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 78) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 40 1483 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_79 : ∃ q : Equiv.Perm (Fin 79), ∀ p : Equiv.Perm (Fin 79),
    p⁻¹ = p → numD 79 p < numD 79 q := by
  let v (i : ℕ) := (0x4e4d2d191d2e48474b012c490b05002730463307082b04060e411302350911102f1f1c22211223171e3d162937442025264c0f3a3c45182839404a14033138360c1b2a4324150d0a1a3f42323b3e34 >>> (8*i)) % 256
  let f (i : Fin 79) := Fin.ofNat 79 (v i.val)
  let g (i : Fin 79) := Fin.ofNat 79 ((0x4e4d1d46144348473d19210b0435150501251a021b1610220f32003c03113e2e494c44390c23173f1e1f0a282b2a202d264a2c0d064b18272409133429302f1c36080e4207313a3b37413812334540 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 79) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 41 1522 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_80 : ∃ q : Equiv.Perm (Fin 80), ∀ p : Equiv.Perm (Fin 80),
    p⁻¹ = p → numD 80 p < numD 80 q := by
  let v (i : ℕ) := (0x42280323044433120b383c244f474e2a2e402f362b1f434a20483e3b4c273d494500373a34301c1e101d160d151b19222146111341173f264d29140f0918254b013908320e1a0a2c07350c2d05060231 >>> (8*i)) % 256
  let f (i : Fin 80) := Fin.ofNat 80 (v i.val)
  let g (i : Fin 80) := Fin.ofNat 80 ((0x4341173310383036421e2f4a394f1b3e19353145342c0e462d3c062b490c002a3d3f04083b40164e321811444c201f373a282629220a21121a2523151c481d27140b24054709130d0702034b4d010f2e >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 80) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 41 1561 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_81 : ∃ q : Equiv.Perm (Fin 81), ∀ p : Equiv.Perm (Fin 81),
    p⁻¹ = p → numD 81 p < numD 81 q := by
  let v (i : ℕ) := (0x5042280323044433120b383c244f47022a2e402f362b1f434a20483e3b4c273d494500373a34301c1e101d160d4e1b19222146111341173f264d29140f0918254b013908320e1a0a2c07350c2d05061531 >>> (8*i)) % 256
  let f (i : Fin 81) := Fin.ofNat 81 (v i.val)
  let g (i : Fin 81) := Fin.ofNat 81 ((0x504323173310383036421e2f4a394f1b3e19353145342c0e462d3c062b490c002a3d3f04083b40164e321811444c201f373a282629220a21121a2501151c481d27140b24054709130d0702034b4d410f2e >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 81) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 41 1601 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_82 : ∃ q : Equiv.Perm (Fin 82), ∀ p : Equiv.Perm (Fin 82),
    p⁻¹ = p → numD 82 p < numD 82 q := by
  let v (i : ℕ) := (0x1147063d333e2e4e513a4f324d003f433c3414192c0201081709301a2f442940130a354c2b0d0f31072d411f201037364a0527221204260c3b16391e033828490b1d15501b21462a182542481c0e2423454b >>> (8*i)) % 256
  let f (i : Fin 82) := Fin.ofNat 82 (v i.val)
  let g (i : Fin 82) := Fin.ofNat 82 ((0x490e474a452e00211206500b013442072732434c4e411948171423222f404d462a37354b283d2d0a33131f1b0803021e0c25261610050d363e0939180f3f311d51242b042c1a1130383a294f201c153c3b44 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 82) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 42 1641 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_83 : ∃ q : Equiv.Perm (Fin 83), ∀ p : Equiv.Perm (Fin 83),
    p⁻¹ = p → numD 83 p < numD 83 q := by
  let v (i : ℕ) := (0x502e4322391b1805010e04363e2a0f023d002f1e3a2c20280b0d1a070c160815211f4d45091c0337270a23254612381332352d3c44291430485211494a4e2426313440514f331d424b4c2b1917063b3f474110 >>> (8*i)) % 256
  let f (i : Fin 83) := Fin.ofNat 83 (v i.val)
  let g (i : Fin 83) := Fin.ofNat 83 ((0x190f520e1530090a16171a02262f1e500b01100346421f043e4e242b4721110d22121b4051203d08451d3b2a132714284f323c313f0c2d4d38074c0635331c23251800444939363a292e3437054b482c434a41 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 83) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 43 1682 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_84 : ∃ q : Equiv.Perm (Fin 84), ∀ p : Equiv.Perm (Fin 84),
    p⁻¹ = p → numD 84 p < numD 84 q := by
  let v (i : ℕ) := (0x4e4a43424c314804003e462d3f3d3b404b3019012e1b093906493c241a2026382932500e074d0d3651162f084f12274435532321371e470f452b0a280311140c022a17251c0b1f4115103a3418332252131d052c >>> (8*i)) % 256
  let f (i : Fin 84) := Fin.ofNat 84 (v i.val)
  let g (i : Fin 84) := Fin.ofNat 84 ((0x22042b3127532e4f43523a4d1d491b2451500c44474a463945093c341f2c230806324e42293f48001a12331825351038210520360d1e020f3e374107112a0b150326160a1c302d140e193d282f3b014c1713404b >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 84) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 44 1723 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_85 : ∃ q : Equiv.Perm (Fin 85), ∀ p : Equiv.Perm (Fin 85),
    p⁻¹ = p → numD 85 p < numD 85 q := by
  let v (i : ℕ) := (0x493703454b0c404d174843532a3b253a460e4a362631514e3221092c2938422f27543c1552183e20013f08055007220f142b2d304f1b1a04161d193533470b39442e1f283d130d4124341110234c021e0a1c120006 >>> (8*i)) % 256
  let f (i : Fin 85) := Fin.ofNat 85 (v i.val)
  let g (i : Fin 85) := Fin.ofNat 85 ((0x3349303e28203d4d075042544b174451144a360d4e2b2e1032474515375341190b183c3f2135132239234838113440460c08263b2d12051b031f1e1a2f4c1c31240f020a0925430e4f16043a2a2700291d52062c01 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 85) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 44 1765 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_86 : ∃ q : Equiv.Perm (Fin 86), ∀ p : Equiv.Perm (Fin 86),
    p⁻¹ = p → numD 86 p < numD 86 q := by
  let v (i : ℕ) := (0x13092716254905403e12150a01420610070b351b3618084e1c3c000e2a1e431a26142d021f531120370d50322b17224c54033b55411945510c2e3433393f3d290f4431521d38242c48464f473a0421284d4b2f304a23 >>> (8*i)) % 256
  let f (i : Fin 86) := Fin.ofNat 86 (v i.val)
  let g (i : Fin 86) := Fin.ofNat 86 ((0x222530121e2b0b3e05260401500d0a0c1f143748214e184d173c230919102d41431b1a2a1302031c330e293916065335510f0027072e3138113d4236204028524b34554c2f46153a2c1d444a543f45474f082432493b >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 86) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 44 1807 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_87 : ∃ q : Equiv.Perm (Fin 87), ∀ p : Equiv.Perm (Fin 87),
    p⁻¹ = p → numD 87 p < numD 87 q := by
  let v (i : ℕ) := (0x4519403b203506410a540f42000e2f4c2111051507174a4f3c1f09011803141d1b2d2b10373d363e29232756240b1c1330222504124d384351482e162c021e4947524453263246332a4e55310d503f281a0c3a39084b34 >>> (8*i)) % 256
  let f (i : Fin 87) := Fin.ofNat 87 (v i.val)
  let g (i : Fin 87) := Fin.ofNat 87 ((0x2b0c4d13151e093f0d21470140171d161056141f4b4f54082f313e53040320323051000f110b26481c351a340e2e072c12242a2d2546523d1837283606553a411b4338272245334c490a05294e3c024250442339193b4a >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 87) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 45 1850 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_88 : ∃ q : Equiv.Perm (Fin 88), ∀ p : Equiv.Perm (Fin 88),
    p⁻¹ = p → numD 88 p < numD 88 q := by
  let v (i : ℕ) := (0x4b281740370e42490c3c2e50533d4c4546040d3e20472d345126084d3a4a1319441b0506243618320b00150a1d39561f112b4e1c2731231403483b0233553857072f4325353f10212909412c4f1a22120f2a1601301e5452 >>> (8*i)) % 256
  let f (i : Fin 88) := Fin.ofNat 88 (v i.val)
  let g (i : Fin 88) := Fin.ofNat 88 ((0x18291a014b003f4c0b253c49573a501e4247483715510d5412444a4e1d3b2a19533213401b302203164d410c26060f56233e14332109104328022b24360a383155052d20390827110752454f2f2c0e3d173435461f1c042e >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 88) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 46 1893 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_89 : ∃ q : Equiv.Perm (Fin 89), ∀ p : Equiv.Perm (Fin 89),
    p⁻¹ = p → numD 89 p < numD 89 q := by
  let v (i : ℕ) := (0x15384e40224c434132571f5536503f24465331451b1254371d2a4d1a2e4239041952280c4b4a443408333b2d09212f470f023a3e06260158111451351e48302c231c20180d3c003d0a104f0e29162707130b250517032b5649 >>> (8*i)) % 256
  let f (i : Fin 89) := Fin.ofNat 89 (v i.val)
  let g (i : Fin 89) := Fin.ofNat 89 ((0x214f014d4247371e4b0e563e533433001b29484532523b51554a2511132e263a57414c1d312f50461a2a3c2d19023f0c360a23064918542b164e1c4017443d3815040b581f0843200f280d143507102c300924053903272212 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 89) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 46 1937 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_90 : ∃ q : Equiv.Perm (Fin 90), ∀ p : Equiv.Perm (Fin 90),
    p⁻¹ = p → numD 90 p < numD 90 q := by
  let v (i : ℕ) := (0x3d45240a4a411e4e3b4f48563a031b49461117431c3820584b4051020544325339221d29150742212e2c3130552d3e4d2b10003f1a5225044c1326333734360d2a5914164709062819570b0e3c540c0f232f1201355008271f18 >>> (8*i)) % 256
  let f (i : Fin 90) := Fin.ofNat 90 (v i.val)
  let g (i : Fin 90) := Fin.ofNat 90 ((0x1842104e2d0c3a243f0450522a2141554a4f1549583c46335440262b590d514d39441d1b051c1e3b2f2e08312c3029193612021f235709383243015337454b25110047163517200748280a0e1a0b0f56140334133d224c3e0627 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 90) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 47 1981 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_91 : ∃ q : Equiv.Perm (Fin 91), ∀ p : Equiv.Perm (Fin 91),
    p⁻¹ = p → numD 91 p < numD 91 q := by
  let v (i : ℕ) := (0x404e1947513d090f482b58343f4b421f27222c504f451557594c1b4a5549110302443b0e2132371e3c43060d413056522639465a3e4d0c230017103833202e2a1d28293a2d5314133524310a1204162f5425180b361c08071a0105 >>> (8*i)) % 256
  let f (i : Fin 91) := Fin.ofNat 91 (v i.val)
  let g (i : Fin 91) := Fin.ofNat 91 ((0x274250432c3e0a152b5647465925414d3f3d5257284539314c2e5a4e2655323817291f3406124f1e35102d0b1c1648511b18194a2a09112349361d4b331a0540025808210c4414130e3c2053372f24070f54040330000d3b3a0122 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 91) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 48 2026 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_92 : ∃ q : Equiv.Perm (Fin 92), ∀ p : Equiv.Perm (Fin 92),
    p⁻¹ = p → numD 92 p < numD 92 q := by
  let v (i : ℕ) := (0x42154422053e3c1d01391f553359314353274c4a17412045184740462857211c513f1a4d4b5038482d075a373a523511302b2f49581b293b2a5b08232434560013264f162c140e2e0a0b4e190c321e0d041009033d02120f36065425 >>> (8*i)) % 256
  let f (i : Fin 92) := Fin.ofNat 92 (v i.val)
  let g (i : Fin 92) := Fin.ofNat 92 ((0x22314e273e1d50014b2e3b361911384937482834424044594c5b46413a560755242f523530032d1e4f0e4d2b291433172a23253f4a1a001f20583d45510d543c2639104347185a161b052c0a04150c0f121309213202570b0806531c >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 92) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 49 2071 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_93 : ∃ q : Equiv.Perm (Fin 93), ∀ p : Equiv.Perm (Fin 93),
    p⁻¹ = p → numD 93 p < numD 93 q := by
  let v (i : ℕ) := (0x4441302321180f1052132c0726162912344a060017080d382e0409492722311402111f1d1a2f2a430c511b153e332b480e0346203956503258243b19454f3a355942365b573755541e010a1c4d3d2d28404e474c5c3c3f5a2505534b0b >>> (8*i)) % 256
  let f (i : Fin 93) := Fin.ofNat 93 (v i.val)
  let g (i : Fin 93) := Fin.ofNat 93 ((0x819051c2418271615025433261f0b1009014b412d0a2a205c351b5b0c06300f07221e2845171a1d4c2f253e5a37440e522e364e0d40500423593f58293a14391132382157484f313d534d3b55562c463400124247514a03432b3c1349 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 93) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 49 2117 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_94 : ∃ q : Equiv.Perm (Fin 94), ∀ p : Equiv.Perm (Fin 94),
    p⁻¹ = p → numD 94 p < numD 94 q := by
  let v (i : ℕ) := (0x194726315c1e382f232b0d5d5b1306422a0e1b11092d15042e10173a3d0c00033f250a214805073340432941221218163c141d1c014458240f4c354f302c0b46363e270232372852535a504b571f4a49393b4e565134551a0845544d5920 >>> (8*i)) % 256
  let f (i : Fin 94) := Fin.ofNat 94 (v i.val)
  let g (i : Fin 94) := Fin.ofNat 94 ((0x525951140127110a070315160913220b0224120f0e395c1e0428344e32353d1c412d0c420d57181d230836195a2156454820544d33171b5b3c2655313a0010582b2a4b065d2f432e472c50304a44254c53401f3b4905374f38463e1a293f >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 94) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 49 2163 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_95 : ∃ q : Equiv.Perm (Fin 95), ∀ p : Equiv.Perm (Fin 95),
    p⁻¹ = p → numD 95 p < numD 95 q := by
  let v (i : ℕ) := (0x5e194726315c1e382f232b0d5d5b1306422a0e1b11092d15042e10173a3d0c00033f250a214805073340432941221218163c141d1c014458240f4c354f302c0b46363e270232372852535a504b571f4a49393b4e565134551a0845544d5920 >>> (8*i)) % 256
  let f (i : Fin 95) := Fin.ofNat 95 (v i.val)
  let g (i : Fin 95) := Fin.ofNat 95 ((0x5e525951140127110a070315160913220b0224120f0e395c1e0428344e32353d1c412d0c420d57181d230836195a2156454820544d33171b5b3c2655313a0010582b2a4b065d2f432e472c50304a44254c53401f3b4905374f38463e1a293f >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 95) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 50 2210 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_96 : ∃ q : Equiv.Perm (Fin 96), ∀ p : Equiv.Perm (Fin 96),
    p⁻¹ = p → numD 96 p < numD 96 q := by
  let v (i : ℕ) := (0x19321812293821470d0e0b092c512a030a001531040530141b22430c355a501f08462b5202115441572817103e233a164d4c0655491c5f13373b58015c261d1e45482e562442393d59203c4f534a445b405e254e344b2d3f0f361a27075d2f33 >>> (8*i)) % 256
  let f (i : Fin 96) := Fin.ofNat 96 (v i.val)
  let g (i : Fin 96) := Fin.ofNat 96 ((0x290e022310421725371c2c39133c5241140c2f2e0a122b1e583e1f11451a380f083318152631195a2706430b005e4c49011d09533d515b3604220d1b324659164020212a47055f5d35304d48285c3a3407565744554f543f032d4a4b503b244e >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 96) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 51 2257 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_97 : ∃ q : Equiv.Perm (Fin 97), ∀ p : Equiv.Perm (Fin 97),
    p⁻¹ = p → numD 97 p < numD 97 q := by
  let v (i : ℕ) := (0x1b4026200f28043d2e21372c3f4a13062f32384d3e36300927191d24124e035c0e15051108292a341018570b560a1c0c170d16315f47021e5e3c41012d423b49455d0735251f2b3948432223331a1444534c4b59604f5b5254503a5a4655580051 >>> (8*i)) % 256
  let f (i : Fin 97) := Fin.ofNat 97 (v i.val)
  let g (i : Fin 97) := Fin.ofNat 97 ((0xc2c281f410a050d0236340308100900070b434d0f0e5321182b0420111723265f544c59272206194e564b1d39144f2d4a505824551a3a3b5b485e1c451516575d1b29463260134737302e3f1252443d385c402f313533493c1e513e5a422a2501 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 97) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 51 2305 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_98 : ∃ q : Equiv.Perm (Fin 98), ∀ p : Equiv.Perm (Fin 98),
    p⁻¹ = p → numD 98 p < numD 98 q := by
  let v (i : ℕ) := (0x30f0229074c202236435c1c4a1e1500245d35060b315f1901283a100825170d16580a2b4e14441f4127180e50342e553d3b042a2637113e0c395940054f122f4d57473f52565b5e45494b381a211d4632333060425354611b2d3c2c094813515a23 >>> (8*i)) % 256
  let f (i : Fin 98) := Fin.ofNat 98 (v i.val)
  let g (i : Fin 98) := Fin.ofNat 98 ((0xa0e4b1a50571b012740201c320b0c1d0235243d215c175518041f12193b580d39261e2a3107304728162c594f3410114c0f223308063e2e5e48382d4451005a145b3a54135609154a374341533c03232b46603642294d3f05455d4e252f615f4952 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 98) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 52 2353 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_99 : ∃ q : Equiv.Perm (Fin 99), ∀ p : Equiv.Perm (Fin 99),
    p⁻¹ = p → numD 99 p < numD 99 q := by
  let v (i : ℕ) := (0x1f5b120703382b601e150c5c1b3652623461251458011611465f40322c5d493f1047092f2e24293b3c2d08430e205e334e563e3726410d221a28310459515430063d35554227501319574d23175a3a1d450b023948440a18534c4b0f1c21054f4a2a >>> (8*i)) % 256
  let f (i : Fin 99) := Fin.ofNat 99 (v i.val)
  let g (i : Fin 99) := Fin.ofNat 99 ((0x52505a483344566014254d18301e230953241b023117080701430d4049110c361d2c47422f20393a130e5c2e541f51324627223e3d38455b003b281c2d4f3c162a0434615912055529190a154b584e1a5f4a4106352b57100b3f375e2103265d0f4c62 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 99) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 52 2402 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_100 : ∃ q : Equiv.Perm (Fin 100), ∀ p : Equiv.Perm (Fin 100),
    p⁻¹ = p → numD 100 p < numD 100 q := by
  let v (i : ℕ) := (0x310d04415251180c1a3f454b0e493a354d6023083b213342104c5e0b553e61405a2a5637242d533d47382c2f571e4f27592e1b2b5f46265c3663293c4a58441d5439091605201c0613222512435b480f28014e15623432141f0a1750005d023019110307 >>> (8*i)) % 256
  let f (i : Fin 100) := Fin.ofNat 100 (v i.val)
  let g (i : Fin 100) := Fin.ofNat 100 ((0x2a0f45522f49062c16433326374147233d5f5e083511534a582756153b2e5925174c60445a463c284f55223a402b540e4d0d630438323e3930422913342d193f511a4e1e0b36241d315b035d0920100c1b18024b1457625c480a2150001c1f6101051207 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 100) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 53 2451 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_101 : ∃ q : Equiv.Perm (Fin 101), ∀ p : Equiv.Perm (Fin 101),
    p⁻¹ = p → numD 101 p < numD 101 q := by
  let v (i : ℕ) := (0x2c14295915571d0d21324011134b1f17091b204618052206553a4e4a022a2735103b34264901482f51122b24361c5e0b63283c4d194c44165c413762313e045d5438001a230c081e3f3039424f64600f0e2e335a53030a43252d565007475b3d61585f4552 >>> (8*i)) % 256
  let f (i : Fin 101) := Fin.ofNat 101 (v i.val)
  let g (i : Fin 101) := Fin.ofNat 101 ((0x17342904160236252c061161035f0a4c2410003c09184a312f5749403e0751012e0d192b5a1c270532434b1a232a384542125b281b3d130b643a47623346410c39204e5c52561d5e3753213050552d6063583b594415145d1f350e541e084d4f260f483f22 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 101) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 53 2501 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_102 : ∃ q : Equiv.Perm (Fin 102), ∀ p : Equiv.Perm (Fin 102),
    p⁻¹ = p → numD 102 p < numD 102 q := by
  let v (i : ℕ) := (0x5e3848594d514b3f09505642615f201d23582941454933545b4c0662300a28630f473943260b37360835570425220332123405442c243c100d3d520e4f4a3a652b022a212e14193b1f1a01645c2f17185a13401e161507463e1c2d1100315d5327601b554e0c >>> (8*i)) % 256
  let f (i : Fin 102) := Fin.ofNat 102 (v i.val)
  let g (i : Fin 102) := Fin.ofNat 102 ((0x261a464a5904586507194d1562543b5b024e062b605c2901614c5f285063440e5132425a52135e0d2c2f1e2743643f3e3c344f36084918210b312523534705413930553822571d12560c031c1f161711102014350a2e452a2d0040485d3d0f4b333a37241b09 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 102) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 54 2551 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_103 : ∃ q : Equiv.Perm (Fin 103), ∀ p : Equiv.Perm (Fin 103),
    p⁻¹ = p → numD 103 p < numD 103 q := by
  let v (i : ℕ) := (0x5403304f65255248515b5d413c4b1d554a595356271b2f5e503764314e291361325f3f1e152d33144736210e3e1063620c385c572444203d04262b4523125a1700582e661605600b07020846114243091a494c0134060f1f4d3b191c350d183a2c220a2a284039 >>> (8*i)) % 256
  let f (i : Fin 103) := Fin.ofNat 103 (v i.val)
  let g (i : Fin 103) := Fin.ofNat 103 ((0x23624c38374720454f5c345d2855253353576654605e4e634a0e145956155f3e1b2b3118195b01443a2f5a0d0700354d3d0a1240464b64502441062c034902522d61322a053c300f43580b51160c082722423f48291a39103b09361f04171c1e11212e651d1326 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 103) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 54 2602 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_104 : ∃ q : Equiv.Perm (Fin 104), ∀ p : Equiv.Perm (Fin 104),
    p⁻¹ = p → numD 104 p < numD 104 q := by
  let v (i : ℕ) := (0x3d4c0a4f59533f6547432907195d625a0b56425e414d5f09510460520049374a61354e50063c220e2c5548672057393a18633e0f36401a175401280c302316326446275c1121101c583b442b4b2a33130526151b252412311f2f661d344503082e0d025b38142d1e >>> (8*i)) % 256
  let f (i : Fin 104) := Fin.ofNat 104 (v i.val)
  let g (i : Fin 104) := Fin.ofNat 104 ((0x3c0d60273659474d51545a240458631f3a563e2f624c4f44644552661b484a3d5f260a1d5e555332613567421e3839034933460b1928102b0e07013f1c1a5d2d251613122a41223b0f000c2014315b3730291502181123213440062c576550085c43174e09052e4b >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 104) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 55 2653 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_105 : ∃ q : Equiv.Perm (Fin 105), ∀ p : Equiv.Perm (Fin 105),
    p⁻¹ = p → numD 105 p < numD 105 q := by
  let v (i : ℕ) := (0x3110135e0e045f3f6822331a24346311672d3025074a140c23211828463d1d014f2f32351b1c650d1516052a0f0b030a365909404c1f122b202c5006006452513a4939481e5a57373b38173e195d45443c5502424308264e562e53275b54614d586041474b5c622966 >>> (8*i)) % 256
  let f (i : Fin 105) := Fin.ofNat 105 (v i.val)
  let g (i : Fin 105) := Fin.ofNat 105 ((0x605800422b5a020a0762651b030c2337082210170b0e2a292e4811093404532725054c1a1914150635611d4b182028261f2138455b5e466856470f572f313d014d0d12555c505f4f3033244a43445d1c4e1e3f4052663259673c6441513b393613542d3e633a16492c >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 105) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 55 2705 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_106 : ∃ q : Equiv.Perm (Fin 106), ∀ p : Equiv.Perm (Fin 106),
    p⁻¹ = p → numD 106 p < numD 106 q := by
  let v (i : ℕ) := (0x29680f1b130d251f16123603534366081c4c31202301090c061a0b3b2d042f1844585b2627482e4d3721175f0a304b1e3d54552442071964462a4022151100282b3a501059450e566365613e5a2c1435494f5d6205025c51324e67603433384152691d4757393c3f4a5e >>> (8*i)) % 256
  let f (i : Fin 106) := Fin.ofNat 106 (v i.val)
  let g (i : Fin 106) := Fin.ofNat 106 ((0x8680f5b203221161f0e3e001713471d2548052237385d091227181042583b011944063124495c350a2f021e39034e28040b415f1a0d0c11573c4b434d1c2930692a45466336552e4056623a07596650334a3f612d1b65602c26672364524f3d535a3451154c5e14542b >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 106) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 56 2757 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_107 : ∃ q : Equiv.Perm (Fin 107), ∀ p : Equiv.Perm (Fin 107),
    p⁻¹ = p → numD 107 p < numD 107 q := by
  let v (i : ℕ) := (0x1a5c344212300b000d1544662520380a361e2c0f53285d48091f4f0e073c1769401c03213f310c1d2d06082e1359643e1b144e49222324012f335437503d0502673a041910273b35614b6a68525b474341325751115f5a29162b4618554c65394a58262a626056454d5e63 >>> (8*i)) % 256
  let f (i : Fin 107) := Fin.ofNat 107 (v i.val)
  let g (i : Fin 107) := Fin.ofNat 107 ((0x204b1f2a5f0c3c00062205150154691d143d0918040e30561e172e5038020d210a37531c1003601b671a4a463b2d4d24290b5c2f5a236831194565323f42581107135525085e343536475d515943493a6a270f4c1261393e661626574f6244645b52404e412c28482b3363 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 107) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 57 2810 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_108 : ∃ q : Equiv.Perm (Fin 108), ∀ p : Equiv.Perm (Fin 108),
    p⁻¹ = p → numD 108 p < numD 108 q := by
  let v (i : ℕ) := (0x23c345c31060d15161419580a1a031f3566015a114e27291c5549000c0b3b4610180f130409422c05683640206a4753321e2521642448505f1d3756454c2f3d282238525b3e2a675423435d303f4b6b602e6207413a392617122b1b692d57334d650e4a595e084451634f61 >>> (8*i)) % 256
  let f (i : Fin 108) := Fin.ofNat 108 (v i.val)
  let g (i : Fin 108) := Fin.ofNat 108 ((0x1c3e0f42245a0a370219001b33062068275807600d3052233c28033401560b2e1d0851353d4c2f04214517401e262c6a4d16152931415b690c3b671f2d1a0e441125542b55143936222a383f5c3a3253105e614a136364624812574b4909654f4e5f4605186643475d6b5950 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 108) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 57 2863 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_109 : ∃ q : Equiv.Perm (Fin 109), ∀ p : Equiv.Perm (Fin 109),
    p⁻¹ = p → numD 109 p < numD 109 q := by
  let v (i : ℕ) := (0x601f5218101a3b0a0b1b091127200800242907512d5f0f4302331604010d2e2f6c2231282c6b3423062a371461531e4b5e12420c644025193267213e4c4a5a4f415b46150e056a445c6966504526385703562b47654863491368581d173f6254305d3a1c593d3c39554e364d35 >>> (8*i)) % 256
  let f (i : Fin 109) := Fin.ofNat 109 (v i.val)
  let g (i : Fin 109) := Fin.ofNat 109 ((0x4c4726231333221838160e406c573c0b242b2e08121d1b040d3f6a59212d0301303d2f1517192a2025553a2c370f310706660a051e4202004653344a0c4d4e58481a435b49601f365c454b325f6b3e11096367356910522941143b616856284f396465625e5a4427511c54505d >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 109) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 58 2917 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_110 : ∃ q : Equiv.Perm (Fin 110), ∀ p : Equiv.Perm (Fin 110),
    p⁻¹ = p → numD 110 p < numD 110 q := by
  let v (i : ℕ) := (0x5a4a51293a452e0225551b604044035d536b273c481126085e594d5b3063654121582d664236564b2864570a311e3d506c1612372a4c1a3b2069616838674362335424221f4e050b4f6a0413015c1535521034470d3f2c3e1817065f461d6d0f491c070c002b0e3239230919142f >>> (8*i)) % 256
  let f (i : Fin 110) := Fin.ofNat 110 (v i.val)
  let g (i : Fin 110) := Fin.ofNat 110 ((0xf3d5c243432304a4f44502e336212555e20526d544c4347642c5d1d6b3e25285338466c0d591a1168602f494e6118163f5a366905313a481e1b2d06415100674b1708396a455b57652b042a4d352940100c63370215143c1f01223b581c0e07190a264203560b1327235f662109 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 110) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 59 2971 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_111 : ∃ q : Equiv.Perm (Fin 111), ∀ p : Equiv.Perm (Fin 111),
    p⁻¹ = p → numD 111 p < numD 111 q := by
  let v (i : ℕ) := (0x1b3b3e266404056658682d391562376120525d54595357356e5c4b3125564d67486d6a2f6b0d24505f4969632265120e334e321416465b2860364a4c431c3411415a1a556c442e471d0a230642031918083d13104f4009210051013a30275e2b3f2a38073c020c0f1f45170b1e2c29 >>> (8*i)) % 256
  let f (i : Fin 111) := Fin.ofNat 111 (v i.val)
  let g (i : Fin 111) := Fin.ofNat 111 ((0x564d2a4a4c44654f67416a43615f3646105c55382d5a6658512b5b595d15471a3d50335434454e2739052932222e190e6c1d0a6d13630c603557303e3c53124b2864010f0d0037116b52482442175e060226316e2c201f043a623b1c402f1b073f49080325181e0b23686921091416 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 111) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 59 3026 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_112 : ∃ q : Equiv.Perm (Fin 112), ∀ p : Equiv.Perm (Fin 112),
    p⁻¹ = p → numD 112 p < numD 112 q := by
  let v (i : ℕ) := (0x3411562f196303541f374a3e65453b0d6e436c22675362696b384b585f3631444833052d1757350926234e5552503f1e3d2c182b322e495e2446601521594d6d514c0c5c0f40473c422a144139294f020e66002812270b203a2513685b080130061d6a645a0a07611b6f1c04101a5d16 >>> (8*i)) % 256
  let f (i : Fin 112) := Fin.ofNat 112 (v i.val)
  let g (i : Fin 112) := Fin.ofNat 112 ((0x65f305d570d58145b1e630c6a5908355338012c130b32544a6d44685a432f422145312e5565394f293662505e27242a41643f28611723566652496f4e3b51106c3a4c3e3c26221c1a471637465c331867400e0507026b3d4b003425151b6e032b1f602d190a4812090f4d046920111d >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 112) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 61 3081 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_113 : ∃ q : Equiv.Perm (Fin 113), ∀ p : Equiv.Perm (Fin 113),
    p⁻¹ = p → numD 113 p < numD 113 q := by
  let v (i : ℕ) := (0x67234d5b6e643b534b696f454c37542f0070666c026a514e6852615d135f3c4f5c6b29425639311e3a2e1a0e50386d3f25060357462841552d3e015e4a33120a1c1f4314486220351b4916073d08601115440d2c0b3621274010184709040f632a19240c2b26051722651d58593032345a >>> (8*i)) % 256
  let f (i : Fin 113) := Fin.ofNat 113 (v i.val)
  let g (i : Fin 113) := Fin.ofNat 113 ((0x5f666c425d4f5b6758705e076b112b5622533555506d0004053d4c396269575a4451596e646834272c153c651f2e4d3a18413724526a484b43631b290133024a036147381d0c104e3b190b400e6f081a2a2f49063028460f160926202d5432211712451e0d1c311423253f0a133e5c3660 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 113) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 61 3137 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_114 : ∃ q : Equiv.Perm (Fin 114), ∀ p : Equiv.Perm (Fin 114),
    p⁻¹ = p → numD 114 p < numD 114 q := by
  let v (i : ℕ) := (0x4e01666f583e6a421c356155640a0f6563260841702c6d544f4b3a563346475752273715505e683671696228600b395d5330052d6c2f4031385c6e126b3f5f17224a29491d5a671b23484c3d0c0e18431409191f101e2500060d04031a13023c34245b320751212e2a3b1659441145202b4d >>> (8*i)) % 256
  let f (i : Fin 114) := Fin.ofNat 114 (v i.val)
  let g (i : Fin 114) := Fin.ofNat 114 ((0x495d6e375b3d356b484b2b6f626561476745334c42380f2c066d5256665a41510c4d5971002758302e2853540305226a5e3b346c2612085743394f4a6811550e3a403c0a3e5c01092f4650601b1029310b021e1c2d692a151f2332074e211436041d632418254464205f0d193f171613701a >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 114) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 61 3193 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_115 : ∃ q : Equiv.Perm (Fin 115), ∀ p : Equiv.Perm (Fin 115),
    p⁻¹ = p → numD 115 p < numD 115 q := by
  let v (i : ℕ) := (0x110a274b703b556957081d65565a580d6d676f6c5966155e6a7231712861533252346e1a5447433d5f6320261c4e360f252f3f602c485c49504d0964245d1f3842233a351b122146130b5b2e074a10224003002a6b29440133042b024c1e3e14375117183c19681641623906450e300c052d4f >>> (8*i)) % 256
  let f (i : Fin 115) := Fin.ofNat 115 (v i.val)
  let g (i : Fin 115) := Fin.ofNat 115 ((0x59576e6050625f1e5a6b0c615d67374909553f4a5b353c28655e646a666c4e5452113a004539166f253b3d4d2b061c4c320a2240144b0e6d30083312442f511a5358044127013e181f1d567047423631232c48341568462e4f0d0f100b5c132a2d722443056303297138692607021921171b20 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 115) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 62 3250 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_116 : ∃ q : Equiv.Perm (Fin 116), ∀ p : Equiv.Perm (Fin 116),
    p⁻¹ = p → numD 116 p < numD 116 q := by
  let v (i : ℕ) := (0x73110a274b703b556957081d65565a580d6d676f6c5966155e6a7231712861533252346e1a5447433d5f6320121c4e360f252f3f604a485c49504d0964245d1f3842233a351b262146130b5b2e072c10224003002a6b29440133042b024c1e3e14375117183c19681641623906450e300c052d4f >>> (8*i)) % 256
  let f (i : Fin 116) := Fin.ofNat 116 (v i.val)
  let g (i : Fin 116) := Fin.ofNat 116 ((0x7359576e6050625f1e5a6b0c615d67374909553f4a5b353c28655e646a666c4e5452113a004539166f3e3b3d4d2b061c4c320a2240144b0e6d30083312442f511a53580441270125181f1d56702d423631232c48341568462e4f0d0f100b5c132a47722443056303297138692607021921171b20 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 116) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 62 3307 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_117 : ∃ q : Equiv.Perm (Fin 117), ∀ p : Equiv.Perm (Fin 117),
    p⁻¹ = p → numD 117 p < numD 117 q := by
  let v (i : ℕ) := (0x18054557202a225e0019061d5f2333104b4d2669162e0c0d031e14296e5a6c09252844500e2b2140275d470f1a53120a5c3643713a243e0432421c115b6a341f496446082c0b3b071b3574734131724c543f375217580168702f554e3c2d3930625651136366385965606f6d4f3d15484a6b670261 >>> (8*i)) % 256
  let f (i : Fin 117) := Fin.ofNat 117 (v i.val)
  let g (i : Fin 117) := Fin.ofNat 117 ((0x2a2926411c0a5809560337611d020f0c331014000b686d4b4438570d1f71131a244721125108196325640434054a327252423b284d233e07182e40160e22432b36663c27151b5f17304f6f59534c62543f676e4e70355b693a2c486b742060065a1146396549505d5e2f4555312d6a733d5c011e6c >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 117) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 63 3365 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_118 : ∃ q : Equiv.Perm (Fin 118), ∀ p : Equiv.Perm (Fin 118),
    p⁻¹ = p → numD 118 p < numD 118 q := by
  let v (i : ℕ) := (0x405c1a56291e137153583270693f65306e6d54506c7364635d675e4c1668615b24482d3362353c26593445446f6b5a663a252c755746312327144d420c4b52721b4f010f2b184739511119600d0b042f55221c2a1d002e05433615080a10203e41125f373b02060e03743849211707284e094a1f3d6a >>> (8*i)) % 256
  let f (i : Fin 118) := Fin.ofNat 118 (v i.val)
  let g (i : Fin 118) := Fin.ofNat 118 ((0x420c60366e6a49656461480069585c46675f5e51572a135b5d7456474d6c417225636d372d6234053b5a38030a542f404b4a1d3a15756816014f11452e0b121c504c526b3f66261f5343312271063d4e44553e2409170270212335732b3008591b3c6f142c18320e29392819041a070f1e270d103320 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 118) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 63 3423 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_119 : ∃ q : Equiv.Perm (Fin 119), ∀ p : Equiv.Perm (Fin 119),
    p⁻¹ = p → numD 119 p < numD 119 q := by
  let v (i : ℕ) := (0x635d742f61535871492a1254016a37393338510a116e6047195965556d0f564f5c4d6f18641e2e671d576852705b41085e3f5a766275323a3e3d726c4c360b032d233c352c2146024b6b315f340d07484328305073264a05064510171a24441f4022291b2542141c69092b2700154e3b66040e130c1620 >>> (8*i)) % 256
  let f (i : Fin 119) := Fin.ofNat 119 (v i.val)
  let g (i : Fin 119) := Fin.ofNat 119 ((0x434174223c6f4a54615a3b2d690e4c4f065c52764272602b46755649445d704d585b6b714b64235708553a2e206e275f301d1826114816453e3d34073f67656839332a66402c24735036320c6d14250b2112193515310017514e0f131a5e531b010910036c621c5904290238630d47281e1f05372f6a0a >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 119) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 64 3482 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_120 : ∃ q : Equiv.Perm (Fin 120), ∀ p : Equiv.Perm (Fin 120),
    p⁻¹ = p → numD 120 p < numD 120 q := by
  let v (i : ℕ) := (0x77635d742f61535871492a1254016a68393338510a116e6047195965556d0f564f5c4d6f18641e2e671d573752705b41085e3f5a766275323a3e3d726c4c360b032d233c352c2146024b6b315f340d07484328305073264a05064510171a24441f4022291b2542141c69092b2700154e3b66040e130c1620 >>> (8*i)) % 256
  let f (i : Fin 120) := Fin.ofNat 120 (v i.val)
  let g (i : Fin 120) := Fin.ofNat 120 ((0x77434174223c6f4a54615a3b2d690e684f065c52764272602b46755649445d704d585b6b714b64235708553a2e206e275f301d1826114816453e3d34073f67654c39332a66402c24735036320c6d14250b2112193515310017514e0f131a5e531b010910036c621c5904290238630d47281e1f05372f6a0a >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 120) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 64 3541 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_121 : ∃ q : Equiv.Perm (Fin 121), ∀ p : Equiv.Perm (Fin 121),
    p⁻¹ = p → numD 121 p < numD 121 q := by
  let v (i : ℕ) := (0x451b2369604877753609021a4b15112e3e1e506a400a33173b120c0301200535741844145e047121472443064a31421c3927253a34675f220d2b101937551364540b681f002d662f2972074c28633d2c26784f0e4d0f085b655a52533c58703f3832166e616b57565d306c492a46761d6d62415173595c6f4e >>> (8*i)) % 256
  let f (i : Fin 121) := Fin.ofNat 121 (v i.val)
  let g (i : Fin 121) := Fin.ofNat 121 ((0x27720a7158042f521a0115080e13657536433220392b07147442541002211f031b12113b381d1e05662600242d6c4c0d73500b78564e4a066419682a1c604548183c70594462174b0f316933293f0c302c4728464f7641515b35670949776d3d5761166b553a5f6a3e2325405e37636f222e4d5a535d6e5c34 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 121) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 65 3601 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_122 : ∃ q : Equiv.Perm (Fin 122), ∀ p : Equiv.Perm (Fin 122),
    p⁻¹ = p → numD 122 p < numD 122 q := by
  let v (i : ℕ) := (0x3624330e3e505425272e2231403c28392310752a0a1247164211551a354c183b290b07055c20784e031f611d325f0c262c2b3f007221020914374864134b0d675d60175e5b1e0134573071494d433a06154a45460f527076082f796319687456581c3d6c6544416d0466512d38536b4f5a1b596e69626f6a7377 >>> (8*i)) % 256
  let f (i : Fin 122) := Fin.ofNat 122 (v i.val)
  let g (i : Fin 122) := Fin.ofNat 122 ((0x1f530022671b01452f23030612160b02051c3a10153e1e044f384c36395535090719311a5f730c240f740a522d5c3c282e3f632627142c61136d4775176c5a2b6a0d40795d32774d6e3020700e494866596b714a7278696f445450344e18085e1d5b376229413d64606825763b4b58654221572a561151433346 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 122) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 66 3661 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_123 : ∃ q : Equiv.Perm (Fin 123), ∀ p : Equiv.Perm (Fin 123),
    p⁻¹ = p → numD 123 p < numD 123 q := by
  let v (i : ℕ) := (0x6857424b544a5847396045294e0b6a53076d0c52703d4f506976747262552d5b613c643265757a2105373e566e09480a3826711c5e491a5c5a782436151f33793f144c2f3512442b6c465123411e437330031b1d0413632019662e2c086717013b346f225d4d59403a250d18002a0e0f060231102816275f6b1177 >>> (8*i)) % 256
  let f (i : Fin 123) := Fin.ofNat 123 (v i.val)
  let g (i : Fin 123) := Fin.ofNat 123 ((0x543b41006155602b5f4866184e6932026c627a1d215658245e5a71034616435b421474794f5d766b673063646e15387775454c733170342c782e133a5065591a12724a513f36193c57082a37205c1f330d6f06044911402f1753233d2d27472844220f1c053e39253501070b0c10686d4b4d1e6a0a522629091b0e >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 123) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 67 3722 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_124 : ∃ q : Equiv.Perm (Fin 124), ∀ p : Equiv.Perm (Fin 124),
    p⁻¹ = p → numD 124 p < numD 124 q := by
  let v (i : ℕ) := (0x59515b5f477157205e241155661f6e696d524c36672c76646c01301932485a7354745365343e5c6b40291563565d7a0a4d41257049431a390317796a72603a50613d0b3f313c754602771d12090e074b21582d4e130038352b063b4f6f2a232e424544141637782662101c27220f2f0c0d1b1e4a05086818337b2804 >>> (8*i)) % 256
  let f (i : Fin 124) := Fin.ofNat 124 (v i.val)
  let g (i : Fin 124) := Fin.ofNat 124 ((0x24d41153265355a5c3f76481f6d6b6354406c05676f586450133b3e78734e55795d7b2a754f705b596a7a3c20284b692c08475e77341a19461b4a5338563a36213d442516682457035f37610d1c2966231e5201101449721d0f2b746e0931110a45600442175118273071120e2e0b0c394c2f062d22070043336226 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 124) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 67 3783 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_125 : ∃ q : Equiv.Perm (Fin 125), ∀ p : Equiv.Perm (Fin 125),
    p⁻¹ = p → numD 125 p < numD 125 q := by
  let v (i : ℕ) := (0x465b78524b622d55572e715a49676d31514d36707b54427673222a72275e6c383d1d563075773b1f5c35324863584520610764601a530b6e3e126a0c1b1966653924374c0e4a4408234f2c0a7c683c1c055950745f03430d3306400f691734102f0941002913145d796f25261102473f2b7a1601041e6b1815213a284e >>> (8*i)) % 256
  let f (i : Fin 125) := Fin.ofNat 125 (v i.val)
  let g (i : Fin 125) := Fin.ofNat 125 ((0x30680b147a576558296461726913456e5e0642202f6f3e3d4a50774c49285f15547b712b4f745a756747796c2a33006b39783770510e7c4e3626661a220d445c2e56023c5d3a6a531e24526d591c7376320c6218016011123b3463034d55075b2d40483f051f0a04161743101d2138254146311b354b232c08270f0919 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 125) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 67 3845 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_126 : ∃ q : Equiv.Perm (Fin 126), ∀ p : Equiv.Perm (Fin 126),
    p⁻¹ = p → numD 126 p < numD 126 q := by
  let v (i : ℕ) := (0x4c485d6c6030577568541b7461446f58374b5b285c4a77646a295f7a7c3153414943716773591d0739787656690f6e344d3619630e655a2d66797b3242161555353e6d1c471324080050250a0322383301212a3c6b3d1a2e2b721f5251465e45400c0504701026020d7d174e200b62184f1e3f093a2c112f143b23271206 >>> (8*i)) % 256
  let f (i : Fin 126) := Fin.ofNat 126 (v i.val)
  let g (i : Fin 126) := Fin.ofNat 126 ((0x1461436244546753767259245b196f4f3b7a296551755a4548664a0f7179631f7b696b47586e77523e745f2221340d124d7d6c685d7c39201e705c415e1d0b3c282a0409552f6d4c3d4e2e42607806264608252b646a0217333703302c11230c573a73274b0e13403f05380107185049151c10320a3656001b1a31162d35 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 126) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 68 3907 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_127 : ∃ q : Equiv.Perm (Fin 127), ∀ p : Equiv.Perm (Fin 127),
    p⁻¹ = p → numD 127 p < numD 127 q := by
  let v (i : ℕ) := (0x436a56367311356831586d5d6e3e603f44487e77496b073a0d78675e384f017042403c61745f7662334e4b644c4a2f03557a471c577d750c6979592246055c6c7b65302604376351270b3d6f4566253b1e7c2d1750395b4d092e240234325354715a280a2321295218721f2a4100142b0e10062c1b121920131a08150f161d >>> (8*i)) % 256
  let f (i : Fin 127) := Fin.ofNat 127 (v i.val)
  let g (i : Fin 127) := Fin.ofNat 127 ((0x6c492d3e4d45656b58485a7a151e5f3372743f697d467764313d5338575b7059637340281d44754a7c4e1f2017372a6155275254516a6d4c42326e7e5e125d6f71345c2f672962397b78225621763c50252c0b0f13181c363b30241a431907142e004b0a0508162b0103100609790d020e6647351b2604680c413a4f236011 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 127) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 69 3970 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_128 : ∃ q : Equiv.Perm (Fin 128), ∀ p : Equiv.Perm (Fin 128),
    p⁻¹ = p → numD 128 p < numD 128 q := by
  let v (i : ℕ) := (0x7213714661474d503a703e4f6977633c317b68516d0b76025f78543b74525e044c2132015c4243796f7d0d393d62640a2c57337e2e755a6b554e3f234b65597340071853562d482958361705347f11385b6037202b194a7c251b4926097a1f1e66166a1c6c226e1a45000c2a281d03411424350f0806102f0e6730274415125d >>> (8*i)) % 256
  let f (i : Fin 128) := Fin.ofNat 128 (v i.val)
  let g (i : Fin 128) := Fin.ofNat 128 ((0x324c56286e22586672694a63407f7d7657196b1b481d736d061f425171527b2e6761005b2f4941374e3b47653c626c787446795f432925397a7c1703595a103f45755370647754302d360d334d5d6f05084b3a4f2b1438130424270e441a5e2c2120121c26182a3d351e020f7e0131090c0755156a50230b3e0a346011685c16 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 128) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 69 4033 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_129 : ∃ q : Equiv.Perm (Fin 129), ∀ p : Equiv.Perm (Fin 129),
    p⁻¹ = p → numD 129 p < numD 129 q := by
  let v (i : ℕ) := (0x7213714661474d503a703e4f6977633c317b68516d0b76025f78543b74525e044c2180015c4220796f7d0d392262640a2c57337e3d755a6b554e3f234b65597340071853562d482958361705347f11385b6037432b194a7c251b4926097a1f1e66166a1c6c2e6e1a45000c2a281d03411424350f0806102f0e6730274415125d32 >>> (8*i)) % 256
  let f (i : Fin 129) := Fin.ofNat 129 (v i.val)
  let g (i : Fin 129) := Fin.ofNat 129 ((0x5e334d57296f235967736a4b6441807e77581a6c1c491e746e0720435272537c2f6862015c304a42384f3c48663d636d7975477a60442a263a7b7d18042d5b114046764c71657855312e370e344e007006091b3b502c1539140525280f45545f5a2221131d27192b3e361f03107f02320a0d0856166b51240c3f0b356112695d17 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 129) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 70 4097 (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in

theorem size_130 : ∃ q : Equiv.Perm (Fin 130), ∀ p : Equiv.Perm (Fin 130),
    p⁻¹ = p → numD 130 p < numD 130 q := by
  let v (i : ℕ) := (0x607213634c61594d503a7075626977406c317b68516d353c3f7378540d74235e043d37640167274e4f6f7d4266227c1b5a762d573839200a6b6a324a58142b02215607188053651e5f815b332f477f2a114655486e7e19054329361741097a71161c0b3e1f794b251a45000c52281d03262e24490f0806103b0e5c302c4415125d34 >>> (8*i)) % 256
  let f (i : Fin 130) := Fin.ofNat 130 (v i.val)
  let g (i : Fin 130) := Fin.ofNat 130 ((0x383d332c57536f231c677350766468802277582d6c714948746e5c553b5e7e757c813962010737517b454e402f663c156d79595a7a7d1b460e2e3430180429562572691e606a09784c4d5f276b003647700635104f05433228145b111a0f6354414b1d3a132052192b3e262103447f02310a0d0865161f4a240c3f0b2a6112425d17 >>> (8*i.val)) % 256)
  let q : Equiv.Perm (Fin 130) := ⟨f,g,by decide +kernel,by decide +kernel⟩
  refine ⟨q, ?_⟩
  exact H1WeightedGap.mask_improve q v (by decide +kernel) 71 4161 (by decide) (by decide +kernel)

end H1WeightedInstances
open H1WeightedInstances
theorem OMA.solution : OMA.R_oeis_a320574_R1_H1_R2_H1_R1.H1 := by
  intro n lo hi
  interval_cases n
  · intro p hp
    obtain ⟨q, h⟩ := size_4
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_5
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_6
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_7
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_8
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_9
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_10
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_11
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_12
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_13
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_14
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_15
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_16
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_17
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_18
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_19
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_20
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_21
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_22
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_23
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_24
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_25
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_26
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_27
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_28
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_29
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_30
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_31
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_32
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_33
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_34
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_35
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_36
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_37
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_38
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_39
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_40
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_41
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_42
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_43
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_44
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_45
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_46
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_47
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_48
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_49
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_50
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_51
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_52
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_53
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_54
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_55
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_56
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_57
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_58
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_59
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_60
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_61
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_62
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_63
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_64
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_65
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_66
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_67
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_68
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_69
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_70
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_71
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_72
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_73
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_74
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_75
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_76
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_77
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_78
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_79
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_80
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_81
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_82
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_83
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_84
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_85
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_86
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_87
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_88
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_89
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_90
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_91
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_92
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_93
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_94
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_95
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_96
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_97
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_98
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_99
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_100
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_101
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_102
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_103
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_104
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_105
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_106
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_107
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_108
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_109
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_110
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_111
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_112
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_113
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_114
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_115
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_116
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_117
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_118
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_119
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_120
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_121
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_122
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_123
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_124
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_125
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_126
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_127
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_128
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_129
    exact ⟨q, h p hp⟩
  · intro p hp
    obtain ⟨q, h⟩ := size_130
    exact ⟨q, h p hp⟩
