import OMAStatements.S_mo_355481

/-!
# A single directed cut suffices for the high-girth feedback arc bound

Credit: @Deldor14. Source: MathOverflow 355481, statement by @romechenko.
Compare P. D. Seymour, Packing directed circuits fractionally (1995), for the
recursive directed-cut method. The remaining hypothesis bounds positive variation by a sum over level sets.
Each arc has fixed weight r, and is charged to its tail even when its head
is across the cut. The parent mass splits exactly. We discard one direction
of the interface to localize all cycles. The truncated logarithm avoids any
loss from children of mass below one. This is separate from the SCC and
degree reduction of @zxcipo753 in #246017.
-/
open OMA.S_mo_355481
open Finset
namespace OMA.R_mo_355481_R2

/-- Directed coarea. Only increases contribute to the sum of outgoing boundaries. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : ArcSet n) (f : Fin n → ℕ) (d : ℕ), (∀ x, f x ≤ d) →
    ∑ i ∈ range d, ((A.filter (fun e => f e.1 ≤ i ∧ i < f e.2)).card : ℝ) =
      ∑ e ∈ A, ((f e.2 - f e.1 : ℕ) : ℝ)

/-- The residual estimate is on one integer-valued function. Its levels run
from 0 to d on arc tails. The numerator is total positive variation and
the denominator sums the logarithmically weighted smaller tail volumes. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A : ArcSet n) (r : ℝ), 0 < r → r < 1 →
    (∀ l, HasCycleOfLength A l → 2 ≤ r * (l : ℝ)) →
    (∃ l, HasCycleOfLength A l) →
    ∃ (f : Fin n → ℕ) (d : ℕ), 0 < d ∧ (∀ x, f x ≤ d) ∧
      (∃ e ∈ A, f e.1 = 0) ∧ (∃ e ∈ A, f e.1 = d) ∧
      (∑ e ∈ A, ((f e.2 - f e.1 : ℕ) : ℝ)) ≤
        C * ∑ i ∈ range d,
          let w := min (r * ((A.filter (fun e => f e.1 ≤ i)).card : ℝ))
            (r * ((A.filter (fun e => i < f e.1)).card : ℝ))
          w * (Real.log (r * (A.card : ℝ)) - Real.log (max 1 w))

/-- A nontrivial tail partition with a small outgoing boundary. Either side may
be selected as S. The weight of every directed cycle is at least two. -/
lemma threshold : H1 → H2 →
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A : ArcSet n) (r : ℝ), 0 < r → r < 1 →
    (∀ l, HasCycleOfLength A l → 2 ≤ r * (l : ℝ)) →
    (∃ l, HasCycleOfLength A l) →
    ∃ S : Finset (Fin n),
      let B := A.filter (fun e => e.1 ∈ S)
      let D := A.filter (fun e => e.1 ∉ S)
      let w := min (r * (B.card : ℝ)) (r * (D.card : ℝ))
      0 < B.card ∧ 0 < D.card ∧
        ((A.filter (fun e => e.1 ∈ S ∧ e.2 ∉ S)).card : ℝ) ≤
          C * w * (Real.log (r * (A.card : ℝ)) - Real.log (max 1 w)) := by
  rintro co ⟨C,hC,prof⟩
  refine ⟨C,hC,?_⟩
  intro n A r hr hr' girth cycle
  obtain ⟨f,d,hd,le,⟨x,hx,h0⟩,⟨y,hy,h1⟩,charge⟩ := prof n A r hr hr' girth cycle
  rw [← co n A f d le,Finset.mul_sum] at charge
  by_contra neg
  apply (not_lt.mpr charge)
  apply Finset.sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hd.ne')
  intro i hi
  let S := univ.filter (fun v => f v ≤ i)
  have xl : x.1 ∈ S := mem_filter.mpr ⟨mem_univ _,by rw [h0]; omega⟩
  have yr : y.1 ∉ S := by
    intro e
    have := (mem_filter.mp e).2
    exact (not_le_of_gt (mem_range.mp hi)) (h1 ▸ this)
  apply lt_of_not_ge
  intro bound
  apply neg
  refine ⟨S,card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,xl⟩⟩,
    card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,yr⟩⟩,?_⟩
  simpa only [S,mem_filter,mem_univ,true_and,not_le,mul_assoc] using bound

lemma advance {t : ℕ} (p : Fin (t+1) → Prop) (h : ∀ i, p i → p (i+1))
    (i : Fin (t+1)) (hi : p i) : ∀ j, p j := by
  have aux : ∀ a : Fin (t+1), p (i + a) := by
    intro a
    induction a using Fin.induction with
    | zero => simpa
    | succ a ih =>
      have e : a.succ = a.castSucc + 1 := by
        apply Fin.ext
        simp only [Fin.val_add,Fin.val_castSucc,Fin.val_succ,
          show (1 : Fin (t+1)).val = 1 % (t+1) from rfl]
        rw [Nat.add_mod_mod,Nat.mod_eq_of_lt (by omega)]
      rw [e,← add_assoc]
      exact h _ ih
  intro j
  simpa using aux (j-i)

lemma localize {n : ℕ} {A X Y : ArcSet n} (S : Finset (Fin n))
    (hX : ∀ l, ¬ HasCycleOfLength ((A.filter (fun e => e.1 ∈ S)) \ X) l)
    (hY : ∀ l, ¬ HasCycleOfLength ((A.filter (fun e => e.1 ∉ S)) \ Y) l) :
    ∀ l, ¬ HasCycleOfLength
      (A \ (X ∪ Y ∪ A.filter (fun e => e.1 ∈ S ∧ e.2 ∉ S))) l := by
  rintro l ⟨t,rfl,v,h⟩
  simp only [mem_sdiff,mem_union,mem_filter,not_or] at h
  have step : ∀ i, v i ∈ S → v (i+1) ∈ S := by
    intro i hi
    by_contra hn
    exact (h i).2.2 ⟨(h i).1,hi,hn⟩
  by_cases u : ∃ i, v i ∈ S
  · obtain ⟨i,hi⟩ := u
    have all := advance (fun j => v j ∈ S) step i hi
    exact hX (t+1) ⟨t,rfl,v,fun j =>
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨(h j).1,all j⟩,(h j).2.1.1⟩⟩
  exact hY (t+1) ⟨t,rfl,v,fun j =>
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨(h j).1,fun hj => u ⟨j,hj⟩⟩,(h j).2.1.2⟩⟩

lemma budget {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 1 ≤ a+b) :
    a * Real.log (max 1 a) + b * Real.log (max 1 b) +
      min a b * (Real.log (a+b) - Real.log (max 1 (min a b))) ≤
      (a+b) * Real.log (a+b) := by
  have bound : ∀ x : ℝ, 0 ≤ x → x ≤ a+b →
      x * Real.log (max 1 x) ≤ x * Real.log (a+b) := by
    intro x hx h
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (max_le hs h)) hx
  rcases le_total a b with h|h
  · rw [min_eq_left h]
    linarith [bound b hb (by linarith)]
  · rw [min_eq_right h]
    linarith [bound a ha (by linarith)]

lemma cycle_size {n l : ℕ} {A : ArcSet n} (h : HasCycleOfLength A l) : l ≤ A.card := by
  obtain ⟨t,rfl,v,hv⟩ := h
  let f : Fin (t+1) → ↥A := fun i => ⟨(v i,v (i+1)),hv i⟩
  have hi : Function.Injective f := fun i j e =>
    v.injective (congrArg (fun a : ↥A => a.val.1) e)
  simpa using Fintype.card_le_of_injective f hi

lemma inherited {n : ℕ} {A B : ArcSet n} {r : ℝ}
    (h : ∀ l, HasCycleOfLength A l → 2 ≤ r * (l : ℝ)) (s : B ⊆ A) :
    ∀ l, HasCycleOfLength B l → 2 ≤ r * (l : ℝ) := by
  rintro l ⟨t,rfl,v,hv⟩
  exact h _ ⟨t,rfl,v,fun i => s (hv i)⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_355481.main := by
  intro co prof
  obtain ⟨C,hC,split⟩ := threshold co prof
  refine ⟨2 * max 1 C,by positivity,?_⟩
  intro n A k hk girth
  have hk0 : 0 < k := by linarith
  have logk := Real.log_nonneg hk
  by_cases small : (A.card : ℝ) ≤ 2*k
  · refine ⟨A,Subset.rfl,?_,?_⟩
    · rintro l ⟨t,rfl,v,hv⟩
      simpa using hv 0
    calc
      _ ≤ 2*k := small
      _ ≤ 2 * max 1 C * k := by nlinarith [le_max_left (1:ℝ) C]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
  have hm : 0 < (A.card : ℝ) := by linarith
  let r := 2*k / (A.card : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := (div_lt_one hm).mpr (lt_of_not_ge small)
  have hmass : r * (A.card : ℝ) = 2*k := div_mul_cancel₀ _ hm.ne'
  have hg : ∀ l, HasCycleOfLength A l → 2 ≤ r * (l : ℝ) := by
    intro l hl
    unfold r
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith [girth l hl]
  have solve : ∀ F : ArcSet n, (∀ l, HasCycleOfLength F l → 2 ≤ r * (l : ℝ)) →
      ∃ X : ArcSet n, X ⊆ F ∧ (∀ l, ¬ HasCycleOfLength (F \ X) l) ∧
        (X.card : ℝ) ≤ C * (r * (F.card : ℝ)) * Real.log (max 1 (r * (F.card : ℝ))) := by
    intro F
    induction F using Finset.strongInductionOn with
    | _ F ih =>
      intro hF
      by_cases cy : ∃ l, HasCycleOfLength F l
      · obtain ⟨S,hS⟩ := split n F r hr hr1 hF cy
        let B := F.filter (fun e => e.1 ∈ S)
        let D := F.filter (fun e => e.1 ∉ S)
        let U := F.filter (fun e => e.1 ∈ S ∧ e.2 ∉ S)
        let a := r * (B.card : ℝ)
        let b := r * (D.card : ℝ)
        change 0 < B.card ∧ 0 < D.card ∧
          (U.card : ℝ) ≤ C * min a b * (Real.log (r * (F.card : ℝ)) -
            Real.log (max 1 (min a b))) at hS
        obtain ⟨hb,hd,hu⟩ := hS
        have part : B.card + D.card = F.card :=
          card_filter_add_card_filter_not (s := F) (fun e => e.1 ∈ S)
        have eq : r * (F.card : ℝ) = a + b := by
          unfold a b
          rw [← part,Nat.cast_add,mul_add]
        have sb : B ⊆ F := filter_subset _ _
        have sd : D ⊆ F := filter_subset _ _
        have smallerB : B ⊂ F := ⟨sb,fun h => by have := card_le_card h; omega⟩
        have smallerD : D ⊂ F := ⟨sd,fun h => by have := card_le_card h; omega⟩
        obtain ⟨X,hx,nx,cx⟩ := ih B smallerB (inherited hF sb)
        obtain ⟨Y,hy,ny,cy'⟩ := ih D smallerD (inherited hF sd)
        refine ⟨X ∪ Y ∪ U,union_subset (union_subset (hx.trans sb) (hy.trans sd))
          (filter_subset _ _),localize S nx ny,?_⟩
        obtain ⟨l,hl⟩ := cy
        have hs : 1 ≤ a+b := by
          rw [← eq]
          exact le_trans (by norm_num : (1:ℝ) ≤ 2)
            ((hF l hl).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast cycle_size hl) hr.le))
        have card : ((X ∪ Y ∪ U).card : ℝ) ≤ (X.card : ℝ) + Y.card + U.card := by
          exact_mod_cast (card_union_le (X ∪ Y) U).trans (Nat.add_le_add_right (card_union_le X Y) _)
        rw [eq,max_eq_right hs]
        rw [eq] at hu
        change (X.card : ℝ) ≤ C * a * Real.log (max 1 a) at cx
        change (Y.card : ℝ) ≤ C * b * Real.log (max 1 b) at cy'
        have pay := mul_le_mul_of_nonneg_left
          (budget (a := a) (b := b) (by unfold a; positivity) (by unfold b; positivity) hs) hC.le
        linarith only [card,hu,cx,cy',pay]
      · refine ⟨∅,empty_subset _,?_,?_⟩
        · intro l hl
          exact cy ⟨l,by simpa using hl⟩
        · rw [card_empty,Nat.cast_zero]
          exact mul_nonneg (by positivity) (Real.log_nonneg (le_max_left _ _))
  obtain ⟨X,hx,nx,cx⟩ := solve A hg
  refine ⟨X,hx,nx,?_⟩
  rw [hmass,max_eq_right (by linarith : 1 ≤ 2*k),
      Real.log_mul (by norm_num) hk0.ne'] at cx
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ C * (2*k) * (Real.log 2 + Real.log k) := cx
    _ ≤ C * (2*k) * (1 + Real.log k) :=
      mul_le_mul_of_nonneg_left (add_le_add h2 le_rfl) (by positivity)
    _ ≤ max 1 C * (2*k) * (1 + Real.log k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
    _ = _ := by ring

end OMA.R_mo_355481_R2
