import OMAStatements.S_mo_497814

/- References:
CNS709, Last index of length-preserving terms in the Adem expansion, MathOverflow, 2025, https://mathoverflow.net/questions/497814
R. M. W. Wood, Problems in the Steenrod Algebra, 1998, https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/wood.pdf
-/

open scoped BigOperators
namespace OMA.Mo497814

abbrev F := ZMod 2

/-- The generalized binomial coefficient in characteristic two. -/
def gchoose (z : ℤ) (k : ℕ) : F :=
  if 0 ≤ z then z.toNat.choose k else ((-z).toNat + k - 1).choose k

theorem gchoose_zero (z : ℤ) : gchoose z 0 = 1 := by
  unfold gchoose
  split <;> simp

theorem gchoose_pascal (z : ℤ) (k : ℕ) :
    gchoose (z + 1) (k + 1) = gchoose z (k + 1) + gchoose z k := by
  by_cases hz : 0 ≤ z
  · have ha : 0 ≤ z + 1 := by omega
    have hb : (z + 1).toNat = z.toNat + 1 := by omega
    simp only [gchoose, hz, ha, if_true, hb, Nat.choose_succ_succ, Nat.cast_add]
    ac_rfl
  by_cases h1 : z = -1
  · subst z
    have hk : ((k + 1).choose (k + 1) : F) + (k.choose k : F) = 0 := by
      simp only [Nat.choose_self, Nat.cast_one]
      exact ZMod.natCast_self 2
    simpa [gchoose] using hk.symm
  have hneg : ¬ 0 ≤ z + 1 := by omega
  have htop : (-z).toNat + (k + 1) - 1 = (-(z + 1)).toNat + (k + 1) - 1 + 1 := by omega
  have htop' : (-z).toNat + k - 1 = (-(z + 1)).toNat + (k + 1) - 1 := by omega
  have htwo (x : F) : x + x = 0 := by
    rw [← two_mul]
    exact zero_mul x
  simp only [gchoose, hz, hneg, if_false]
  rw [htop, htop', Nat.choose_succ_succ, Nat.cast_add]
  rw [add_comm ((↑(Nat.choose _ k)) : F), add_assoc, htwo, add_zero]

def zchoose (z k : ℤ) : F := if 0 ≤ k then gchoose z k.toNat else 0

theorem zchoose_pascal (z k : ℤ) :
    zchoose (z + 1) k = zchoose z k + zchoose z (k - 1) := by
  by_cases hk : k < 0
  · have hk' : ¬ 0 ≤ k - 1 := by omega
    simp only [zchoose, not_le.mpr hk, hk', if_false, add_zero]
  by_cases h0 : k = 0
  · subst k
    simp [zchoose, gchoose_zero]
  have h₁ : 0 ≤ k := by omega
  have h₂ : 0 ≤ k - 1 := by omega
  have hc : k.toNat = (k - 1).toNat + 1 := by omega
  simp only [zchoose, h₁, h₂, if_true]
  rw [hc, gchoose_pascal]

theorem choose_sum_succ (d : ℕ) (f : ℕ → F) :
    (∑ j ∈ Finset.range (d + 2), (↑((d + 1).choose j) : F) * f j) =
      ∑ j ∈ Finset.range (d + 1), (↑(d.choose j) : F) * (f j + f (j + 1)) := by
  calc
    _ = (∑ j ∈ Finset.range (d + 1),
          ((↑(d.choose j) : F) + ↑(d.choose (j+1))) * f (j+1)) + f 0 := by
          rw [Finset.sum_range_succ']
          simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_succ_succ, Nat.cast_add]
    _ = _ := by
      simp only [add_mul, mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ' (fun j => (↑(d.choose j) : F) * f j)]
      rw [Finset.sum_range_succ (fun j => (↑(d.choose (j+1)) : F) * f (j+1))]
      rw [Nat.choose_eq_zero_of_lt (show d < d + 1 by omega)]
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
      abel

def ademSum (d a b : ℕ) : F :=
  ∑ j ∈ Finset.range (d + 1), (↑(d.choose j) : F) * zchoose ((b : ℤ) - j - 1) ((a : ℤ) - 2 * j)

theorem ademSum_pascal (d a b : ℕ) :
    ademSum (d + 1) (a + 1) (b + 1) = ademSum d (a + 1) b + ademSum d a (b + 1) := by
  unfold ademSum
  rw [choose_sum_succ, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← mul_add]
  congr 1
  have hz (z k : ℤ) : zchoose (z + 1) k + zchoose z (k - 2) =
      zchoose z k + zchoose (z + 1) (k - 1) := by
    rw [zchoose_pascal z k, zchoose_pascal z (k - 1), ← add_assoc]
    congr 2
    ring
  convert hz ((b : ℤ) - j - 1) ((a : ℤ) + 1 - 2 * j) using 2 <;> push_cast <;> ring

theorem ademSum_left (d b : ℕ) : ademSum d 0 b = 1 := by
  unfold ademSum
  rw [Finset.sum_range_succ']
  have hz : ∀ j : ℕ, zchoose ((b : ℤ) - (↑(j+1) : ℤ) - 1) ((↑(0 : ℕ) : ℤ) - 2 * (↑(j+1) : ℤ)) = 0 := by
    intro j
    exact if_neg (by omega)
  simp only [hz, mul_zero, Finset.sum_const_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add]
  simp [zchoose, gchoose_zero]

theorem central_even (j : ℕ) (hj : 0 < j) : (↑((2*j).choose j) : F) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have ha : 2 * (m + 1) = (2*m+1) + 1 := by omega
  have hb : (2*m+1).choose m = (2*m+1).choose (m+1) := by
    rw [← Nat.choose_symm (show m+1 ≤ 2*m+1 by omega)]
    congr 1
    omega
  rw [show 2 * m.succ = 2 * (m + 1) from rfl, ha, Nat.choose_succ_succ, Nat.cast_add, hb, ← two_mul]
  exact zero_mul _

theorem ademSum_right (a : ℕ) : ademSum a a 0 = 1 := by
  unfold ademSum
  rw [Finset.sum_range_succ']
  have hz : ∀ j : ℕ, 0 < j → (↑(a.choose j) : F) *
      zchoose (0 - j - 1) ((a : ℤ) - 2 * j) = 0 := by
    intro j hj
    by_cases h : 0 ≤ (a : ℤ) - 2 * j
    · simp only [zchoose, h, if_true, gchoose, show ¬ 0 ≤ (0 : ℤ) - j - 1 by omega, if_false]
      have hsub : ((a : ℤ) - 2 * j).toNat = a - 2 * j := by omega
      have htop : (-(0 - (j : ℤ) - 1)).toNat + ((a : ℤ) - 2 * j).toNat - 1 = a - j := by omega
      have he : a - j - j = a - 2 * j := by omega
      have hc := Nat.choose_mul (n := a) (k := 2*j) (s := j) (by omega)
      rw [show 2*j-j = j by omega] at hc
      rw [htop, hsub, ← he, Nat.choose_symm (show j ≤ a - j by omega), ← Nat.cast_mul,
        ← hc, Nat.cast_mul, central_even j hj, mul_zero]
    · simp only [zchoose, h, if_false, mul_zero]
  have hsum : (∑ j ∈ Finset.range a, (↑(a.choose (j+1)) : F) *
      zchoose ((0 : ℕ) - (↑(j+1) : ℤ) - 1) ((a : ℤ) - 2 * (↑(j+1) : ℤ))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact hz (j+1) (by omega)
  rw [hsum, zero_add]
  simp [zchoose, gchoose]

theorem ademSum_choose (a b : ℕ) : ademSum (a+b) a b = ↑((a+b).choose a) := by
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    cases a with
    | zero => rw [ademSum_left, Nat.choose_zero_right, Nat.cast_one]
    | succ a =>
      cases b with
      | zero => subst n; simpa using ademSum_right (a+1)
      | succ b =>
        have he : a.succ + b.succ = (a + b + 1) + 1 := by omega
        subst n
        rw [he, ademSum_pascal]
        have ha : a.succ + b = a + b + 1 := by omega
        have hb : a + b.succ = a + b + 1 := by omega
        rw [← ha, ih _ (by omega) _ _ rfl, ha, ← hb, ih _ (by omega) _ _ rfl, hb]
        rw [Nat.choose_succ_succ (a+b+1) a, Nat.cast_add, add_comm]

theorem plainAdem (a b : ℕ) (hab : a < 2*b) :
  (∑ j ∈ Finset.range (a/2+1), (↑((a+b).choose j) : F) * ↑((b-j-1).choose (a-2*j))) =
    ↑((a+b).choose b) := by
  have hs : (a+b).choose a = (a+b).choose b := by
    rw [← Nat.choose_symm (show a ≤ a+b by omega), show a+b-a = b by omega]
  rw [← hs, ← ademSum_choose]
  unfold ademSum
  calc
    _ = ∑ j ∈ Finset.range (a/2+1), (↑((a+b).choose j) : F) *
        zchoose ((b : ℤ) - j - 1) ((a : ℤ) - 2*j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      have ha : 0 ≤ (a : ℤ) - 2*j := by omega
      have hb : 0 ≤ (b : ℤ) - j - 1 := by omega
      have ha' : ((a : ℤ) - 2*j).toNat = a - 2*j := by omega
      have hb' : ((b : ℤ) - j - 1).toNat = b - j - 1 := by omega
      simp only [zchoose, gchoose, ha, hb, if_true, ha', hb']
    _ = _ := by
      apply Finset.sum_subset
      · intro j hj
        simp only [Finset.mem_range] at hj ⊢
        omega
      · intro j hj hj'
        simp only [Finset.mem_range] at hj'
        rw [show zchoose ((b : ℤ) - j - 1) ((a : ℤ) - 2*j) = 0 from if_neg (by omega), mul_zero]


open S_mo_497814


def excesses : List ℕ → List ℤ
  | [] => []
  | a :: w => ((a : ℤ) - w.sum) :: excesses w

def lowCount (t : ℕ) (w : List ℕ) : ℕ :=
  (excesses w).countP (fun x => decide (x < (t : ℤ)))

def weight : List ℕ → ℕ
  | [] => 0
  | _ :: w => w.sum + weight w

theorem weight_lt (p w : List ℕ) {a b c j : ℕ} (he : c + j = a + b) (hj : j < b) :
    weight (p ++ c :: j :: w) < weight (p ++ a :: b :: w) := by
  induction p with
  | nil => simp only [List.nil_append, weight, List.sum_cons]; omega
  | cons x p ih => simp only [List.cons_append, weight, List.sum_append, List.sum_cons]; omega

/-- A nonzero Adem term makes the larger and smaller excesses at least as large. -/
theorem lowCount_le (p w : List ℕ) (t : ℕ) {a b c j : ℕ}
    (he : c + j = a + b) (h1 : 2*j ≤ a) (h2 : a < b + j) (h3 : a < 2*b) :
    lowCount t (p ++ c :: j :: w) ≤ lowCount t (p ++ a :: b :: w) := by
  induction p with
  | nil =>
    simp only [List.nil_append, lowCount, excesses, List.countP_cons, List.sum_cons,
      Nat.cast_add, decide_eq_true_eq]
    split <;> split <;> split <;> split <;> omega
  | cons x p ih =>
    simp only [lowCount, List.cons_append, excesses, List.countP_cons, decide_eq_true_eq]
    have eqs : (p ++ c :: j :: w).sum = (p ++ a :: b :: w).sum := by
      simp only [List.sum_append, List.sum_cons]
      omega
    rw [eqs]
    exact Nat.add_le_add_right ih _

theorem excess_chain (w : List ℕ) (h : w.IsChain (fun a b => 2*b ≤ a)) :
    (excesses w).IsChain (· ≥ ·) := by
  induction w with
  | nil => simp [excesses]
  | cons a w ih =>
    cases w with
    | nil => simp [excesses]
    | cons b w =>
      obtain ⟨hab, hw⟩ := List.isChain_cons_cons.mp h
      have hr := ih hw
      simp only [excesses] at hr ⊢
      apply List.IsChain.cons_cons _ hr
      simp only [List.sum_cons, Nat.cast_add]
      omega

theorem last_excess (w : List ℕ) : (excesses w).getLast? = w.getLast?.map Int.ofNat := by
  induction w with
  | nil => rfl
  | cons a w ih => cases w <;> simp_all [excesses]

theorem excess_zero_tail (w : List ℕ) (r : ℕ) :
    excesses (w ++ List.replicate r 0) = excesses w ++ List.replicate r 0 := by
  induction w with
  | nil => induction r <;> simp_all [List.replicate_succ, excesses]
  | cons a w ih => simp [excesses, ih]

theorem getLast_mem_of_eq {α : Type} {w : List α} {a : α} (h : w.getLast? = some a) : a ∈ w := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton l x ih =>
    have hx : x = a := by simpa [List.getLast?_append] using h
    simp [hx]

theorem last_le_excess {I : List ℕ} (h : I.IsChain (fun a b => 2*b ≤ a)) {x : ℤ}
    (hx : x ∈ excesses I) : (I.getLast?.getD 0 : ℤ) ≤ x := by
  have hchain := excess_chain I h
  induction hex : excesses I using List.reverseRecOn with
  | nil => simp [hex] at hx
  | append_singleton l y ih =>
    have hlast := last_excess I
    rw [hex, List.getLast?_append] at hlast
    have hy : (↑(I.getLast?.getD 0) : ℤ) = y := by
      cases hI : I.getLast? <;> simp_all
    rw [hy]
    rw [hex, List.mem_append, List.mem_singleton] at hx
    rw [hex] at hchain
    have hp := List.isChain_iff_pairwise.mp hchain
    rcases hx with hx | rfl
    · exact (List.pairwise_append.mp hp).2.2 x hx y (by simp)
    · exact le_rfl

theorem lowCount_start (n : ℕ) (I : List ℕ) (h : I.IsChain (fun a b => 2*b ≤ a)) :
    lowCount (I.getLast?.getD 0) (n :: I) ≤ 1 := by
  have hzero : lowCount (I.getLast?.getD 0) I = 0 := by
    unfold lowCount
    apply List.countP_eq_zero.mpr
    intro x hx
    simp [not_lt.mpr (last_le_excess h hx)]
  unfold lowCount at hzero ⊢
  simp only [excesses, List.countP_cons, hzero, zero_add]
  split <;> omega

theorem chain_split (w : List ℕ) (h : w.IsChain (fun a b => 2*b ≤ a)) :
    ∃ J r, w = J ++ List.replicate r 0 ∧ Admissible J := by
  induction w with
  | nil => exact ⟨[], 0, rfl, by simp [Admissible]⟩
  | cons a w ih =>
    obtain ⟨J, r, hw, hJ⟩ := ih h.tail
    by_cases ha : a = 0
    · have hw0 : ∀ b ∈ w, b = 0 := by
        have hpair : (a :: w).Pairwise (fun a b => 2*b ≤ a) := by
          letI : Trans (fun a b : ℕ => 2*b ≤ a) (fun a b : ℕ => 2*b ≤ a)
              (fun a b : ℕ => 2*b ≤ a) := ⟨fun h1 h2 => by omega⟩
          exact h.pairwise
        intro b hb
        have hab := (List.pairwise_cons.mp hpair).1 b hb
        omega
      have hr : w = List.replicate w.length 0 := List.eq_replicate_iff.mpr ⟨rfl, hw0⟩
      exact ⟨[], w.length+1, by simpa [ha, List.replicate_succ] using congrArg (List.cons 0) hr,
        by simp [Admissible]⟩
    · refine ⟨a :: J, r, congrArg (List.cons a) hw, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · exact hJ.1 b hb
      · rw [hw] at h
        exact (List.isChain_append.mp (show (a :: J ++ List.replicate r 0).IsChain _ from h)).1

theorem lowCount_chain_last {t k : ℕ} {J : List ℕ} {r : ℕ}
    (ht : 0 < t) (hk : 0 < k) (hwlen : (J ++ List.replicate r 0).length = k + 1)
    (hct : lowCount t (J ++ List.replicate r 0) ≤ 1) (hJlen : J.length = k) :
    t ≤ J.getLast?.getD 0 := by
  have hr : r = 1 := by simp [hJlen] at hwlen; omega
  subst r
  unfold lowCount at hct
  rw [excess_zero_tail, List.countP_append] at hct
  have hc : (List.replicate 1 (0 : ℤ)).countP (fun x => decide (x < (t : ℤ))) = 1 := by
    simp [List.replicate_succ, ht]
  rw [hc] at hct
  have hz : (excesses J).countP (fun x => decide (x < (t : ℤ))) = 0 := by omega
  cases he : J.getLast? with
  | none =>
    have hJn : J = [] := List.getLast?_eq_none_iff.mp he
    subst J
    simp at hJlen
    omega
  | some a =>
    have hlast := last_excess J
    rw [he] at hlast
    have hmem : (a : ℤ) ∈ excesses J := getLast_mem_of_eq hlast
    have ha := List.countP_eq_zero.mp hz (a : ℤ) hmem
    simpa [he] using ha

theorem nonchain_split (w : List ℕ) (h : ¬ w.IsChain (fun a b => 2*b ≤ a)) :
    ∃ p a b s, w = p ++ a :: b :: s ∧ a < 2*b := by
  induction w with
  | nil => exact False.elim (h (by simp))
  | cons a w iw =>
    cases w with
    | nil => exact False.elim (h (by simp))
    | cons b s =>
      rw [List.isChain_cons_cons] at h
      by_cases hab : 2*b ≤ a
      · obtain ⟨p,c,d,t,hp,hd⟩ := iw (fun htail => h ⟨hab,htail⟩)
        exact ⟨a::p,c,d,t,congrArg (List.cons a) hp,hd⟩
      · exact ⟨[],a,b,s,rfl,by omega⟩


theorem sqWord_cons (a : ℕ) (w : List ℕ) : sqWord (a::w) = Sq a * sqWord w := rfl

theorem sqWord_append (p w : List ℕ) : sqWord (p++w) = sqWord p * sqWord w := by
  simp [sqWord]

abbrev AdWords := {J : List ℕ // Admissible J}

def good (t k : ℕ) : Set AdWords := {J | J.val.length = k → t ≤ J.val.getLast?.getD 0}

theorem sq0_image {A : Type} [Ring A] [Algebra F A] (φ : WordAlgebra →ₐ[F] A)
    (hφ : ademIdeal ≤ TwoSidedIdeal.ker φ) : φ (Sq 0) = 1 := by
  have hs : Sq 0 - 1 ∈ ademIdeal := TwoSidedIdeal.subset_span (Set.mem_union_left _ rfl)
  simpa [sub_eq_zero] using (TwoSidedIdeal.mem_ker φ).mp (hφ hs)

theorem replicate_image {A : Type} [Ring A] [Algebra F A] (φ : WordAlgebra →ₐ[F] A)
    (hφ : ademIdeal ≤ TwoSidedIdeal.ker φ) (r : ℕ) : φ (sqWord (List.replicate r 0)) = 1 := by
  induction r with
  | zero => simp [sqWord]
  | succ r ih => simp [List.replicate_succ, sqWord_cons, sq0_image φ hφ, ih]

theorem adem_image {A : Type} [Ring A] [Algebra F A] (φ : WordAlgebra →ₐ[F] A)
    (hφ : ademIdeal ≤ TwoSidedIdeal.ker φ) {a b : ℕ} (hab : a < 2*b) :
    φ (Sq a) * φ (Sq b) = ∑ j ∈ Finset.range (a/2+1),
      (↑((b-j-1).choose (a-2*j)) : F) • (φ (Sq (a+b-j)) * φ (Sq j)) := by
  have hr : ademRelation a b ∈ ademIdeal :=
    TwoSidedIdeal.subset_span (Set.mem_union_right _ ⟨a,b,hab,rfl⟩)
  simpa [ademRelation, sub_eq_zero] using (TwoSidedIdeal.mem_ker φ).mp (hφ hr)

theorem normalized_span {A : Type} [Ring A] [Algebra F A] (φ : WordAlgebra →ₐ[F] A)
    (hφ : ademIdeal ≤ TwoSidedIdeal.ker φ) {t k : ℕ} (ht : 0 < t) (hk : 0 < k)
    (w : List ℕ) (hw : w.length = k+1) (hlow : lowCount t w ≤ 1) :
    φ (sqWord w) ∈ Submodule.span F ((fun J : AdWords => φ (sqWord J.val)) '' good t k) := by
  let M := Submodule.span F ((fun J : AdWords => φ (sqWord J.val)) '' good t k)
  change φ (sqWord w) ∈ M
  induction hm : weight w using Nat.strong_induction_on generalizing w with
  | h m ih =>
    by_cases hc : w.IsChain (fun a b => 2*b ≤ a)
    · obtain ⟨J,r,hJ,hadm⟩ := chain_split w hc
      subst w
      rw [sqWord_append, map_mul, replicate_image φ hφ, mul_one]
      apply Submodule.subset_span
      exact ⟨⟨J,hadm⟩, (fun hjl => lowCount_chain_last ht hk hw hlow hjl), rfl⟩
    · obtain ⟨p,a,b,s,rfl,hab⟩ := nonchain_split w hc
      have hexpand : φ (sqWord (p ++ a :: b :: s)) =
          ∑ j ∈ Finset.range (a/2+1), (↑((b-j-1).choose (a-2*j)) : F) •
            φ (sqWord (p ++ (a+b-j) :: j :: s)) := by
        simp only [sqWord_append, sqWord_cons, map_mul]
        rw [← mul_assoc (φ (Sq a)), adem_image φ hφ hab, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [smul_mul_assoc, mul_smul_comm, mul_assoc]
      rw [hexpand]
      apply Submodule.sum_mem
      intro j hj
      rw [Finset.mem_range] at hj
      by_cases hd : a - 2*j ≤ b-j-1
      · have he : a+b-j+j = a+b := by omega
        apply M.smul_mem _
        exact ih _ (hm ▸ weight_lt p s he (by omega)) _ (by simpa using hw)
          (le_trans (lowCount_le p s t he (by omega) (by omega) hab) hlow) rfl
      · rw [Nat.choose_eq_zero_of_lt (by omega : b-j-1 < a-2*j), Nat.cast_zero, zero_smul]
        exact M.zero_mem


open S_mo_497814
open Polynomial
open scoped Polynomial

abbrev Pol (ι : Type) := MvPolynomial ι F

noncomputable def total (ι : Type) : Pol ι →ₐ[F] (Pol ι)[X] :=
  MvPolynomial.aeval (fun i => C (MvPolynomial.X i) + C (MvPolynomial.X i ^ 2) * X)

theorem total_X {ι : Type} (i : ι) :
    total ι (MvPolynomial.X i) = C (MvPolynomial.X i) + C (MvPolynomial.X i ^ 2) * X := by
  simp [total]

theorem total_C (ι : Type) (r : F) : total ι (MvPolynomial.C r) = C (MvPolynomial.C r) := by
  change total ι (algebraMap F (Pol ι) r) = _
  exact (total ι).commutes r

noncomputable def sqOp {ι : Type} (n : ℕ) : Module.End F (Pol ι) :=
  ((lcoeff (Pol ι) n).restrictScalars F).comp (total ι).toLinearMap

theorem sqOp_apply {ι : Type} (n : ℕ) (x : Pol ι) : sqOp n x = (total ι x).coeff n := rfl

theorem sqOp_zero (ι : Type) : sqOp (ι := ι) 0 = 1 := by
  have h : (Polynomial.evalRingHom (0 : Pol ι)).comp (total ι).toRingHom = RingHom.id (Pol ι) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [total_C]
    · intro i
      simp [total_X]
  apply LinearMap.ext
  intro x
  have hx := DFunLike.congr_fun h x
  simpa [sqOp_apply, Polynomial.coeff_zero_eq_eval_zero] using hx

/-- Substitute the two combinations of parameters that occur in successive total squares. -/
noncomputable def pairMap {R : Type} [CommRing R] : R[X][X] →+* R[X][X] :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) (X + C X))
    (C (X ^ 2) * X)

noncomputable def compressed (ι : Type) : Pol ι →ₐ[F] (Pol ι)[X][X] :=
  MvPolynomial.aeval fun i => C (C (MvPolynomial.X i)) +
    C (C (MvPolynomial.X i ^ 2) * X) + C (C (MvPolynomial.X i ^ 4)) * X

theorem compressed_C (ι : Type) (r : F) : compressed ι (MvPolynomial.C r) = C (C (MvPolynomial.C r)) := by
  change compressed ι (algebraMap F (Pol ι) r) = _
  exact (compressed ι).commutes r

theorem pairMap_C_C {R : Type} [CommRing R] (r : R) :
    pairMap (C (C r)) = C (C r) := by
  simp only [pairMap, Polynomial.coe_eval₂RingHom, eval₂_C, RingHom.comp_apply]

theorem pairMap_C_X {R : Type} [CommRing R] :
    pairMap (C (X : R[X])) = X + C X := by
  simp only [pairMap, Polynomial.coe_eval₂RingHom, eval₂_C, eval₂_X]

theorem pairMap_X {R : Type} [CommRing R] :
    pairMap (X : R[X][X]) = C (X^2) * X := by
  simp only [pairMap, Polynomial.coe_eval₂RingHom, eval₂_X]

theorem total_twice (ι : Type) :
    (Polynomial.mapRingHom (total ι).toRingHom).comp (total ι).toRingHom =
      pairMap.comp (compressed ι).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change (total ι (MvPolynomial.C r)).map (total ι).toRingHom = pairMap (compressed ι (MvPolynomial.C r))
    rw [total_C, Polynomial.map_C, compressed_C, pairMap_C_C]
    exact congrArg C (total_C ι r)
  · intro i
    have he : compressed ι (MvPolynomial.X i) = C (C (MvPolynomial.X i)) +
        C (C (MvPolynomial.X i ^ 2) * X) + C (C (MvPolynomial.X i ^ 4)) * X := by
      simp [compressed]
    have hsq (x : Pol ι) : (C x + C (x^2) * X)^2 = C (x^2) + C (x^4) * X^2 := by
      rw [add_pow_char _ _ 2, mul_pow, ← map_pow, ← map_pow, ← pow_mul]
    change (total ι (MvPolynomial.X i)).map (total ι).toRingHom = pairMap (compressed ι (MvPolynomial.X i))
    rw [total_X, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X, he]
    rw [map_pow (total ι).toRingHom (MvPolynomial.X i) 2]
    change C (total ι (MvPolynomial.X i)) + C ((total ι (MvPolynomial.X i))^2) * X = _
    rw [total_X, hsq]
    simp only [map_add, map_mul, pairMap_C_C, pairMap_C_X, pairMap_X]
    ring

def pairScalar (d e a b : ℕ) : F :=
  if e ≤ b ∧ 2*e ≤ a ∧ a+b = d+3*e then ↑(d.choose (b-e)) else 0

theorem pairScalar_adem (d e a b : ℕ) (hab : a < 2*b) :
    pairScalar d e a b = ∑ j ∈ Finset.range (a/2+1),
      (↑((b-j-1).choose (a-2*j)) : F) * pairScalar d e (a+b-j) j := by
  have hsum (j : ℕ) (hj : j ∈ Finset.range (a/2+1)) : a+b-j+j = a+b := by
    rw [Finset.mem_range] at hj
    omega
  by_cases htot : a+b = d+3*e
  · by_cases he : 2*e ≤ a
    · have heb : e ≤ b := by omega
      have hR : a/2+1 = e + ((a-2*e)/2+1) := by omega
      rw [pairScalar, if_pos ⟨heb,he,htot⟩, hR, Finset.sum_range_add]
      have hz : (∑ j ∈ Finset.range e, (↑((b-j-1).choose (a-2*j)) : F) * pairScalar d e (a+b-j) j) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_range] at hj
        rw [pairScalar, if_neg (by omega), mul_zero]
      rw [hz, zero_add]
      have hd : (a-2*e) + (b-e) = d := by omega
      rw [← hd, ← plainAdem (a-2*e) (b-e) (by omega)]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [pairScalar, if_pos (by omega), show e+j-e = j by omega,
        show b-(e+j)-1 = b-e-j-1 by omega, show a-2*(e+j) = a-2*e-2*j by omega, mul_comm]
    · rw [pairScalar, if_neg (by omega)]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      rw [pairScalar, if_neg (by omega), mul_zero]
  · rw [pairScalar, if_neg (by tauto)]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    rw [pairScalar, if_neg (by have := hsum j hj; omega), mul_zero]

theorem pairMap_coeff {R : Type} [CommRing R] [Algebra F R] (a b d e : ℕ) (r : R) :
    ((pairMap (monomial e (monomial d r))).coeff b).coeff a =
      algebraMap F R (pairScalar d e a b) * r := by
  have hrep : pairMap (monomial e (monomial d r)) =
      C (C r) * (X + C X)^d * C (X^(2*e)) * X^e := by
    simp only [pairMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, RingHom.comp_apply,
      mul_pow, ← map_pow, ← pow_mul, mul_assoc] <;> ac_rfl
  rw [hrep, show C (C r) * (X + C X)^d * C (X^(2*e)) =
      C (C r * X^(2*e)) * (X + C X)^d by rw [map_mul]; ac_rfl,
    coeff_mul_X_pow', pairScalar]
  by_cases hb : e ≤ b
  · rw [if_pos hb, coeff_C_mul, coeff_X_add_C_pow]
    by_cases hbd : b-e ≤ d
    · have hinner : C r * X ^ (2 * e) * (X ^ (d - (b - e)) * (↑(d.choose (b-e)) : R[X])) =
        C (r * ↑(d.choose (b-e))) * X ^ (2*e + (d-(b-e))) := by
        rw [map_mul, pow_add, map_natCast]
        ac_rfl
      rw [hinner, C_mul_X_pow_eq_monomial, coeff_monomial]
      by_cases hi : 2*e + (d-(b-e)) = a
      · rw [if_pos hi, if_pos (by omega), map_natCast, mul_comm]
      · rw [if_neg hi, if_neg (by omega), map_zero, zero_mul]
    · rw [Nat.choose_eq_zero_of_lt (by omega : d < b-e), if_neg (by omega)]
      simp
  · rw [if_neg hb, if_neg (by omega), coeff_zero, map_zero, zero_mul]

theorem pairMap_adem {R : Type} [CommRing R] [Algebra F R] (a b : ℕ) (hab : a < 2*b) (p : R[X][X]) :
    ((pairMap p).coeff b).coeff a = ∑ j ∈ Finset.range (a/2+1),
      (↑((b-j-1).choose (a-2*j)) : R) * ((pairMap p).coeff j).coeff (a+b-j) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | monomial e p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
    | monomial d r =>
      simp only [pairMap_coeff]
      rw [show algebraMap F R (pairScalar d e a b) =
          ∑ j ∈ Finset.range (a/2+1), ↑((b-j-1).choose (a-2*j)) * algebraMap F R (pairScalar d e (a+b-j) j) by
        rw [pairScalar_adem d e a b hab, map_sum]
        simp [map_mul, mul_comm]]
      rw [Finset.sum_mul]
      simp only [mul_assoc]

theorem sqOp_adem (ι : Type) (a b : ℕ) (hab : a < 2*b) :
    sqOp (ι := ι) a * sqOp b = ∑ j ∈ Finset.range (a/2+1),
      (↑((b-j-1).choose (a-2*j)) : F) • (sqOp (a+b-j) * sqOp j) := by
  have h (p : Pol ι) (a b : ℕ) : ((sqOp (ι := ι) a * sqOp b) : Module.End F (Pol ι)) p =
      ((pairMap (compressed ι p)).coeff b).coeff a := by
    have he : (total ι p).map (total ι).toRingHom = pairMap (compressed ι p) :=
      DFunLike.congr_fun (total_twice ι) p
    rw [← he]
    simp only [Module.End.mul_apply, sqOp_apply, coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  apply LinearMap.ext
  intro p
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, h]
  simpa only [Algebra.smul_def, map_natCast] using (pairMap_adem a b hab (compressed ι p))

noncomputable def action (ι : Type) : WordAlgebra →ₐ[F] Module.End F (Pol ι) :=
  FreeAlgebra.lift F (sqOp (ι := ι))

theorem action_Sq (ι : Type) (a : ℕ) : action ι (Sq a) = sqOp (ι := ι) a :=
  FreeAlgebra.lift_ι_apply _ _

theorem action_ideal (ι : Type) : ademIdeal ≤ TwoSidedIdeal.ker (action ι) := by
  apply TwoSidedIdeal.span_le.mpr
  intro r hr
  apply (TwoSidedIdeal.mem_ker _).mpr
  rcases (show r = Sq 0 - 1 ∨ ∃ a b : ℕ, a < 2*b ∧ r = ademRelation a b from hr) with rfl | ⟨a,b,hab,rfl⟩
  · rw [map_sub, map_one, action_Sq, sqOp_zero, sub_self]
  · rw [ademRelation, map_sub, map_mul, action_Sq, action_Sq, sqOp_adem ι a b hab, map_sum]
    simp only [map_smul, map_mul, action_Sq, sub_self]

section Steps
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def profile (u : ι → ℕ) : Pol ι := ∏ i, MvPolynomial.X i ^ 2^(u i)

def advance (u : ι → ℕ) (s : Finset ι) : ι → ℕ := fun i => u i + if i ∈ s then 1 else 0

def cost (u : ι → ℕ) (s : Finset ι) : ℕ := ∑ i ∈ s, 2^(u i)

noncomputable def profileCoeff (v : ι → ℕ) : Pol ι →ₗ[F] F :=
  MvPolynomial.lcoeff F (Finsupp.equivFunOnFinite.symm (fun i => 2^(v i)))

theorem profile_eq_monomial (u : ι → ℕ) : profile u =
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => 2^(u i))) (1 : F) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)] <;> rfl

theorem profileCoeff_profile (u v : ι → ℕ) : profileCoeff v (profile u) = if u = v then 1 else 0 := by
  rw [profile_eq_monomial]
  change MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun i => 2^(v i)))
    (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => 2^(u i))) (1 : F)) = _
  rw [MvPolynomial.coeff_monomial]
  by_cases huv : u = v
  · subst v
    simp
  · have hn : Finsupp.equivFunOnFinite.symm (fun i => 2^(u i)) ≠
        Finsupp.equivFunOnFinite.symm (fun i => 2^(v i)) := by
      intro he
      have h := (Finsupp.equivFunOnFinite (α := ι) (M := ℕ)).symm.injective he
      apply huv
      funext i
      exact (Nat.pow_right_injective (by decide : (2:ℕ) ≤ 2)) (congrFun h i)
    simp only [if_neg hn, if_neg huv]

theorem total_profile (u : ι → ℕ) : total ι (profile u) =
    ∑ s ∈ (Finset.univ : Finset ι).powerset, C (profile (advance u s)) * X^(cost u s) := by
  classical
  calc
    _ = ∏ i, (C (MvPolynomial.X i ^ 2^((u i)+1)) * X^(2^(u i)) + C (MvPolynomial.X i ^ 2^(u i))) := by
      rw [profile, map_prod]
      apply Finset.prod_congr rfl
      intro i hi
      rw [map_pow, total_X, add_pow_char_pow _ _ 2, add_comm, mul_pow, ← map_pow, ← map_pow, ← pow_mul, pow_succ' 2]
    _ = _ := by
      rw [Finset.prod_add]
      apply Finset.sum_congr rfl
      intro s hs
      simp only [Finset.prod_mul_distrib, ← map_prod, ← Finset.prod_pow_eq_pow_sum, cost]
      rw [mul_right_comm, ← map_mul]
      congr 2
      rw [profile, ← Finset.prod_sdiff (Finset.subset_univ s)]
      refine (mul_comm _ _).trans ?_
      congr 1
      · apply Finset.prod_congr rfl
        intro i hi
        simp [advance, (Finset.mem_sdiff.mp hi).2]
      · apply Finset.prod_congr rfl
        intro i hi
        simp [advance, hi]

theorem sqOp_profile (n : ℕ) (u : ι → ℕ) : sqOp n (profile u) =
    ∑ s ∈ (Finset.univ : Finset ι).powerset, if cost u s = n then profile (advance u s) else 0 := by
  rw [sqOp_apply, total_profile]
  simp only [finsetSum_coeff, C_mul_X_pow_eq_monomial, coeff_monomial]

end Steps

section Triangle
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def wordCoeff (w : List ℕ) (u v : ι → ℕ) : F :=
  profileCoeff v (action ι (sqWord w) (profile u))

theorem wordCoeff_append (w : List ℕ) (n : ℕ) (u v : ι → ℕ) :
    wordCoeff (w++[n]) u v = ∑ s ∈ (Finset.univ : Finset ι).powerset,
      if cost u s = n then wordCoeff w (advance u s) v else 0 := by
  unfold wordCoeff
  rw [sqWord_append, map_mul, show sqWord [n] = Sq n by simp [sqWord], action_Sq,
    Module.End.mul_apply, sqOp_profile, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  split_ifs <;> simp

theorem wordCoeff_gap (w : List ℕ) (u v : ι → ℕ) (i : ι) (h : u i + w.length < v i) :
    wordCoeff w u v = 0 := by
  induction w using List.reverseRecOn generalizing u with
  | nil =>
    have hn : u ≠ v := fun huv => by simp_all
    simpa [wordCoeff, sqWord, profileCoeff_profile, hn]
  | append_singleton w n ih =>
    rw [wordCoeff_append]
    apply Finset.sum_eq_zero
    intro s hs
    split_ifs
    · apply ih
      simp only [advance, List.length_append, List.length_singleton] at h ⊢
      split <;> omega
    · rfl

def start (v : ι → ℕ) (m : ℕ) : ι → ℕ := fun i => v i - m

def forced (v : ι → ℕ) (m : ℕ) : Finset ι := Finset.univ.filter (fun i => m ≤ v i)

theorem advance_forced (v : ι → ℕ) (m : ℕ) :
    advance (start v (m+1)) (forced v (m+1)) = start v m := by
  ext i
  simp only [advance, start, forced, Finset.mem_filter, Finset.mem_univ, true_and]
  split <;> omega

def schedule (v : ι → ℕ) : ℕ → List ℕ
  | 0 => []
  | m+1 => cost (start v (m+1)) (forced v (m+1)) :: schedule v m

/-- The minimal degree compatible with the target height uses exactly the forced variables. -/
theorem wordCoeff_stage (w : List ℕ) (n : ℕ) (v : ι → ℕ)
    (hn : n ≤ cost (start v (w.length+1)) (forced v (w.length+1))) :
    wordCoeff (w++[n]) (start v (w.length+1)) v =
      if n = cost (start v (w.length+1)) (forced v (w.length+1))
      then wordCoeff w (start v w.length) v else 0 := by
  let u := start v (w.length+1)
  let f := forced v (w.length+1)
  change n ≤ cost u f at hn
  rw [wordCoeff_append]
  change (∑ s ∈ (Finset.univ : Finset ι).powerset,
      if cost u s = n then wordCoeff w (advance u s) v else 0) = _
  rw [Finset.sum_eq_single_of_mem f (Finset.mem_powerset.mpr (Finset.subset_univ f))]
  · rw [advance_forced]
    by_cases h : n = cost u f <;> simp [h, eq_comm, u, f] at *
  · intro s hs hsf
    by_cases he : cost u s = n
    · rw [if_pos he]
      by_cases hf : f ⊆ s
      · have hlt : cost u f < cost u s := by
          have hnot : ¬ s ⊆ f := fun hh => hsf (Finset.Subset.antisymm hh hf)
          have ht : ∃ i ∈ s, i ∉ f := by
            by_contra! hh
            exact hnot hh
          obtain ⟨i, his, hif⟩ := ht
          exact Finset.sum_lt_sum_of_subset hf his hif (by positivity : 0 < 2^(u i)) (fun _ _ _ => Nat.zero_le _)
        omega
      · have hbad : ∃ i ∈ f, i ∉ s := by
          by_contra! h
          exact hf h
        obtain ⟨i, hif, his⟩ := hbad
        apply wordCoeff_gap w _ _ i
        have hi : w.length+1 ≤ v i := (Finset.mem_filter.mp hif).2
        simp only [advance, his, if_false, add_zero, u, start]
        omega
    · rw [if_neg he]

theorem lex_cons_cases {a b : ℕ} {w v : List ℕ}
    (h : a::w = b::v ∨ List.Lex (· < ·) (a::w) (b::v)) :
    a < b ∨ (a = b ∧ (w=v ∨ List.Lex (· < ·) w v)) := by
  rcases h with h | h
  · obtain ⟨ha, hw⟩ := List.cons.inj h
    exact Or.inr ⟨ha,Or.inl hw⟩
  · cases h with
    | rel hr => exact Or.inl hr
    | cons h => exact Or.inr ⟨rfl,Or.inr h⟩

theorem wordCoeff_triangle (w : List ℕ) (v : ι → ℕ)
    (h : w.reverse = schedule v w.length ∨ List.Lex (· < ·) w.reverse (schedule v w.length)) :
    wordCoeff w (start v w.length) v = if w.reverse = schedule v w.length then 1 else 0 := by
  induction w using List.reverseRecOn with
  | nil =>
    have hz : start v 0 = v := funext fun i => Nat.sub_zero _
    simp [wordCoeff, sqWord, profileCoeff_profile, hz, schedule]
  | append_singleton w n ih =>
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.length_append, List.length_singleton, schedule] at h ⊢
    rcases lex_cons_cases h with hn | ⟨hn, hw⟩
    · rw [wordCoeff_stage _ _ _ (le_of_lt hn), if_neg (ne_of_lt hn), if_neg]
      exact fun hh => (ne_of_lt hn) (List.cons.inj hh).1
    · subst n
      rw [wordCoeff_stage _ _ _ le_rfl, if_pos rfl, ih hw]
      simp only [List.cons.injEq, true_and]

end Triangle

/-- Allocate variables according to the differences between successive admissible degrees. -/
def heights : List ℕ → List ℕ
  | [] => []
  | a::w => List.replicate (a - 2*(w.head?.getD 0)) 1 ++ (heights w).map (· + 1)

def heightCost (w : List ℕ) (m : ℕ) : ℕ :=
  (w.map (fun h => if m ≤ h then 2^(h-m) else 0)).sum

theorem heightCost_append (w v : List ℕ) (m : ℕ) : heightCost (w++v) m = heightCost w m + heightCost v m := by
  simp [heightCost]

theorem heightCost_shift (w : List ℕ) (m : ℕ) : heightCost (w.map (· + 1)) (m+1) = heightCost w m := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change ((if m+1 ≤ a+1 then 2^(a+1-(m+1)) else 0) + heightCost (w.map (· + 1)) (m+1)) =
      (if m ≤ a then 2^(a-m) else 0) + heightCost w m
    rw [ih]
    congr 1
    by_cases hm : m ≤ a
    · rw [if_pos (by omega), if_pos hm, show a+1-(m+1) = a-m by omega]
    · rw [if_neg (by omega), if_neg hm]

theorem heights_pos (w : List ℕ) : ∀ a ∈ heights w, 0 < a := by
  cases w with
  | nil => simp [heights]
  | cons b w => simp [heights, List.mem_append, List.mem_replicate]; omega

theorem heightCost_double (w : List ℕ) (h : ∀ a ∈ w, 0 < a) :
    heightCost (w.map (· + 1)) 1 = 2 * heightCost w 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha := h a (by simp)
    change (if 1 ≤ a+1 then 2^(a+1-1) else 0) + heightCost (w.map (· + 1)) 1 =
      2 * ((if 1 ≤ a then 2^(a-1) else 0) + heightCost w 1)
    have hp : 2^a = 2 * 2^(a-1) := by
      calc
        _ = 2^(a-1+1) := congrArg (fun n : ℕ => 2^n) (by omega)
        _ = _ := pow_succ' _ _
    rw [if_pos (by omega), if_pos (by omega), ih (fun b hb => h b (by simp [hb])),
      show a+1-1 = a by omega, hp, Nat.mul_add]

theorem heightCost_one (w : List ℕ) (hc : w.IsChain (fun a b => 2*b ≤ a)) :
    heightCost (heights w) 1 = w.head?.getD 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hh : 2*w.head?.getD 0 ≤ a := by
      cases w with
      | nil => simp
      | cons b w => exact hc.rel_head
    rw [heights, heightCost_append, heightCost_double _ (heights_pos w), ih hc.tail]
    have hg : heightCost (List.replicate (a-2*w.head?.getD 0) 1) 1 = a-2*w.head?.getD 0 := by
      simp [heightCost, List.sum_replicate]
    rw [hg]
    change a - 2*w.head?.getD 0 + 2*w.head?.getD 0 = a
    omega

theorem heightCost_eq_get (w : List ℕ) (hc : w.IsChain (fun a b => 2*b ≤ a))
    (i : ℕ) (hi : i < w.length) : heightCost (heights w) (i+1) = w[i] := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a w ih =>
    cases i with
    | zero => exact heightCost_one _ hc
    | succ i =>
      rw [heights, heightCost_append, heightCost_shift]
      have hz : heightCost (List.replicate (a-2*w.head?.getD 0) 1) (i+1+1) = 0 := by
        simp [heightCost, List.sum_replicate]
      rw [hz, zero_add]
      exact ih hc.tail i (by simpa using hi)

theorem cost_toList (w : List ℕ) (m : ℕ) :
    cost (start (fun i : Fin w.length => w[i]) m) (forced (fun i : Fin w.length => w[i]) m) = heightCost w m := by
  unfold cost forced start heightCost
  rw [Finset.sum_filter]
  let f (h : ℕ) := if m ≤ h then (2:ℕ)^(h-m) else 0
  change (∑ i : Fin w.length, (f ∘ w.get) i) = (w.map f).sum
  calc
    _ = (List.ofFn (f ∘ w.get)).sum := (List.sum_ofFn (f := f ∘ w.get)).symm
    _ = _ := by rw [← List.map_ofFn (f := w.get) (g := f), List.ofFn_get]

theorem schedule_length {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℕ) (m : ℕ) :
    (schedule v m).length = m := by
  induction m <;> simp [schedule, *]

theorem schedule_get {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℕ) (m i : ℕ) (h : i < (schedule v m).length) :
    (schedule v m)[i] = cost (start v (m-i)) (forced v (m-i)) := by
  induction m generalizing i with
  | zero => simp [schedule] at h
  | succ m ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [schedule, List.getElem_cons_succ, Nat.succ_sub_succ_eq_sub]
      exact ih i (by simpa [schedule] using h)

theorem schedule_heights (w : List ℕ) (hc : w.IsChain (fun a b => 2*b ≤ a)) :
    schedule (fun i : Fin (heights w).length => (heights w)[i]) w.length = w.reverse := by
  apply List.ext_getElem
  · simp [schedule_length]
  · intro i h1 h2
    rw [schedule_get, cost_toList, List.getElem_reverse]
    have hh : w.length - 1 - i + 1 = w.length - i := by simp only [List.length_reverse] at h2; omega
    rw [← hh]
    exact heightCost_eq_get w hc _ (by simp only [List.length_reverse] at h2; omega)

abbrev EndFamily := (d : ℕ) → Module.End F (Pol (Fin d))

noncomputable def allActions : WordAlgebra →ₐ[F] EndFamily where
  toFun x d := action (Fin d) x
  map_one' := funext fun d => map_one (action (Fin d))
  map_mul' x y := funext fun d => map_mul (action (Fin d)) x y
  map_zero' := funext fun d => map_zero (action (Fin d))
  map_add' x y := funext fun d => map_add (action (Fin d)) x y
  commutes' r := funext fun d => (action (Fin d)).commutes r

theorem allActions_ideal : ademIdeal ≤ TwoSidedIdeal.ker allActions := by
  intro x hx
  apply (TwoSidedIdeal.mem_ker _).mpr
  funext d
  exact (TwoSidedIdeal.mem_ker _).mp (action_ideal (Fin d) hx)

theorem lex_trichotomy_nat (a b : List ℕ) :
    List.Lex (· < ·) a b ∨ a = b ∨ List.Lex (· < ·) b a := by
  induction a generalizing b with
  | nil => cases b; exact Or.inr (Or.inl rfl); exact Or.inl List.Lex.nil
  | cons a w ih =>
    cases b with
    | nil => exact Or.inr (Or.inr List.Lex.nil)
    | cons b v =>
      rcases lt_trichotomy a b with h | rfl | h
      · exact Or.inl (List.Lex.rel h)
      · rcases ih v with h | rfl | h
        · exact Or.inl (List.Lex.cons h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (List.Lex.cons h))
      · exact Or.inr (Or.inr (List.Lex.rel h))

theorem lex_trans_nat {a b c : List ℕ} (hab : List.Lex (· < ·) a b) (hbc : List.Lex (· < ·) b c) :
    List.Lex (· < ·) a c := by
  induction hab generalizing c with
  | nil => cases hbc <;> exact List.Lex.nil
  | rel hab =>
    cases hbc with
    | rel hbc => exact List.Lex.rel (lt_trans hab hbc)
    | cons _ => exact List.Lex.rel hab
  | cons hab ih =>
    cases hbc with
    | rel hbc => exact List.Lex.rel hbc
    | cons hbc => exact List.Lex.cons (ih hbc)

theorem lex_max {α : Type} (s : Finset α) (f : α → List ℕ) (hs : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, f y = f x ∨ List.Lex (· < ·) (f y) (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert x s hxs ih =>
    by_cases hs' : s.Nonempty
    · obtain ⟨z,hz,hmax⟩ := ih hs'
      rcases lex_trichotomy_nat (f x) (f z) with hx | he | hzlt
      · refine ⟨z,Finset.mem_insert_of_mem hz,fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Or.inr hx
        · exact hmax y hy
      · refine ⟨z,Finset.mem_insert_of_mem hz,fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Or.inl he
        · exact hmax y hy
      · refine ⟨x,Finset.mem_insert_self _ _,fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Or.inl rfl
        · rcases hmax y hy with he | hl
          · exact Or.inr (he.symm ▸ hzlt)
          · exact Or.inr (lex_trans_nat hl hzlt)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs']
      refine ⟨x,by simp,?_⟩
      intro y hy
      have : y = x := by simpa using hy
      subst y
      exact Or.inl rfl

theorem pad_short_lex (w v : List ℕ) (hv : Admissible v) (hl : w.length < v.length) :
    List.Lex (· < ·) (w ++ List.replicate (v.length-w.length) 0).reverse v.reverse := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show v.length-w.length ≠ 0 by omega)
  rw [List.reverse_append, hr, List.reverse_replicate, List.replicate_succ, List.cons_append]
  cases he : v.reverse with
  | nil => have h := congrArg List.length he; simp only [List.length_reverse, List.length_nil] at h; omega
  | cons a v' =>
    apply List.Lex.rel
    apply hv.1
    rw [← List.mem_reverse, he]
    simp

theorem allActions_independent : LinearIndependent F (fun J : AdWords => allActions (sqWord J.val)) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c hsum J hJ
  by_contra hJc
  let active := s.filter (fun W => c W ≠ 0)
  have hactive : active.Nonempty := ⟨J,Finset.mem_filter.mpr ⟨hJ,hJc⟩⟩
  obtain ⟨K,hKa,hKmax⟩ := Finset.exists_max_image active (fun W => W.val.length) hactive
  let sameLength := active.filter (fun W => W.val.length = K.val.length)
  have hsame : sameLength.Nonempty := ⟨K,Finset.mem_filter.mpr ⟨hKa,rfl⟩⟩
  obtain ⟨W,hWs,hWmax⟩ := lex_max sameLength (fun W => W.val.reverse) hsame
  obtain ⟨hWa,hWK⟩ := Finset.mem_filter.mp hWs
  obtain ⟨hW,hWc⟩ := Finset.mem_filter.mp hWa
  let d := (heights W.val).length
  let v : Fin d → ℕ := fun i => (heights W.val)[i]
  let u := start v W.val.length
  let L : EndFamily →ₗ[F] F :=
    { toFun := fun f => profileCoeff v (f d (profile u))
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have htest (Y : AdWords) : L (allActions (sqWord Y.val)) = wordCoeff Y.val u v := rfl
  have hsched : schedule v W.val.length = W.val.reverse := schedule_heights W.val W.property.2
  have hwnz : L (allActions (sqWord W.val)) = 1 := by
    rw [htest, wordCoeff_triangle _ _ (Or.inl hsched.symm), if_pos hsched.symm]
  have hother (Y : AdWords) (hY : Y ∈ active) (hYW : Y ≠ W) : L (allActions (sqWord Y.val)) = 0 := by
    rw [htest]
    have hle : Y.val.length ≤ W.val.length := hWK ▸ hKmax _ hY
    let w := Y.val ++ List.replicate (W.val.length-Y.val.length) 0
    have hwlen : w.length = W.val.length := by simp [w]; omega
    have hwtest : wordCoeff w u v = wordCoeff Y.val u v := by
      unfold wordCoeff w
      rw [sqWord_append, map_mul, replicate_image _ (action_ideal (Fin d)), mul_one]
    have hlt : List.Lex (· < ·) w.reverse W.val.reverse := by
      by_cases he : Y.val.length = W.val.length
      · have hh : Y ∈ sameLength := Finset.mem_filter.mpr ⟨hY, he.trans hWK⟩
        rcases hWmax _ hh with hyn | hyn
        · exfalso
          exact hYW (Subtype.ext (List.reverse_injective hyn))
        · simpa [w, he] using hyn
      · exact pad_short_lex _ _ W.property (lt_of_le_of_ne hle he)
    have hlex : List.Lex (· < ·) w.reverse (schedule v w.length) := by rwa [hwlen, hsched]
    have ht := wordCoeff_triangle w v (Or.inr hlex)
    have hne : w.reverse ≠ schedule v w.length := by
      intro he
      rw [← he] at hlex
      exact List.lex_irrefl (fun x : ℕ => Nat.lt_irrefl x) _ hlex
    rw [if_neg hne] at ht
    rw [hwlen] at ht
    change wordCoeff w u v = 0 at ht
    rwa [hwtest] at ht
  have hc := congrArg L hsum
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hc
  rw [Finset.sum_eq_single_of_mem W hW] at hc
  · rw [hwnz, mul_one] at hc
    exact hWc hc
  · intro Y hY hYW
    by_cases he : c Y = 0
    · simp [he]
    · rw [hother Y (Finset.mem_filter.mpr ⟨hY,he⟩) hYW, mul_zero]

end OMA.Mo497814

open OMA.S_mo_497814 OMA.Mo497814
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_497814.main := by
  classical
  intro n I support hn hI hS hex J hJ hlen
  let t := I.getLast?.getD 0
  let k := I.length
  have hk : 0 < k := List.length_pos_iff.mpr hn
  have ht : 0 < t := by
    cases he : I.getLast? with
    | none => exact (hn (List.getLast?_eq_none_iff.mp he)).elim
    | some a =>
      have ha : a ∈ I := getLast_mem_of_eq he
      simpa [t, he] using hI.1 a ha
  have hgood := normalized_span allActions allActions_ideal ht hk (n::I) rfl (lowCount_start n I hI.2)
  have heq := (TwoSidedIdeal.mem_ker allActions).mp (allActions_ideal hex)
  rw [map_sub, sub_eq_zero, map_sum, ← sqWord_cons] at heq
  rw [heq] at hgood
  by_contra hbad
  let w : AdWords := ⟨J,hS J hJ⟩
  let B : Set AdWords := {v | v ≠ w}
  let V : AdWords → EndFamily := fun v => allActions (sqWord v.val)
  have hsub : good t k ⊆ B := by
    intro W hW hEq
    change W = w at hEq
    subst W
    exact hbad (hW hlen)
  let M := Submodule.span F (V '' B)
  have hall : (∑ Y ∈ support, allActions (sqWord Y)) ∈ M :=
    Submodule.span_mono (Set.image_mono hsub) hgood
  have hrest : (∑ Y ∈ support.erase J, allActions (sqWord Y)) ∈ M := by
    apply Submodule.sum_mem
    intro Y hY
    have hy := Finset.mem_erase.mp hY
    apply Submodule.subset_span
    exact ⟨⟨Y,hS Y hy.2⟩, (fun h => hy.1 (congrArg Subtype.val h)), rfl⟩
  have hw : V w ∈ M := by
    have hz := M.sub_mem hall hrest
    rw [← Finset.sum_erase_add _ _ hJ, add_sub_cancel_left] at hz
    exact hz
  exact (allActions_independent.notMem_span_image (s := B) (x := w) (by simp [B])) hw
