import OMAStatements.S_mo_500282

/-
Dave Benson's update of 2025-09-14 reports Matthew Dyer's affirmative
answer. Benson's comments of 2025-09-12 identify the chambers with total
orders. Only the Lean formalization is this submission's own.
-/
namespace OMA.AffineLengths
open OMA.S_mo_500282 Finset
private abbrev I (k : ℕ) := Fin (k+2)
private abbrev V (k : ℕ) := I k → ℤ
private abbrev N (k : ℕ) : ℤ := ((k+2 : ℕ) : ℤ)

private def q {k} (v : V k) (a b : I k) : ℤ := (v b - v a) / N k

-- Both orientations are counted, so an elementary step has distance two.
private def D {k} (u v : V k) : ℤ := ∑ a, ∑ b, |q v a b - q u a b|

private lemma D_nn {k} (v u : V k) : 0 ≤ D v u := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

private lemma D_self {k} (v : V k) : D v v = 0 := by simp [D]

private lemma D_symm {k} (v u : V k) : D v u = D u v := by
  unfold D
  simp only [abs_sub_comm (q u _ _) (q v _ _)]

private lemma D_triangle {k} (a b c : V k) : D a c ≤ D a b + D b c := by
  unfold D
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => (abs_sub_le (q c i j) (q b i j) (q a i j)).trans_eq (add_comm _ _)

private def affine {k} (t : V k) (s : Equiv.Perm (I k)) (v : V k) (j : I k) := N k * t j + v (s j)

private lemma q_affine {k} (t : V k) (s : Equiv.Perm (I k)) (v : V k) (a b : I k) :
    q (affine t s v) a b = (t b - t a) + q v (s a) (s b) := by
  unfold q affine
  rw [show N k*t b+v (s b)-(N k*t a+v (s a)) = (v (s b)-v (s a))+(t b-t a)*N k by ring,
    Int.add_mul_ediv_right _ _ (by dsimp [N]; omega : N k ≠ 0),add_comm]

private lemma D_affine {k} (t : V k) (s : Equiv.Perm (I k)) (u v : V k) :
    D (affine t s u) (affine t s v) = D u v := by
  unfold D
  simp only [q_affine,add_sub_add_left_eq_sub]
  calc
    _ = ∑ a, ∑ b, |q v (s a) b - q u (s a) b| := by
      apply sum_congr rfl
      intro a _
      exact Equiv.sum_comp s (fun b => |q v (s a) b - q u (s a) b|)
    _ = _ := Equiv.sum_comp s (fun a => ∑ b, |q v a b - q u a b|)

private lemma D_act {k} (w : Weyl k) (u v : V k) : D (act w u) (act w v) = D u v :=
  D_affine w.val.1 w.val.2 u v

private def next {k} (i : I k) : I k := i+1
private def wraps {k} (i : I k) : Prop := i.val+1=k+2
private instance {k} (i : I k) : Decidable (wraps i) := by unfold wraps; infer_instance

private lemma next_val {k} (i : I k) : (next i).val = if wraps i then 0 else i.val+1 := by
  have hi := i.isLt
  have hn : (1 : I k).val = 1 := by rw [Fin.val_one]
  rw [next,Fin.val_add,hn]
  split_ifs with h
  · simp [wraps] at h
    rw [h,Nat.mod_self]
  · apply Nat.mod_eq_of_lt
    unfold wraps at h
    omega

private lemma next_ne {k} (i : I k) : next i ≠ i := by
  intro h
  have e := congrArg Fin.val h
  rw [next_val] at e
  split_ifs at e with hw <;> unfold wraps at * <;> omega

private def shifts {k} (i j : I k) : ℤ :=
  if wraps i then (if j=i then 1 else if j=next i then -1 else 0) else 0

private lemma step_form {k} (i : I k) (v : V k) :
    simpleStep i v = affine (shifts i) (Equiv.swap i (next i)) v := by
  funext j
  by_cases hj : j=i
  · subst j
    simp [simpleStep,affine,shifts,next,wraps,add_comm]
  by_cases hj' : j=next i
  · subst j
    simp [simpleStep,affine,shifts,next,wraps,add_comm]
    split_ifs <;> ring
  have hs := Equiv.swap_apply_of_ne_of_ne hj hj'
  simp only [affine,hs,shifts,if_neg hj,if_neg hj',ite_self,mul_zero,zero_add]
  change j ≠ i+1 at hj'
  simp [simpleStep,hj,hj']

private lemma step_twice {k} (i : I k) (v : V k) : simpleStep i (simpleStep i v) = v := by
  funext j
  have h := next_ne i
  change i+1 ≠ i at h
  by_cases hj : j=i
  · subst j; simp [simpleStep,h]
  by_cases hh : j=i+1
  · subst j; simp [simpleStep,h]
  simp [simpleStep,hj,hh]

private lemma D_step {k} (i : I k) (u v : V k) : D (simpleStep i u) (simpleStep i v) = D u v := by
  simp only [step_form,D_affine]

private lemma q_base {k} (a b : I k) : q (basePoint k) a b = if b < a then -1 else 0 := by
  have ha := a.isLt
  have hb := b.isLt
  unfold q basePoint
  split_ifs with h
  · change b.val < a.val at h
    have hz : ((b.val:ℤ)-a.val+N k) / N k = 0 := Int.ediv_eq_zero_of_lt (by dsimp [N]; omega) (by dsimp [N]; omega)
    calc
      _ = (((b.val:ℤ)-a.val+N k) + (-1)*N k) / N k := by congr 1; ring
      _ = -1 := by rw [Int.add_mul_ediv_right _ _ (by dsimp [N]; omega : N k≠0),hz]; norm_num
  · change ¬ b.val < a.val at h
    exact Int.ediv_eq_zero_of_lt (by omega) (by dsimp [N]; omega)

set_option maxHeartbeats 4000000 in
private lemma step_q {k} (i a b : I k) : q (simpleStep i (basePoint k)) a b =
    q (basePoint k) a b + (if a=i ∧ b=next i then -1 else if a=next i ∧ b=i then 1 else 0) := by
  rw [step_form,q_affine,q_base,q_base]
  have hn := next_ne i
  have hn' := next_val i
  have hi := i.isLt
  have ha := a.isLt
  have hb := b.isLt
  by_cases w : wraps i <;> simp only [w,if_true,if_false] at hn' <;>
    simp only [shifts,w,if_true,if_false,Equiv.swap_apply_def] <;>
    unfold wraps at w <;>
    (by_cases h₁ : a = i <;> by_cases h₂ : a = next i <;>
     by_cases h₃ : b = i <;> by_cases h₄ : b = next i <;>
     simp_all only [ite_true,ite_false,false_and,and_true,and_false,Fin.ext_iff,Fin.lt_def] <;> split_ifs <;> try omega)

private lemma D_base_step {k} (i : I k) : D (basePoint k) (simpleStep i (basePoint k)) = 2 := by
  have hn := next_ne i
  unfold D
  simp only [step_q,add_sub_cancel_left]
  have h (a b : I k) :
      |(if a=i ∧ b=next i then -1 else if a=next i ∧ b=i then 1 else 0 : ℤ)| =
      (if a=i then (if b=next i then 1 else 0) else 0) +
      (if a=next i then (if b=i then 1 else 0) else 0) := by
    by_cases ha : a=i
    · subst a
      by_cases hb : b=next i <;> simp [hn.symm,hb]
    by_cases ha' : a=next i
    · subst a
      by_cases hb : b=i <;> simp [hn,hb]
    simp [ha,ha']
  simp_rw [h]
  simp [sum_add_distrib]

private def regular {k} (v : V k) : Prop := ∀ a b, v a % N k = v b % N k → a = b
private def balanced {k} (v : V k) : Prop := ∑ a,v a = ∑ a,basePoint k a

private lemma base_mod {k} (a : I k) : basePoint k a % N k = a.val := by
  exact Int.emod_eq_of_lt (by unfold basePoint; positivity) (by unfold basePoint; exact_mod_cast a.isLt)

private lemma regular_affine {k} (t : V k) (s : Equiv.Perm (I k)) (v : V k) (hv : regular v) :
    regular (affine t s v) := by
  intro a b h
  simp [affine,Int.add_emod] at h
  exact s.injective (hv _ _ h)

private lemma balanced_affine {k} (t : V k) (ht : ∑ i,t i = 0) (s : Equiv.Perm (I k)) (v : V k) (hv : balanced v) :
    balanced (affine t s v) := by
  unfold balanced affine
  rw [sum_add_distrib,← mul_sum,ht,mul_zero,zero_add,Equiv.sum_comp]
  exact hv

private lemma shifts_sum {k} (i : I k) : ∑ j,shifts i j = 0 := by
  have hn := next_ne i
  have h (j : I k) : shifts i j = if wraps i then
      ((if j=i then 1 else 0) - (if j=next i then 1 else 0)) else 0 := by
    unfold shifts
    split_ifs <;> simp_all
  simp_rw [h]
  split_ifs <;> simp [sum_sub_distrib]

private lemma regular_act {k} (w : Weyl k) : regular (act w (basePoint k)) := by
  apply regular_affine w.val.1 w.val.2
  intro a b h
  change basePoint k a % N k = basePoint k b % N k at h
  rw [base_mod,base_mod] at h
  exact Fin.ext (by exact_mod_cast h)

private lemma balanced_act {k} (w : Weyl k) : balanced (act w (basePoint k)) :=
  balanced_affine _ w.property _ _ rfl

private lemma good_step {k} {v : V k} (hv : regular v) (hb : balanced v) (i : I k) :
    regular (simpleStep i v) ∧ balanced (simpleStep i v) := by
  rw [step_form]
  exact ⟨regular_affine _ _ _ hv, balanced_affine _ (shifts_sum i) _ _ hb⟩

private def gap {k} (v : V k) (i : I k) : ℤ := v (next i)-v i + (if wraps i then N k else 0)

private lemma base_gap {k} (i : I k) : gap (basePoint k) i = 1 := by
  simp only [gap,basePoint,next_val]
  split_ifs with w <;> unfold wraps at w <;> dsimp [N] <;> omega

private lemma gap_nonzero {k} {v : V k} (hv : regular v) (i : I k) : gap v i ≠ 0 := by
  intro h
  apply next_ne i
  apply hv
  by_cases hw : wraps i
  · have hh : v (next i) = v i - N k := by simp only [gap,if_pos hw] at h; omega
    rw [hh,Int.sub_emod]
    simp
  · have hh : v (next i) = v i := by simpa only [gap,if_neg hw,add_zero,sub_eq_zero] using h
    rw [hh]

private lemma descent {k} {v : V k} (hv : regular v) (hb : balanced v) (hne : v ≠ basePoint k) :
    ∃ i, gap v i < 0 := by
  by_contra! h
  let d : V k := fun i => v i - basePoint k i
  have ht (i) : d i ≤ d (next i) := by
    have ha := h i
    have ha' := gap_nonzero hv i
    have hb' := base_gap i
    unfold gap at ha ha' hb'
    dsimp [d]
    omega
  have sumshift : ∑ i,d (next i) = ∑ i,d i := Equiv.sum_comp (Equiv.addRight (1:I k)) d
  have heq (i) : d i = d (next i) :=
    (sum_eq_sum_iff_of_le (fun j (_ : j∈(univ:Finset (I k))) => ht j)).mp sumshift.symm i (mem_univ i)
  have hc (i) : d i = d 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have hnext : next j.castSucc = j.succ := by
        apply Fin.ext
        rw [next_val,if_neg]
        · rfl
        · unfold wraps
          simp only [Fin.val_castSucc]
          omega
      rw [← hnext,← heq]
      exact ih
  have hs : ∑ i,d i = 0 := by
    simp only [d,sum_sub_distrib]
    exact sub_eq_zero.mpr hb
  have h0 : d 0=0 := by
    have he := sum_congr (s₁ := (univ : Finset (I k))) rfl (fun i _ => hc i)
    rw [hs] at he
    simp at he
    omega
  apply hne
  funext i
  exact sub_eq_zero.mp ((hc i).trans h0)

private lemma q_gap {k} {v : V k} (i : I k) (hg : gap v i < 0) :
    q v i (next i) < q (basePoint k) i (next i) ∧
    q (basePoint k) (next i) i < q v (next i) i := by
  have hp : 0 < N k := by dsimp [N]; omega
  have hi := i.isLt
  have hnext := next_val i
  rw [q_base,q_base]
  unfold gap at hg
  by_cases h : wraps i
  · rw [if_pos h] at hg hnext
    have hlt : next i < i := by unfold wraps at h; change (next i).val < i.val; omega
    simp only [hlt,not_lt.mpr hlt.le,if_true,if_false]
    constructor
    · apply (Int.ediv_lt_iff_lt_mul hp).mpr
      linarith
    · change 0 < (v i-v (next i))/N k
      have h' : 1 ≤ (v i-v (next i))/N k := (Int.le_ediv_iff_mul_le hp).mpr (by linarith)
      omega
  · rw [if_neg h] at hg hnext
    have hlt : i < next i := by change i.val < (next i).val; omega
    simp only [hlt,not_lt.mpr hlt.le,if_true,if_false]
    constructor
    · apply (Int.ediv_lt_iff_lt_mul hp).mpr
      linarith
    · have h' : 0 ≤ (v i-v (next i))/N k := Int.ediv_nonneg (by linarith) hp.le
      change -1 < (v i-v (next i))/N k
      omega

private lemma step_down {k} {v : V k} (i : I k) (hg : gap v i < 0) :
    D (basePoint k) (simpleStep i v) + 2 = D (basePoint k) v := by
  have hD : D (basePoint k) (simpleStep i v) = D (simpleStep i (basePoint k)) v := by
    rw [← D_step i (basePoint k) (simpleStep i v),step_twice]
  rw [hD,← D_base_step i]
  unfold D
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [step_q]
  obtain ⟨h₁,h₂⟩ := q_gap i hg
  split_ifs with h₁' h₂'
  · obtain ⟨rfl,rfl⟩ := h₁'
    rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega),abs_of_nonpos (by omega)]
    omega
  · obtain ⟨rfl,rfl⟩ := h₂'
    rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega),abs_of_nonneg (by omega)]
    omega
  · simp

private lemma word_upper {k} (L : List (I k)) :
    D (basePoint k) (L.foldr simpleStep (basePoint k)) ≤ 2*(L.length:ℤ) := by
  induction L with
  | nil => simp [D_self]
  | cons i L ih =>
    simp only [List.foldr_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have h := D_triangle (basePoint k) (simpleStep i (basePoint k)) (simpleStep i (L.foldr simpleStep (basePoint k)))
    rw [D_base_step,D_step] at h
    linarith

private lemma geodesic {k} (v : V k) (hr : regular v) (hb : balanced v) :
    ∃ L : List (I k), L.foldr simpleStep (basePoint k) = v ∧ 2*(L.length:ℤ) = D (basePoint k) v := by
  generalize he : (D (basePoint k) v).toNat = n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hv : v=basePoint k
    · subst v; exact ⟨[],rfl,by simp [D_self]⟩
    obtain ⟨i,hi⟩ := descent hr hb hv
    obtain ⟨hr',hb'⟩ := good_step hr hb i
    have hd := step_down i hi
    have hn := D_nn (basePoint k) (simpleStep i v)
    have hh : (D (basePoint k) (simpleStep i v)).toNat < n := by omega
    obtain ⟨L,hL,hlen⟩ := ih _ hh (simpleStep i v) hr' hb' rfl
    refine ⟨i::L,by simp [hL,step_twice],?_⟩
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

private lemma length_formula {k} {v : V k} (hr : regular v) (hb : balanced v) :
    2*(wordLengthAt v : ℤ) = D (basePoint k) v := by
  obtain ⟨L,hL,hlen⟩ := geodesic v hr hb
  let s := {m : ℕ | ∃ l : List (I k), l.length=m ∧ l.foldr simpleStep (basePoint k)=v}
  have hmem : L.length ∈ s := ⟨L,rfl,hL⟩
  have hle : wordLengthAt v ≤ L.length := Nat.sInf_le hmem
  obtain ⟨w,hw,hf⟩ := Nat.sInf_mem (show s.Nonempty from ⟨_,hmem⟩)
  have hu := word_upper w
  rw [hf] at hu
  change w.length = wordLengthAt v at hw
  rw [hw] at hu
  omega

private def back {k} (w : Weyl k) : V k :=
  fun i => basePoint k (w.val.2.symm i) - N k * w.val.1 (w.val.2.symm i)

private lemma act_back {k} (w : Weyl k) : act w (back w) = basePoint k := by
  funext i
  simp [act,back, N]

private lemma base_bounds {k} (a b : I k) : -1 ≤ q (basePoint k) a b ∧ q (basePoint k) a b ≤ 0 := by
  rw [q_base]; split_ifs <;> omega

private lemma q_mono {k} {u v : V k} {a b : I k} (h : u b - u a ≤ v b - v a) :
    q u a b ≤ q v a b := Int.ediv_le_ediv (by dsimp [N]; omega) h

private lemma bridge {k} (a y : V k) :
    ∃ z : Weyl k, D a (act z y) = D a (basePoint k) + D (basePoint k) (act z (basePoint k)) +
      D (act z (basePoint k)) (act z y) := by
  let p := basePoint k
  let dx := fun i => p i-a i
  let dy := fun i => y i-p i
  let r := (Tuple.sort dx).symm
  let s := r.trans (Tuple.sort dy)
  let t : V k := fun i => 2 * (N k * (r i).val - (∑ j, ((r j).val:ℤ)))
  have hs : ∑ i,t i = 0 := by
    simp only [t,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  let z : Weyl k := ⟨(t,s),hs⟩
  let c := act z p
  let d := act z y
  have hq (i j) : q c i j = (t j - t i) + q p (s i) (s j) := q_affine _ _ _ _ _
  have hdy (i) : d i-c i = dy (s i) := by dsimp [d,c,act,z,dy]; ring
  have hxord {i j} (h : r i ≤ r j) : dx i ≤ dx j := by
    simpa [Function.comp_def,r] using Tuple.monotone_sort dx h
  have hyord {i j} (h : r i ≤ r j) : dy (s i) ≤ dy (s j) := Tuple.monotone_sort dy h
  have htord {i j} (h : r i < r j) : t i + 2 ≤ t j := by
    have hr : ((r i).val:ℤ)+1 ≤ (r j).val := by exact_mod_cast h
    have hn : 1 ≤ N k := by dsimp [N]; omega
    dsimp only [t]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hr)]
  have increasing {i j} (h : r i < r j) :
      q a i j ≤ q p i j ∧ q p i j ≤ q c i j ∧ q c i j ≤ q d i j := by
    have hx := hxord h.le
    have hy := hyord h.le
    dsimp only [dx] at hx
    rw [← hdy,← hdy] at hy
    refine ⟨q_mono (by linarith),?_,q_mono (by linarith)⟩
    rw [hq]
    linarith [(base_bounds i j).2,(base_bounds (s i) (s j)).1,htord h]
  have decreasing {i j} (h : r j < r i) :
      q d i j ≤ q c i j ∧ q c i j ≤ q p i j ∧ q p i j ≤ q a i j := by
    have hx := hxord h.le
    have hy := hyord h.le
    dsimp only [dx] at hx
    rw [← hdy,← hdy] at hy
    refine ⟨q_mono (by linarith),?_,q_mono (by linarith)⟩
    rw [hq]
    linarith [(base_bounds i j).1,(base_bounds (s i) (s j)).2,htord h]
  refine ⟨z,?_⟩
  change D a d = D a p + D p c + D c d
  unfold D
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy (r i) (r j) with h|h|h
  · obtain ⟨h₁,h₂,h₃⟩ := increasing h
    rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega),abs_of_nonneg (by omega),abs_of_nonneg (by omega)]
    omega
  · obtain rfl := r.injective h
    simp [q]
  · obtain ⟨h₁,h₂,h₃⟩ := decreasing h
    rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega),abs_of_nonpos (by omega),abs_of_nonpos (by omega)]
    omega

private lemma solution_aux {k} (x y : Weyl k) :
    ∃ z : Weyl k, wordLengthAt (act x (act z (act y (basePoint k)))) =
      wordLengthAt (act x (basePoint k)) + wordLengthAt (act y (basePoint k)) + wordLengthAt (act z (basePoint k)) := by
  let p := basePoint k
  obtain ⟨z,hz⟩ := bridge (back x) (act y p)
  have h1 := D_act x (back x) (act z (act y p))
  have h2 := D_act x (back x) p
  rw [act_back] at h1 h2
  rw [← h1,← h2,D_act] at hz
  have hr := regular_affine z.val.1 z.val.2 _ (regular_act y)
  have hb := balanced_affine _ z.property z.val.2 _ (balanced_act y)
  have hr' := regular_affine x.val.1 x.val.2 _ hr
  have hb' := balanced_affine _ x.property x.val.2 _ hb
  have hL := length_formula hr' hb'
  change 2*(wordLengthAt (act x (act z (act y p))):ℤ) = D p (act x (act z (act y p))) at hL
  have hx := length_formula (regular_act x) (balanced_act x)
  have hy := length_formula (regular_act y) (balanced_act y)
  have hc := length_formula (regular_act z) (balanced_act z)
  dsimp only [p] at *
  exact ⟨z,by omega⟩

end OMA.AffineLengths

open OMA.AffineLengths in
theorem OMA.solution : type_of% @OMA.S_mo_500282.main := fun _ x y => solution_aux x y
