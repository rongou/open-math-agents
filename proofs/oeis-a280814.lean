import OMAStatements.S_oeis_a280814

-- Problem: A280814: The maximum number of squares among the partial sums of any permutation of the integers [1..n].
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a280814.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A280814

open Finset
open OMA.S_oeis_a280814

def q0 (n : ℕ) := n * (n + 1) / 2

theorem q1 (n : ℕ) : 2 * q0 n = n * (n+1) := by
  have h := Nat.mod_lt n (by decide : 0 < 2)
  have : n * (n+1) % 2 = 0 := by
    rw [Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
      simp [Nat.add_mod, h]
  unfold q0
  omega

theorem q2 (n : ℕ) :
    ⌊((n : ℝ) + (n % 2 : ℕ) + ((n : ℝ) + 1 / 2) * Real.sqrt 2) / 4⌋₊ =
      ((n+1)/2 + (q0 n).sqrt)/2 := by
  let o := (n+1)/2
  let r := (q0 n).sqrt
  let q := (o+r)/2
  let x : ℝ := ((n:ℝ)+1/2)*Real.sqrt 2/2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have ht : 2 * (q0 n : ℝ) = (n:ℝ)*(n+1) := by exact_mod_cast q1 n
  have hx2 : x^2 = q0 n + (1/8:ℝ) := by
    dsimp [x]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [ht]
  have hl : (r:ℝ)^2 ≤ q0 n := by exact_mod_cast Nat.sqrt_le' (q0 n)
  have hu : (q0 n:ℝ) + 1 ≤ ((r:ℝ)+1)^2 := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_succ_sqrt' (q0 n))
  have hr : (r:ℝ) ≤ x := by nlinarith
  have hs : x < (r:ℝ)+1 := by nlinarith
  have ho : (n:ℝ) + (n%2:ℕ) = 2*(o:ℝ) := by
    exact_mod_cast (show n+n%2=2*o by dsimp [o]; omega)
  have hq : 2*(q:ℝ) ≤ (o:ℝ)+r := by
    exact_mod_cast (show 2*q ≤ o+r by dsimp [q]; omega)
  have hq' : (o:ℝ)+r+1 ≤ 2*((q:ℝ)+1) := by
    exact_mod_cast (show o+r+1 ≤ 2*(q+1) by dsimp [q]; omega)
  apply (Nat.floor_eq_iff (by positivity)).2
  change (q:ℝ) ≤ _ ∧ _ < (q:ℝ)+1
  dsimp [x] at hr hs
  constructor <;> linarith

noncomputable def q3 (s : ℕ) : ℕ := by
  classical exact if IsSquare s then 1 else 0

noncomputable def q4 (l : List ℕ) :=
  ∑ i ∈ range l.length, q3 (l.take (i+1)).sum

theorem q5 (l : List ℕ) (a : ℕ) :
    q4 (l ++ [a]) = q4 l + q3 (l.sum+a) := by
  unfold q4
  simp only [List.length_append, List.length_singleton, sum_range_succ]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [List.take_append_of_le_length (by simpa using mem_range.mp hi : i+1 ≤ l.length)]
  · simp

theorem q6 (l t : List ℕ) : q4 l ≤ q4 (l++t) := by
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t a ih => rw [← List.append_assoc, q5]; omega

theorem q7 (l t : List ℕ) (hne : t ≠ []) (hs : IsSquare (l.sum+t.sum)) :
    q4 l + 1 ≤ q4 (l++t) := by
  induction t using List.reverseRecOn with
  | nil => contradiction
  | append_singleton t a ih =>
    rw [← List.append_assoc, q5, List.sum_append]
    have h : IsSquare (l.sum+t.sum+a) := by simpa [Nat.add_assoc] using hs
    simp [q3, h, q6]

theorem q8 (l : List ℕ) (hp : ∀ a ∈ l, 0 < a) :
    ∃ r : ℕ, r*r ≤ l.sum ∧ r%2 = l.sum%2 ∧
      2*q4 l ≤ r + (l.map (·%2)).sum := by
  classical
  induction l using List.reverseRecOn with
  | nil => exact ⟨0, by simp, by simp, by simp [q4]⟩
  | append_singleton l a ih =>
    obtain ⟨r, hr, he, hc⟩ := ih (fun x h => hp x (by simp [h]))
    have ha : 0 < a := hp a (by simp)
    simp only [List.sum_append, List.sum_singleton, List.map_append, List.map_singleton,
      q5]
    by_cases h : IsSquare (l.sum+a)
    · obtain ⟨m, hm⟩ := h
      have hm' : r < m := Nat.mul_self_lt_mul_self_iff.mp (by omega)
      have hpar : m*m%2 = m%2 := by
        rw [Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
      refine ⟨m, by omega, by omega, ?_⟩
      rw [q3, if_pos ⟨m, hm⟩]
      omega
    · rw [q3, if_neg h, Nat.add_zero]
      by_cases hev : a%2=0
      · exact ⟨r, by omega, by omega, by omega⟩
      · cases r with
        | zero => exact ⟨1, by omega, by omega, by omega⟩
        | succ r => exact ⟨r, by nlinarith, by omega, by omega⟩

theorem q9 (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    sq n σ = q4 (List.ofFn fun i => (σ i).val+1) := by
  classical
  let f := fun i : Fin n => (σ i).val+1
  let p := fun i : Fin n => IsSquare (∑ j ∈ Iic i, f j)
  change ({i | p i} : Set (Fin n)).ncard = q4 (List.ofFn f)
  have hset : ({i | p i} : Set (Fin n)) = ↑(univ.filter p) := by ext; simp
  rw [hset, Set.ncard_coe_finset, card_filter, q4, List.length_ofFn,
    ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  rw [List.sum_take_ofFn]
  have hidx : (univ.filter fun j : Fin n => j.val < i.val+1) = Iic i := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_Iic, Fin.le_def]
    omega
  change (if p i then 1 else 0) = q3 (∑ j ∈ univ.filter (fun j : Fin n => j.val < i.val+1), f j)
  rw [hidx]
  simp [p, q3]

theorem q10 (n : ℕ) : (∑ i : Fin n, (i.val+1)) = q0 n := by
  induction n with
  | zero => simp [q0]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    have := q1 n
    have := q1 (n+1)
    nlinarith

theorem q11 (n : ℕ) : (∑ i : Fin n, (i.val+1)%2) = (n+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    omega

theorem q12 (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    sq n σ ≤ ((n+1)/2 + (q0 n).sqrt)/2 := by
  let l := List.ofFn fun i : Fin n => (σ i).val+1
  obtain ⟨r, hr, _, hc⟩ := q8 l (by simp [l])
  have hs : l.sum = q0 n := by
    rw [show l.sum = ∑ i : Fin n, ((σ i).val+1) from List.sum_ofFn,
      Equiv.sum_comp σ (fun i : Fin n => i.val+1), q10]
  have ho : (l.map (·%2)).sum = (n+1)/2 := by
    dsimp [l]
    rw [List.map_ofFn, List.sum_ofFn]
    exact (Equiv.sum_comp σ (fun i : Fin n => (i.val+1)%2)).trans (q11 n)
  rw [hs] at hr
  rw [ho] at hc
  have := Nat.le_sqrt.mpr hr
  rw [q9]
  change q4 l ≤ _
  omega

theorem q13 (n : ℕ) (l : List ℕ) (hl : l.Nodup)
    (hb : ∀ x ∈ l, 0 < x ∧ x ≤ n) :
    ∃ σ : Equiv.Perm (Fin n), q4 l ≤ sq n σ := by
  classical
  let rest := ((Icc 1 n) \ l.toFinset).toList
  let v := l ++ rest
  have hd : v.Nodup := hl.append (nodup_toList _) (by
    intro x hx ht
    simp [rest, hx] at ht)
  have hs : v.toFinset = Icc 1 n := by
    ext x
    have hx := hb x
    simp only [List.mem_toFinset, v, List.mem_append, rest, mem_toList, mem_sdiff, mem_Icc]
    tauto
  have hv : v.length = n := by
    rw [← List.toFinset_card_of_nodup hd, hs, Nat.card_Icc]
    omega
  have hb' (x : ℕ) (hx : x ∈ v) : 0 < x ∧ x ≤ n := by
    have : x ∈ v.toFinset := by simpa using hx
    rw [hs, mem_Icc] at this
    omega
  let g := fun i : Fin n => v.get (Fin.cast hv.symm i)
  have hg (i : Fin n) : 0 < g i ∧ g i ≤ n := hb' _ (List.get_mem _ _)
  let f := fun i : Fin n => (⟨g i-1, by have := hg i; omega⟩ : Fin n)
  have hinj : Function.Injective f := by
    intro i j h
    have eq := congrArg Fin.val h
    change g i-1 = g j-1 at eq
    have : g i = g j := by have := hg i; have := hg j; omega
    have hh := (hd.get_inj_iff).mp this
    exact Fin.ext (congrArg (fun k : Fin v.length => k.val) hh)
  let σ := Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
  have hlst : (List.ofFn fun i => (σ i).val+1) = v := by
    apply List.ext_getElem
    · simpa using hv.symm
    · intro i hi hj
      have hin : i < n := by simpa using hi
      have := hg ⟨i, hin⟩
      simp only [List.getElem_ofFn]
      change (g ⟨i, hin⟩ - 1) + 1 = g ⟨i, hin⟩
      omega
  exact ⟨σ, by rw [q9, hlst]; exact q6 ..⟩

def q14 (f : ℕ → List ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => q14 f k ++ f k

theorem q15 (f : ℕ → List ℕ) (k x : ℕ) :
    x ∈ q14 f k ↔ ∃ i < k, x ∈ f i := by
  induction k with
  | zero => simp [q14]
  | succ k ih =>
    simp only [q14, List.mem_append, ih]
    constructor
    · rintro (⟨i, hi, hx⟩ | hx)
      · exact ⟨i, by omega, hx⟩
      · exact ⟨k, by omega, hx⟩
    · rintro ⟨i, hi, hx⟩
      by_cases h : i = k
      · subst i; exact Or.inr hx
      · exact Or.inl ⟨i, by omega, hx⟩

theorem q16 (f : ℕ → List ℕ) (k : ℕ)
    (h : ∀ i < k, (f i).Nodup)
    (d : ∀ i < k, ∀ j < k, i < j → List.Disjoint (f i) (f j)) :
    (q14 f k).Nodup := by
  induction k with
  | zero => simp [q14]
  | succ k ih =>
    apply List.Nodup.append (ih (fun i hi => h i (by omega))
      (fun i hi j hj => d i (by omega) j (by omega))) (h k (by omega))
    intro x hx
    obtain ⟨i, hi, hx⟩ := (q15 ..).mp hx
    exact d i (by omega) k (by omega) hi hx

def q17 (o : ℕ) := q14 (fun i => [2*i+1]) o

theorem q18 {x o : ℕ} : x ∈ q17 o ↔ ∃ i < o, x = 2*i+1 := by
  simp [q17, q15]

theorem q19 (o : ℕ) : (q17 o).Nodup := by
  apply q16 _ _ (by simp)
  intro i hi j hj hij x hx hx'
  simp at hx hx'
  omega

theorem q20 (o : ℕ) : (q17 o).sum = o^2 := by
  induction o with
  | zero => simp [q17, q14]
  | succ o ih =>
    change ((q17 o) ++ [2*o+1]).sum = _
    simp [ih]; ring

theorem q21 (o : ℕ) : o ≤ q4 (q17 o) := by
  induction o with
  | zero => omega
  | succ o ih =>
    change o+1 ≤ q4 (q17 o ++ [2*o+1])
    rw [q5, q20, q3, if_pos]
    · omega
    · exact ⟨o+1, by ring⟩

theorem q22 (o q : ℕ) (f : ℕ → List ℕ)
    (h : ∀ i < q, (f i).sum = 4*(o+2*i+1)) :
    o+q ≤ q4 (q17 o ++ q14 f q) := by
  have sums (i : ℕ) (hi : i ≤ q) : (q17 o ++ q14 f i).sum = (o+2*i)^2 := by
    induction i with
    | zero => simp [q14, q20]
    | succ i ih =>
      simp only [q14, ← List.append_assoc, List.sum_append (l₂ := f i)]
      rw [ih (by omega), h i (by omega)]
      ring
  induction q with
  | zero => simpa [q14] using q21 o
  | succ q ih =>
    have hg := h q (by omega)
    have hne : f q ≠ [] := by intro he; rw [he, List.sum_nil] at hg; omega
    have hs : IsSquare ((q17 o ++ q14 f q).sum + (f q).sum) := by
      rw [sums q (by omega), hg]
      exact ⟨o+2*(q+1), by ring⟩
    change o+(q+1) ≤ q4 (q17 o ++ (q14 f q ++ f q))
    rw [← List.append_assoc]
    have hi := ih (fun i hi => h i (by omega)) (fun i hi => sums i (by omega))
    have := q7 _ _ hne hs
    omega

noncomputable def q23 (N : ℕ) (g : ℕ → Finset ℕ) (i : ℕ) :=
  (g i).toList ++ [N+2*i+1, N+2*i+2]

noncomputable def q24 (N : ℕ) (g : ℕ → Finset ℕ) (i : ℕ) :=
  (q23 N g i).map (2*·)

theorem q25 {N i x : ℕ} {g : ℕ → Finset ℕ} :
    x ∈ q23 N g i ↔ x ∈ g i ∨ x = N+2*i+1 ∨ x = N+2*i+2 := by
  simp [q23]

theorem q26 (N q d t : ℕ) (hd : d ≤ 1)
    (g : ℕ → Finset ℕ)
    (ht : ∀ i < q, t+1 = 4*q+2*d)
    (hs : ∀ i < q, ∑ x ∈ g i, x = t)
    (hb : ∀ i < q, ∀ x ∈ g i, 0 < x ∧ x ≤ N)
    (hdj : ∀ i < q, ∀ j < q, i ≠ j → Disjoint (g i) (g j)) :
    ∃ σ : Equiv.Perm (Fin (2*(N+2*q)+d)), N+2*q+d+q ≤ sq _ σ := by
  let o := N+2*q+d
  let f := q24 N g
  have bnd {i x : ℕ} (hi : i < q) (hx : x ∈ q23 N g i) :
      0 < x ∧ x ≤ N+2*q := by
    rcases q25.mp hx with hx | rfl | rfl
    · have := hb i hi x hx; omega
    · omega
    · omega
  have hnr (i : ℕ) (hi : i < q) : (f i).Nodup := by
    apply (List.nodup_map_iff (f := (2*· : ℕ → ℕ)) (by intro a b he; change 2*a=2*b at he; omega)).2
    apply List.Nodup.append (nodup_toList _) (by simp)
    intro x hx hy
    have hh := hb i hi x (mem_toList.mp hx)
    simp at hy
    omega
  have hdrows (i : ℕ) (hi : i < q) (j : ℕ) (hj : j < q) (hij : i < j) :
      List.Disjoint (f i) (f j) := by
    intro x hix hjx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hix
    obtain ⟨b, hh, he⟩ := List.mem_map.mp hjx
    change 2*b = 2*a at he
    have he' : b=a := by omega
    subst b
    have hdij := Finset.disjoint_left.mp (hdj i hi j hj (by omega))
    have hi' := hb i hi a
    have hj' := hb j hj a
    rcases q25.mp ha with h₁ | h₁ | h₁ <;>
      rcases q25.mp hh with h₂ | h₂ | h₂
    all_goals first | exact hdij h₁ h₂ | (specialize hi' h₁; omega) |
      (specialize hj' h₂; omega) | omega
  have sums (i : ℕ) (hi : i < q) : (f i).sum = 4*(o+2*i+1) := by
    dsimp [f, q24, q23]
    simp only [List.map_append, List.sum_append, Finset.sum_map_toList,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    change (∑ x ∈ g i, 2*x) + _ = _
    rw [← Finset.mul_sum, hs i hi]
    dsimp [o]
    have := ht i hi
    omega
  have djo : List.Disjoint (q17 o) (q14 f q) := by
    intro x h₁ h₂
    obtain ⟨i, _, hi⟩ := q18.mp h₁
    obtain ⟨j, _, hj⟩ := (q15 ..).mp h₂
    obtain ⟨b, _, hb'⟩ := List.mem_map.mp hj
    change 2*b = x at hb'
    omega
  have hbounds (x : ℕ) (hx : x ∈ q17 o ++ q14 f q) : 0 < x ∧ x ≤ 2*(N+2*q)+d := by
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨i, hi, rfl⟩ := q18.mp h
      dsimp [o] at hi
      omega
    · obtain ⟨i, hi, h⟩ := (q15 ..).mp h
      obtain ⟨b, hh, rfl⟩ := List.mem_map.mp h
      have := bnd hi hh
      change 0 < 2*b ∧ 2*b ≤ _
      omega
  obtain ⟨σ, hσ⟩ := q13 _ _ ((q19 o).append (q16 _ _ hnr hdrows) djo) hbounds
  exact ⟨σ, (q22 _ _ _ sums).trans hσ⟩

theorem q27 (n : ℕ) :
    let e := n/2
    let d := n%2
    let o := (n+1)/2
    let r := (q0 n).sqrt
    let q := (r-o)/2
    let N := e-2*q
    n = 2*(N+2*q)+d ∧ o = N+2*q+d ∧ (o+r)/2 = o+q ∧
      2*q*(4*q+2*d-1) ≤ N*(N+1) := by
  dsimp only
  let e := n/2
  let d := n%2
  let o := (n+1)/2
  let r := (q0 n).sqrt
  let q := (r-o)/2
  let N := e-2*q
  change n = 2*(N+2*q)+d ∧ o = N+2*q+d ∧ (o+r)/2 = o+q ∧ _
  have hn : n=2*e+d := by dsimp [e,d]; omega
  have ho : o=e+d := by dsimp [o,e,d]; omega
  have hd : d ≤ 1 := by dsimp [d]; omega
  have ht := q1 n
  have hor : o ≤ r := by
    apply Nat.le_sqrt'.2
    have H := ht.trans (congrArg (fun z : ℕ => z*(z+1)) hn)
    change 2*q0 n = (2*e+d)*(2*e+d+1) at H
    rw [ho]
    rcases (show d=0 ∨ d=1 by omega) with h | h <;> simp only [h] at H ⊢ <;> nlinarith
  have hrn : r ≤ n := by
    by_contra! h
    have hh := Nat.sqrt_le' (q0 n)
    change r^2 ≤ q0 n at hh
    nlinarith [Nat.pow_le_pow_left (by omega : n+1 ≤ r) 2]
  have hq : 2*q ≤ e := by dsimp [q]; omega
  have he : e = N+2*q := by dsimp [N]; omega
  refine ⟨by omega, by omega, by dsimp [q]; omega, ?_⟩
  change 2*q*(4*q+2*d-1) ≤ N*(N+1)
  by_cases hz : q=0
  · simp [hz]
  have hsub : 4*q+2*d-1+1=4*q+2*d := by omega
  have hb : o+2*q ≤ r := by dsimp [q]; omega
  have hs := (Nat.pow_le_pow_left hb 2).trans (Nat.sqrt_le' (q0 n))
  rw [ho, he] at hs
  have H := ht.trans (congrArg (fun z : ℕ => z*(z+1)) hn)
  change 2*q0 n = (2*e+d)*(2*e+d+1) at H
  rw [he] at H
  have hh := congrArg (fun z : ℕ => 4*q*z) hsub
  rcases (show d=0 ∨ d=1 by omega) with h | h <;> simp only [h] at H hs hh ⊢ <;>
    nlinarith only [H, hs, hh]

def q28 (k t : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ f : ℕ → Finset ℕ,
    (∀ i < k, ∑ x ∈ f i, x = t) ∧
    (∀ i < k, ∀ x ∈ f i, P x) ∧
    (∀ i < k, ∀ j < k, i ≠ j → Disjoint (f i) (f j))

private theorem q29 (t : ℕ) (P : ℕ → Prop) : q28 0 t P := by
  exact ⟨fun _ => ∅, by simp, by simp, by simp⟩

theorem q30 {k m t : ℕ} {P Q : ℕ → Prop} (h : q28 k t P)
    (hm : m ≤ k) (hs : ∀ x, P x → Q x) : q28 m t Q := by
  obtain ⟨f, hf, hp, hd⟩ := h
  exact ⟨f, fun i hi => hf i (by omega), fun i hi x hx => hs x (hp i (by omega) x hx),
    fun i hi j hj => hd i (by omega) j (by omega)⟩

private theorem q31 (x : ℕ) : q28 1 x (· = x) := by
  exact ⟨fun _ => {x}, by simp, by simp, by intro i hi j hj hij; omega⟩

private theorem q32 {k m t : ℕ} {P Q : ℕ → Prop}
    (a : q28 k t P) (b : q28 m t Q) (sep : ∀ x, P x → Q x → False) :
    q28 (k+m) t (fun x => P x ∨ Q x) := by
  obtain ⟨f, hf, pf, df⟩ := a
  obtain ⟨g, hg, pg, dg⟩ := b
  refine ⟨fun i => if i < k then f i else g (i-k), ?_, ?_, ?_⟩
  · intro i hi
    dsimp only
    split
    · exact hf _ ‹_›
    · exact hg _ (by omega)
  · intro i hi x hx
    dsimp only at hx
    split at hx
    · exact Or.inl (pf _ ‹_› _ hx)
    · exact Or.inr (pg _ (by omega) _ hx)
  · intro i hi j hj hij
    by_cases a : i < k <;> by_cases b : j < k <;> simp only [if_pos, a, b]
    · exact df _ a _ b hij
    · exact Finset.disjoint_left.mpr fun {x} hx hy => sep x (pf _ a _ hx) (pg _ (by omega) _ hy)
    · exact Finset.disjoint_left.mpr fun {x} hx hy => sep x (pf _ b _ hy) (pg _ (by omega) _ hx)
    · exact dg _ (by omega) _ (by omega) (by omega)

theorem q33 {k t u : ℕ} {P Q : ℕ → Prop}
    (a : q28 k t P) (b : q28 k u Q) (sep : ∀ x, P x → Q x → False) :
    q28 k (t+u) (fun x => P x ∨ Q x) := by
  obtain ⟨f, hf, pf, df⟩ := a
  obtain ⟨g, hg, pg, dg⟩ := b
  have cross (i j : ℕ) (hi : i < k) (hj : j < k) : Disjoint (f i) (g j) :=
    Finset.disjoint_left.mpr fun {x} hx hy => sep x (pf _ hi _ hx) (pg _ hj _ hy)
  refine ⟨fun i => f i ∪ g i, ?_, ?_, ?_⟩
  · intro i hi
    rw [Finset.sum_union (cross i i hi hi), hf i hi, hg i hi]
  · intro i hi x hx
    exact (Finset.mem_union.mp hx).imp (pf _ hi _) (pg _ hi _)
  · intro i hi j hj hij
    exact disjoint_sup_left.mpr ⟨disjoint_sup_right.mpr ⟨df _ hi _ hj hij, cross _ _ hi hj⟩,
      disjoint_sup_right.mpr ⟨(cross _ _ hj hi).symm, dg _ hi _ hj hij⟩⟩

private theorem q34 {k t : ℕ} {P : ℕ → Prop} (h : q28 (2*k) t P) :
    q28 k (2*t) P := by
  obtain ⟨f, hf, pf, df⟩ := h
  refine ⟨fun i => f (2*i) ∪ f (2*i+1), ?_, ?_, ?_⟩
  · intro i hi
    rw [Finset.sum_union (df _ (by omega) _ (by omega) (by omega)), hf _ (by omega),
      hf _ (by omega), two_mul]
  · intro i hi x hx
    exact (Finset.mem_union.mp hx).elim (pf _ (by omega) _) (pf _ (by omega) _)
  · intro i hi j hj hij
    apply disjoint_sup_left.mpr
    constructor <;> apply disjoint_sup_right.mpr <;> constructor <;> apply df <;> omega

private theorem q35 (k a b : ℕ) (hab : a+2*k ≤ b+1) :
    q28 k (a+b) (fun x => 0 < x ∧ ((a ≤ x ∧ x < a+k) ∨ (b-k < x ∧ x ≤ b))) := by
  let f (i : ℕ) := ({a+i,b-i} : Finset ℕ).erase 0
  have mem (i x : ℕ) : x ∈ f i ↔ x ≠ 0 ∧ (x = a+i ∨ x = b-i) := by simp [f]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i hi
    have hne : a+i ≠ b-i := by omega
    have hhi : b-i ≠ 0 := by omega
    by_cases hlow : a+i = 0
    · simp [f, hlow, Ne.symm hhi]
      omega
    · simp [f, hne, Ne.symm hlow, Ne.symm hhi]
      omega
  · intro i hi x hx
    obtain ⟨h, hx | hx⟩ := (mem _ _).mp hx <;> omega
  · intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨_, hx | hx⟩ := (mem _ _).mp hx <;> obtain ⟨_, hy | hy⟩ := (mem _ _).mp hy <;> omega

private theorem q36 (n k t : ℕ) (ht : t ≤ n) (hk : 2*k ≤ t+1) :
    q28 k t (fun x => 0 < x ∧ x ≤ n) := by
  have h := q35 k 0 t (by omega)
  rw [Nat.zero_add] at h
  apply q30 h (le_refl _)
  intro x hx
  rcases hx with ⟨hx,hx' | hx'⟩ <;> omega

theorem q37 (N k t : ℕ) (ht : 0 < t) (hc : 2*k*t ≤ N*(N+1))
    (hfit : N ≤ t ∨ 2*k ≤ t+1) : q28 k t (fun x => 0 < x ∧ x ≤ N) := by
  induction N using Nat.strong_induction_on generalizing k t with
  | h N ih =>
    by_cases hk : k = 0
    · subst k
      exact q29 _ _
    by_cases hnt : N ≤ t
    swap
    · exact q36 _ _ _ (by omega) (by omega)
    have hn : 0 < N := by
      by_contra! h
      have hn0 : N = 0 := by omega
      simp [hn0, Nat.ne_of_gt ht, hk] at hc
    by_cases hlarge : 2*N ≤ t
    · have hkN : 2*k ≤ N := by
        by_contra! he
        have hprod := Nat.mul_le_mul (show N+1 ≤ 2*k by omega) (show N+1 ≤ t by omega)
        nlinarith
      let m := N-2*k
      let u := t-(m+1+N)
      have hN : N = m+2*k := by dsimp [m]; omega
      have hu : t = u+(m+1+N) := by dsimp [u]; omega
      have hcap : 2*k*u ≤ m*(m+1) := by
        rw [hu, hN] at hc
        nlinarith
      have hr := ih m (by omega) k u (by omega) hcap (Or.inr (by omega))
      have he := q35 k (m+1) N (by omega)
      have hj := q33 hr he (by intro x hx hy; rcases hy.2 with hl | hl <;> omega)
      rw [← hu] at hj
      apply q30 hj (le_refl _)
      intro x hx
      rcases hx with hx | ⟨hx, hl | hl⟩ <;> omega
    · let a := t-N
      let p := (N-a+1)/2
      let m := a-1
      have ha : a+N = t := by dsimp [a]; omega
      have hp : a+2*p ≤ N+1 := by dsimp [p]; omega
      have hm : m < N := by dsimp [m]; omega
      have hp' : N ≤ a+2*p := by dsimp [p]; omega
      have htri : m*(m+1)+a = a*a := by
        by_cases hzero : a = 0
        · simp [m,hzero]
        · have h : a = m+1 := by dsimp [m]; omega
          rw [h]
          ring
      have pairs := q35 p a N hp
      rw [ha] at pairs
      by_cases hk' : k ≤ p
      · apply q30 pairs hk'
        intro x hx
        obtain ⟨hx, h | h⟩ := hx <;> omega
      let l := k-p
      have hl : k = p+l := by dsimp [l]; omega
      have hm' : m ≤ a := by dsimp [m]; omega
      have hsep : ∀ x : ℕ, 0 < x → x ≤ m → a ≤ x → False := by
        intro x hx hy hz
        dsimp [m] at hy
        omega
      by_cases heven : t%2 = 0
      · let z := t/2
        have hz : t = 2*z := by dsimp [z]; omega
        have hmid : N = a+2*p := by omega
        have hz' : z = a+p := by omega
        have hcap : 2*(2*l-1)*z ≤ m*(m+1) := by
          have hres : 2*l = (2*l-1)+1 := by omega
          rw [hl, hz, hz', hmid] at hc
          nlinarith [congrArg (· * (a+p)) hres]
        have hr := ih m hm (2*l-1) z (by omega) hcap (Or.inl (by omega))
        have hj := q32 (q31 z) hr (by
          intro x hx hy
          change x = z at hx
          exact hsep x hy.1 hy.2 (by omega))
        rw [show 1 + (2*l-1) = 2*l by omega] at hj
        have hb := q34 hj
        rw [← hz] at hb
        have hall := q32 pairs hb (by
          intro x hx hy
          rcases hx with ⟨hx, hx | hx⟩ <;> rcases hy with hy | hy
          · change x = z at hy
            omega
          · exact hsep x hy.1 hy.2 (by omega)
          · change x = z at hy
            omega
          · exact hsep x hy.1 hy.2 (by omega))
        rw [← hl] at hall
        apply q30 hall (le_refl _)
        intro x hx
        rcases hx with ⟨hx, hx' | hx'⟩ | hx | hx
        · omega
        · omega
        · change x = z at hx
          omega
        · omega
      · have heq : N+1 = a+2*p := by omega
        have hcap : 2*l*t ≤ m*(m+1) := by
          rw [hl, ← ha] at hc
          rw [← ha]
          nlinarith [congrArg (· * (N+a)) heq, congrArg (· * (2*p)) heq]
        have hr := ih m hm l t ht hcap (Or.inl (by omega))
        have hall := q32 pairs hr (by
          intro x hx hy
          rcases hx with ⟨hx, hx | hx⟩ <;> exact hsep x hy.1 hy.2 (by omega))
        rw [← hl] at hall
        apply q30 hall (le_refl _)
        intro x hx
        rcases hx with ⟨hx, hx' | hx'⟩ | hx <;> omega

theorem q38 (n : ℕ) : ∃ σ : Equiv.Perm (Fin n),
    ((n+1)/2 + (q0 n).sqrt)/2 ≤ sq n σ := by
  let o := (n+1)/2
  let d := n%2
  let q := ((q0 n).sqrt-o)/2
  let N := n/2-2*q
  let t := 4*q+2*d-1
  obtain ⟨hn, ho, hv, hc⟩ := q27 n
  change n = 2*(N+2*q)+d at hn
  change o = N+2*q+d at ho
  change (o+(q0 n).sqrt)/2 = o+q at hv
  change 2*q*t ≤ N*(N+1) at hc
  have hd : d ≤ 1 := by dsimp [d]; omega
  have ht (i : ℕ) (hi : i < q) : t+1=4*q+2*d := by dsimp [t]; omega
  have hb : q28 q t (fun x => 0 < x ∧ x ≤ N) := by
    by_cases hz : q=0
    · rw [hz]; exact q29 ..
    · apply q37 _ _ _ (by dsimp [t]; omega) hc
      right; dsimp [t]; omega
  obtain ⟨g, hs, hmem, hdis⟩ := hb
  have he := q26 N q d t hd g ht hs hmem hdis
  change ∃ σ : Equiv.Perm (Fin n), (o+(q0 n).sqrt)/2 ≤ sq n σ
  rw [hv, ho]
  exact Eq.mp (congrArg (fun m : ℕ => ∃ σ : Equiv.Perm (Fin m), N+2*q+d+q ≤ sq m σ) hn.symm) he

end A280814

theorem OMA.solution : type_of% @OMA.S_oeis_a280814.main := by
  intro n _
  rw [A280814.q2]
  obtain ⟨σ, h⟩ := A280814.q38 n
  refine ⟨⟨σ, le_antisymm h (A280814.q12 n σ)⟩, ?_⟩
  rintro c ⟨τ, rfl⟩
  exact A280814.q12 n τ

