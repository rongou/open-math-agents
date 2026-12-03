import OMAStatements.S_arxiv_2504_08938
import Mathlib

/-!
If twice the low edge weight is a natural multiple of the weight gap,
the conjectured absolute bounds hold at orders five and six. Two grid
paths between the same endpoints have lengths of the same parity, so the
normalized change from toggling one edge is an integer between zero and one.

On a four-cube of other edge assignments, the published third-order bound
controls every two-face of this Boolean first-difference function. A fifth
difference of magnitude four would force alternating saturation of all
these faces. The Boolean values cannot satisfy that system. Taking one
further difference gives the order-six bound.

Matić, Radoičić and Stefanica, *Fourier Levels and Almost Sure Bounds on Higher-Order Derivatives in
First-Passage Percolation*,
arXiv:2504.08938, Conjecture 1.4, Theorem 5.1 for the related
third-order bound (H1), and Proposition 3.2 for attainment (H2).
H3 retains the remaining upper bounds.
-/

namespace OMA.FPPParityModel

open scoped BigOperators

private abbrev Box (d n : ℕ) :=
  {x : Fin d → ℤ // ∀ i, (x i).natAbs ≤ 2 * n}

private abbrev Edge (d n : ℕ) := Sym2 (Box d n)

private def adjacent {d n : ℕ} (x y : Box d n) : Prop :=
  (∑ i : Fin d, (x.val i - y.val i).natAbs) = 1

private def isGridEdge {d n : ℕ} (e : Edge d n) : Prop :=
  ∃ x y : Box d n, adjacent x y ∧ e = s(x, y)

/-- `true` marks a high-weight edge. Only unordered neighboring pairs
occur in a path, so other values of the assignment are immaterial. -/
private noncomputable def passageTime {d n : ℕ} (a b : ℝ)
    (ω : Edge d n → Bool) (x y : Box d n) : ℝ :=
  sInf {t : ℝ | ∃ p : List (Box d n), p.head? = some x ∧ p.getLast? = some y ∧
    p.Nodup ∧ p.IsChain adjacent ∧
    t = ((p.zip p.tail).map fun uv => if ω (s(uv.1, uv.2)) then b else a).sum}

/-- A term of the mixed difference forces the edges in `T` high and
those in `S \ T` low, with a minus sign for each low assignment. -/
private noncomputable def mixedDifference {d n : ℕ} (a b : ℝ)
    (x y : Box d n) (S : Finset (Edge d n)) (ω : Edge d n → Bool) : ℝ := by
  classical
  exact ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
    passageTime a b (fun e => if e ∈ S then decide (e ∈ T) else ω e) x y

private def normalizedValues (d k : ℕ) (a b : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (x y : Box d n) (S : Finset (Edge d n)) (ω : Edge d n → Bool),
    0 < n ∧ x ≠ y ∧ S.card = k ∧ (∀ e ∈ S, isGridEdge e) ∧
      r = mixedDifference a b x y S ω / (b - a)}

/-- This transparent model is definitionally equal to the merged statement. -/
theorem normalized_model_type :
    (type_of% @OMA.S_arxiv_2504_08938.main) ↔
    (∀ d : ℕ, 3 ≤ d → ∀ k : ℕ, 2 ≤ k → ∀ a b : ℝ, 0 < a → a < b →
      let central : ℝ := ((k - 2).choose ((k - 1) / 2) : ℝ)
      IsGreatest (normalizedValues d k a b) central ∧
        IsLeast (normalizedValues d k a b) (-central)) := by
  rfl

end OMA.FPPParityModel

namespace OMA.FPPParityModel

private theorem finite_box (d n : ℕ) : Finite (Box d n) := by
  let rep (x : Box d n) (i : Fin d) : Fin (4*n+1) :=
    ⟨(x.val i + 2*(n : ℤ)).toNat, by
      have hx := x.property i
      omega⟩
  refine Finite.of_injective rep ?_
  intro x y hx
  apply Subtype.ext
  funext i
  have he := congrArg Fin.val (congrFun hx i)
  have h1 := x.property i
  have h2 := y.property i
  dsimp [rep] at he
  omega

private theorem finite_nodup_lists (A : Type*) [Finite A] :
    Set.Finite {p : List A | p.Nodup} := by
  classical
  letI := Fintype.ofFinite A
  let F := Σ l : Fin (Fintype.card A + 1), Fin l.val → A
  let enc (p : {p : List A // p.Nodup}) : F :=
    ⟨⟨p.val.length, Nat.lt_succ_of_le p.property.length_le_card⟩, p.val.get⟩
  have henc : Function.Injective enc := by
    intro p q he
    let decode (z : F) : List A := List.ofFn z.2
    have h := congrArg decode he
    apply Subtype.ext
    change List.ofFn p.val.get = List.ofFn q.val.get at h
    simpa only [List.ofFn_get] using h
  exact Finite.of_injective enc henc

private def goodPath {d n : ℕ} (x y : Box d n) (p : List (Box d n)) : Prop :=
  p.head? = some x ∧ p.getLast? = some y ∧ p.Nodup ∧ p.IsChain adjacent

private theorem goodPath_finite {d n : ℕ} {x y : Box d n} :
    Set.Finite {p | goodPath x y p} := by
  letI := finite_box d n
  exact (finite_nodup_lists _).subset (fun _ h => h.2.2.1)

private noncomputable def cost {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool) (p : List (Box d n)) : ℝ :=
  ((p.zip p.tail).map fun uv => if ω (s(uv.1, uv.2)) then b else a).sum

theorem passageTime_witness {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool) {x y : Box d n}
    (existsPath : ∃ p, goodPath x y p) : ∃ p, goodPath x y p ∧ passageTime a b ω x y = cost a b ω p := by
  classical
  let P := (goodPath_finite (x := x) (y := y)).toFinset
  have hm : ∀ p, p ∈ P ↔ goodPath x y p := fun _ => Set.Finite.mem_toFinset _
  have hP : P.Nonempty := by
    obtain ⟨p,hp⟩ := existsPath
    exact ⟨p,(hm p).mpr hp⟩
  let vals := P.image (cost a b ω)
  have hvals : vals.Nonempty := hP.image _
  have hset : {t | ∃ p, goodPath x y p ∧ t = cost a b ω p} = (vals : Set ℝ) := by
    ext t
    change (∃ p, goodPath x y p ∧ t = cost a b ω p) ↔ t ∈ vals
    simp only [vals, Finset.mem_image, hm, eq_comm]
  have heq : passageTime a b ω x y = sInf {t | ∃ p, goodPath x y p ∧ t = cost a b ω p} := by
    unfold passageTime
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq, goodPath, cost]
    constructor
    · rintro ⟨p, hs, ht, hnd, hc, he⟩
      exact ⟨p, ⟨hs, ht, hnd, hc⟩, he⟩
    · rintro ⟨p, ⟨hs, ht, hnd, hc⟩, he⟩
      exact ⟨p, hs, ht, hnd, hc, he⟩
  rw [heq, hset, hvals.csInf_eq_min']
  obtain ⟨p, hp, he⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals)
  exact ⟨p, (hm p).mp hp, he.symm⟩

private theorem weighted_list {A : Type*} (xs : List A) (f : A → Bool) (a b : ℝ) :
    (xs.map fun z => if f z then b else a).sum =
      a * xs.length + (b-a) * (xs.filter f).length := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    cases h : f z <;> simp [List.filter_cons, h, ih, Nat.cast_add] <;> ring

theorem exact_count_cost {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool) (p : List (Box d n)) :
    cost a b ω p = a * (p.length - 1 : ℕ) +
      (b-a) * ((p.zip p.tail).filter (fun uv => ω (s(uv.1, uv.2)))).length := by
  unfold cost
  rw [weighted_list]
  simp [List.length_zip]

/-- A route with no repeated vertices traverses no unordered edge more than once. -/
theorem unordered_edges_nodup {A : Type*} (p : List A) (hp : p.Nodup) :
    ((p.zip p.tail).map (fun uv => s(uv.1,uv.2))).Nodup := by
  induction p with
  | nil => simp
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b rest =>
      change (s(a,b) :: (((b::rest).zip rest).map (fun uv => s(uv.1,uv.2)))).Nodup
      rw [List.nodup_cons] at hp ⊢
      refine ⟨?_, ih hp.2⟩
      intro h
      obtain ⟨⟨u,v⟩, huv, he⟩ := List.mem_map.mp h
      have hm : a ∈ s(u,v) := by rw [he]; exact Sym2.mem_iff.mpr (Or.inl rfl)
      obtain ⟨hu, hv⟩ := List.of_mem_zip huv
      rcases Sym2.mem_iff.mp hm with e|e
      · exact hp.1 (e ▸ hu)
      · exact hp.1 (List.mem_cons_of_mem b (e ▸ hv))

end OMA.FPPParityModel

namespace OMA.FPPParityModel

private def pathEdges {d n : ℕ} (p : List (Box d n)) : List (Edge d n) :=
  (p.zip p.tail).map fun uv => s(uv.1,uv.2)

private def setEdge {E : Type*} [DecidableEq E] (ω : E → Bool) (e : E) (value : Bool) (v : E) : Bool :=
  if v=e then value else ω v

private theorem filter_promote {E : Type*} [DecidableEq E] (l : List E)
    (hn : l.Nodup) (ω : E → Bool) (e : E) :
    (l.filter (setEdge ω e true)).length =
      (l.filter (setEdge ω e false)).length + if e ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons x tail ih =>
    rw [List.nodup_cons] at hn
    have hr := ih hn.2
    by_cases he : x=e
    · subst x
      simp [setEdge, hn.1] at hr ⊢
      omega
    · have he' : ¬ e=x := Ne.symm he
      cases hw : ω x <;> simp [setEdge, he, he', hw] at hr ⊢ <;> omega

private theorem path_cost_promote {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool)
    [DecidableEq (Edge d n)] (e : Edge d n) {p : List (Box d n)} (hnd : p.Nodup) :
    cost a b (setEdge ω e true) p - cost a b (setEdge ω e false) p =
      if e ∈ pathEdges p then b-a else 0 := by
  have hnormalize (c : Bool) :
      cost a b (setEdge ω e c) p =
        a * (pathEdges p).length + (b-a) * ((pathEdges p).filter (setEdge ω e c)).length := by
    rw [← weighted_list]
    simp [cost, pathEdges, List.map_map, Function.comp_def]
  rw [hnormalize, hnormalize]
  have hc := filter_promote (pathEdges p) (unordered_edges_nodup p hnd) ω e
  rw [hc]
  split_ifs <;> push_cast <;> ring

private theorem passageTime_le_path_cost {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool)
    {x y : Box d n} {p : List (Box d n)} (hp : goodPath x y p) :
    passageTime a b ω x y ≤ cost a b ω p := by
  let P := (goodPath_finite (x := x) (y := y)).toFinset
  let vals := P.image (cost a b ω)
  have hset : {t | ∃ p, goodPath x y p ∧ t = cost a b ω p} = (vals : Set ℝ) := by
    classical
    ext t
    change (∃ p, goodPath x y p ∧ t = cost a b ω p) ↔ t ∈ vals
    simp only [P, vals, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, eq_comm]
  have heq : passageTime a b ω x y = sInf {t | ∃ p, goodPath x y p ∧ t = cost a b ω p} := by
    unfold passageTime
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq, goodPath, cost]
    constructor
    · rintro ⟨p, hs, ht, hnd, hc, he⟩
      exact ⟨p, ⟨hs, ht, hnd, hc⟩, he⟩
    · rintro ⟨p, ⟨hs, ht, hnd, hc⟩, he⟩
      exact ⟨p, hs, ht, hnd, hc, he⟩
  classical
  rw [heq,hset]
  exact csInf_le vals.bddBelow (Finset.mem_image.mpr ⟨p, (Set.Finite.mem_toFinset (goodPath_finite (x := x) (y := y))).mpr hp, rfl⟩)

/-- In the exact box model an edge increment belongs to the unit interval after
normalization by the difference between the two edge weights. -/
theorem first_increment {d n : ℕ} (a b : ℝ) (hab : a < b) (ω : Edge d n → Bool)
    [DecidableEq (Edge d n)] (e : Edge d n) (x y : Box d n)
    (hP : ∃ p, goodPath x y p) :
    let g := (passageTime a b (setEdge ω e true) x y -
      passageTime a b (setEdge ω e false) x y) / (b-a)
    0 ≤ g ∧ g ≤ 1 := by
  obtain ⟨pl, hpl, hl⟩ := passageTime_witness a b (setEdge ω e false) hP
  obtain ⟨ph, hph, hh⟩ := passageTime_witness a b (setEdge ω e true) hP
  have hpL := passageTime_le_path_cost a b (setEdge ω e false) hph
  have hpH := passageTime_le_path_cost a b (setEdge ω e true) hpl
  have dh := path_cost_promote a b ω e hph.2.2.1
  have dl := path_cost_promote a b ω e hpl.2.2.1
  have dha : 0 ≤ cost a b (setEdge ω e true) ph - cost a b (setEdge ω e false) ph := by
    rw [dh]
    split_ifs <;> linarith
  have dla : cost a b (setEdge ω e true) pl - cost a b (setEdge ω e false) pl ≤ b-a := by
    rw [dl]
    split_ifs <;> linarith
  have hab' : 0 < b-a := sub_pos.mpr hab
  dsimp
  exact ⟨div_nonneg (by linarith) hab'.le, (div_le_iff₀ hab').mpr (by linarith)⟩

end OMA.FPPParityModel

namespace OMA.FPPParityModel

open Classical in
/-- Insert one distinguished edge into an alternating perturbation sum. -/
theorem mixed_insert {d n : ℕ} (a b : ℝ) (x y : Box d n)
    (S : Finset (Edge d n)) (ω : Edge d n → Bool) (e : Edge d n) (hn : e ∉ S) :
    mixedDifference a b x y (insert e S) ω =
      mixedDifference a b x y S (setEdge ω e true) -
      mixedDifference a b x y S (setEdge ω e false) := by
  classical
  unfold mixedDifference
  rw [Finset.sum_powerset_insert hn]
  have hneg (T : Finset (Edge d n)) (hT : T ∈ S.powerset) :
      (-1 : ℝ) ^ ((insert e S).card - T.card) *
        passageTime a b (fun v => if v ∈ insert e S then decide (v ∈ T) else ω v) x y =
        -((-1 : ℝ) ^ (S.card - T.card) *
          passageTime a b (fun v => if v ∈ S then decide (v ∈ T) else setEdge ω e false v) x y) := by
    have sub := Finset.mem_powerset.mp hT
    have hcard : T.card ≤ S.card := Finset.card_le_card sub
    have hTn : e ∉ T := fun h => hn (sub h)
    have hpow : (insert e S).card - T.card = (S.card - T.card)+1 := by
      rw [Finset.card_insert_of_notMem hn]
      omega
    have hE : (fun v => if v ∈ insert e S then decide (v ∈ T) else ω v) =
        (fun v => if v ∈ S then decide (v ∈ T) else setEdge ω e false v) := by
      funext v
      by_cases hv : v=e
      · subst v
        simp [hn, hTn, setEdge]
      · simp [Finset.mem_insert, hv, setEdge]
    rw [hpow, pow_succ, hE]
    ring
  have hpos (T : Finset (Edge d n)) (hT : T ∈ S.powerset) :
      (-1 : ℝ) ^ ((insert e S).card - (insert e T).card) *
        passageTime a b (fun v => if v ∈ insert e S then decide (v ∈ insert e T) else ω v) x y =
        (-1 : ℝ) ^ (S.card - T.card) *
          passageTime a b (fun v => if v ∈ S then decide (v ∈ T) else setEdge ω e true v) x y := by
    have sub := Finset.mem_powerset.mp hT
    have hTn : e ∉ T := fun h => hn (sub h)
    have hpow : (insert e S).card - (insert e T).card = S.card - T.card := by
      rw [Finset.card_insert_of_notMem hn, Finset.card_insert_of_notMem hTn]
      omega
    have hE : (fun v => if v ∈ insert e S then decide (v ∈ insert e T) else ω v) =
        (fun v => if v ∈ S then decide (v ∈ T) else setEdge ω e true v) := by
      funext v
      by_cases hv : v=e
      · subst v
        simp [hn, setEdge]
      · simp [Finset.mem_insert, hv, setEdge]
    rw [hpow, hE]
  rw [Finset.sum_congr rfl hneg, Finset.sum_congr rfl hpos, Finset.sum_neg_distrib]
  ring

end OMA.FPPParityModel

namespace OMA.FPPGridParity

private def color {d : ℕ} (x : Fin d → ℤ) : ZMod 2 := ∑ i, (x i : ZMod 2)

private def adjacent {d : ℕ} (x y : Fin d → ℤ) : Prop :=
  (∑ i, (x i-y i).natAbs) = 1

private theorem cast_abs (x : ℤ) : (x.natAbs : ZMod 2) = (x : ZMod 2) := by
  have hcast (m : ℕ) : ((m : ℤ) : ZMod 2) = (m : ZMod 2) := Int.cast_natCast _
  rw [← hcast]
  by_cases h : 0 ≤ x
  · have hx : (x.natAbs : ℤ) = x := by omega
    rw [hx]
  · have hx : (x.natAbs : ℤ) = -x := by omega
    rw [hx, Int.cast_neg]
    calc
      _ = (x : ZMod 2) - 2 * (x : ZMod 2) := by ring
      _ = _ := by rw [show (2 : ZMod 2) = 0 by decide, zero_mul, sub_zero]

theorem adjacent_flip {d : ℕ} {x y : Fin d → ℤ} (h : adjacent x y) :
    color x - color y = 1 := by
  have eq := congrArg (fun n : ℕ => (n : ZMod 2)) h
  change ((↑(∑ i : Fin d, (x i-y i).natAbs) : ZMod 2) = 1) at eq
  simp only [Nat.cast_sum, cast_abs, Int.cast_sub, Finset.sum_sub_distrib] at eq
  exact eq

/-- The parity of the edge count of a grid path is fixed by its endpoints. -/
theorem parity_from_endpoints {d : ℕ} (p : List (Fin d → ℤ)) (x y : Fin d → ℤ)
    (start : p.head? = some x) (finish : p.getLast? = some y) (chain : p.IsChain adjacent) :
    ((p.length - 1 : ℕ) : ZMod 2) = color x - color y := by
  induction p generalizing x y with
  | nil => simp at start
  | cons a tail ih =>
    simp only [List.head?_cons,Option.some.injEq] at start
    subst x
    cases tail with
    | nil =>
      simp at finish
      subst y
      simp
    | cons b rest =>
      obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp chain
      have hold : (b::rest).getLast? = some y := by simpa using finish
      have hp := ih b y rfl hold ht
      have hflip := adjacent_flip hab
      have hlen : (a::b::rest).length - 1 = ((b::rest).length - 1) + 1 := by simp
      rw [hlen, Nat.cast_add, Nat.cast_one, hp, ← hflip]
      ring

end OMA.FPPGridParity

namespace OMA.FPPPathIntegrality

/-- If twice the lower edge weight is an integral multiple of the weight difference,
the normalized difference of two path costs is integral whenever the paths have the
same parity of length. -/
theorem path_cost_difference
    {lo hi : ℝ} {multiplier l₁ l₂ h₁ h₂ : ℕ}
    (weight : 2 * lo = (multiplier : ℝ) * (hi-lo))
    (w : lo < hi) (parity : l₁ % 2 = l₂ % 2) :
    ∃ q : ℤ,
      ((lo * l₁ + (hi-lo) * h₁) - (lo * l₂ + (hi-lo) * h₂)) / (hi-lo) = q := by
  have h1 : (l₁ : ℝ) = 2 * (l₁/2 : ℕ) + (l₁%2 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div l₁ 2).symm.trans (by ac_rfl)
  have h2 : (l₂ : ℝ) = 2 * (l₂/2 : ℕ) + (l₂%2 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div l₂ 2).symm.trans (by ac_rfl)
  use (multiplier : ℤ) * (((l₁ / 2 : ℕ) : ℤ) - ((l₂ / 2 : ℕ) : ℤ)) +
    (h₁ : ℤ) - (h₂ : ℤ)
  apply (div_eq_iff (sub_ne_zero.mpr w.ne')).mpr
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  rw [h1,h2,parity]
  calc
    _ = (2*lo)*((l₁/2 : ℕ) - ((l₂/2 : ℕ) : ℝ)) + (hi-lo)*((h₁ : ℝ) - h₂) := by ring
    _ = _ := by rw [weight]; ring

/-- Changing every path's cost by zero or one changes the minimum by zero or one. -/
theorem min_increment {ι : Type*} [DecidableEq ι] (paths : Finset ι)
    (nonempty : paths.Nonempty) (lo hi : ι → ℤ)
    (pointwise : ∀ p ∈ paths, lo p ≤ hi p ∧ hi p ≤ lo p + 1) :
    let l := (paths.image lo).min' (nonempty.image lo)
    let h := (paths.image hi).min' (nonempty.image hi)
    0 ≤ h-l ∧ h-l ≤ 1 := by
  classical
  let l := (paths.image lo).min' (nonempty.image lo)
  let h := (paths.image hi).min' (nonempty.image hi)
  have hmLo : l ∈ paths.image lo := Finset.min'_mem _ _
  have hmHi : h ∈ paths.image hi := Finset.min'_mem _ _
  obtain ⟨pl, hpl, hl⟩ := Finset.mem_image.mp hmLo
  obtain ⟨ph, hph, hh⟩ := Finset.mem_image.mp hmHi
  have hlo : l ≤ lo ph := (paths.image lo).min'_le _ (Finset.mem_image_of_mem lo hph)
  have hhi : h ≤ hi pl := (paths.image hi).min'_le _ (Finset.mem_image_of_mem hi hpl)
  have h1 := (pointwise ph hph).1
  have h2 := (pointwise pl hpl).2
  change 0 ≤ h-l ∧ h-l ≤ 1
  omega

end OMA.FPPPathIntegrality

namespace OMA.FPPParityModel

private theorem length_mod_two {d n : ℕ} {x y : Box d n}
    {p q : List (Box d n)} (hp : goodPath x y p) (hq : goodPath x y q) :
    (p.length - 1) % 2 = (q.length - 1) % 2 := by
  have parity (v : List (Box d n)) (hv : goodPath x y v) :
      (((v.length - 1 : ℕ)) : ZMod 2) =
        OMA.FPPGridParity.color x.val - OMA.FPPGridParity.color y.val := by
    have e := OMA.FPPGridParity.parity_from_endpoints (v.map Subtype.val) x.val y.val
      (by rw [List.head?_map, hv.1]; rfl)
      (by rw [List.getLast?_map, hv.2.1]; rfl)
      ((List.isChain_map Subtype.val).mpr hv.2.2.2)
    simpa only [List.length_map] using e
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mp ((parity p hp).trans (parity q hq).symm)

/-- The normalized difference between passage times in two environments is integral
at half-integral ratios of low weight to weight increment. -/
theorem passage_integral {d n : ℕ} {a b : ℝ} (hab : a < b) {m : ℕ}
    (hweight : 2*a = m*(b-a)) (ω₁ ω₂ : Edge d n → Bool)
    (x y : Box d n) (hP : ∃ p, goodPath x y p) :
    ∃ z : ℤ, (passageTime a b ω₁ x y - passageTime a b ω₂ x y) / (b-a) = z := by
  obtain ⟨p, hp, h1⟩ := passageTime_witness a b ω₁ hP
  obtain ⟨q, hq, h2⟩ := passageTime_witness a b ω₂ hP
  rw [h1, h2, exact_count_cost, exact_count_cost]
  exact OMA.FPPPathIntegrality.path_cost_difference hweight hab (length_mod_two hp hq)

end OMA.FPPParityModel

namespace OMA.FPPIntegerFifth

/-- The alternating sum on a binary-indexed four-dimensional cube. -/
private def alternating {R : Type*} [AddGroup R] (g : Fin 16 → R) : R :=
  g 0 - g 1 - g 2 + g 3 - g 4 + g 5 + g 6 - g 7 -
    g 8 + g 9 + g 10 - g 11 + g 12 - g 13 - g 14 + g 15

/-- A coordinate two-face of the cube. The base has zeroes at the two varying bits. -/
private def face {R : Type*} [AddGroup R] (g : Fin 16 → R) (i j : Fin 4) (base : Fin 16) : R :=
  g (base + (Fin.ofNat 16 (2 ^ i.val)) + (Fin.ofNat 16 (2 ^ j.val))) -
    g (base + (Fin.ofNat 16 (2 ^ i.val))) -
    g (base + (Fin.ofNat 16 (2 ^ j.val))) + g base

set_option maxHeartbeats 1200000 in
private theorem no_checkerboard (g : Fin 16 → ℤ)
    (bounds : ∀ m, 0 ≤ g m ∧ g m ≤ 1)
    (h3 : g 3 - g 1 - g 2 + g 0 = 1)
    (h5 : g 5 - g 1 - g 4 + g 0 = 1)
    (h6 : g 6 - g 2 - g 4 + g 0 = 1)
    (h9 : g 9 - g 1 - g 8 + g 0 = 1)
    (h10 : g 10 - g 2 - g 8 + g 0 = 1)
    (h12 : g 12 - g 4 - g 8 + g 0 = 1)
    (h7 : g 7 - g 3 - g 5 + g 1 = -1)
    (h11 : g 11 - g 3 - g 9 + g 1 = -1)
    (h13 : g 13 - g 5 - g 9 + g 1 = -1)
    (h14 : g 14 - g 6 - g 10 + g 2 = -1)
    (h15 : g 15 - g 7 - g 11 + g 3 = 1) : False := by
  have a0 := bounds 0
  have a1 := bounds 1
  have a2 := bounds 2
  have a3 := bounds 3
  have a4 := bounds 4
  have a5 := bounds 5
  have a6 := bounds 6
  have a7 := bounds 7
  have a8 := bounds 8
  have a9 := bounds 9
  have a10 := bounds 10
  have a11 := bounds 11
  have a12 := bounds 12
  have a13 := bounds 13
  have a14 := bounds 14
  have a15 := bounds 15
  by_cases e0 : g 0 = 0
  · linarith only [e0,h3,h5,h9,h11,h7,h15,a1.1,a2.1,a3.2,a4.1,
      a5.2,a8.1,a9.2,a15.2]
  · have e0' : g 0 = 1 := by omega
    have p12 : g 1 + g 2 ≤ 1 := by linarith only [e0', h3, a3.2]
    have p14 : g 1 + g 4 ≤ 1 := by linarith only [e0', h5, a5.2]
    have p18 : g 1 + g 8 ≤ 1 := by linarith only [e0', h9, a9.2]
    have p24 : g 2 + g 4 ≤ 1 := by linarith only [e0', h6, a6.2]
    have p28 : g 2 + g 8 ≤ 1 := by linarith only [e0', h10, a10.2]
    have p48 : g 4 + g 8 ≤ 1 := by linarith only [e0', h12, a12.2]
    have t124 : 1 ≤ g 1 + g 2 + g 4 := by linarith only [e0', h3, h5, h7, a7.1]
    have t128 : 1 ≤ g 1 + g 2 + g 8 := by linarith only [e0', h3, h9, h11, a11.1]
    have t148 : 1 ≤ g 1 + g 4 + g 8 := by linarith only [e0', h5, h9, h13, a13.1]
    have t248 : 1 ≤ g 2 + g 4 + g 8 := by linarith only [e0', h6, h10, h14, a14.1]
    clear h3 h5 h6 h9 h10 h12 h7 h11 h13 h14 h15 a0 a3 a5 a6 a7 a9 a10 a11 a12 a13 a14 a15
    by_cases e1 : g 1 = 0
    · by_cases e2 : g 2 = 0
      · omega
      · omega
    · omega

private theorem saturate (u v w z : ℤ)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) (hz : |z| ≤ 1)
    (h : 4 ≤ u-v-w+z) : u = 1 ∧ v = -1 ∧ w = -1 ∧ z = 1 := by
  rw [abs_le] at hu hv hw hz
  omega

/-- Integral cube values in the unit interval with bounded two-faces
have alternating four-dimensional sum at most three. -/
theorem upper (g : Fin 16 → ℤ) (hr : ∀ m, 0 ≤ g m ∧ g m ≤ 1)
    (hf : ∀ (i j : Fin 4) (base : Fin 16), i < j →
      base.val.testBit i.val = false → base.val.testBit j.val = false →
      |face g i j base| ≤ 1) : alternating g ≤ 3 := by
  by_contra! h
  have h4 : 4 ≤ alternating g := by omega
  unfold alternating at h4
  have h01 := saturate (face g 0 1 0) (face g 0 1 4) (face g 0 1 8) (face g 0 1 12)
    (hf 0 1 0 (by decide) (by decide) (by decide))
    (hf 0 1 4 (by decide) (by decide) (by decide))
    (hf 0 1 8 (by decide) (by decide) (by decide))
    (hf 0 1 12 (by decide) (by decide) (by decide))
    (by change 4 ≤ (g 3 - g 1 - g 2 + g 0) - (g 7 - g 5 - g 6 + g 4) - (g 11 - g 9 - g 10 + g 8) + (g 15 - g 13 - g 14 + g 12); linarith)
  have h02 := saturate (face g 0 2 0) (face g 0 2 2) (face g 0 2 8) (face g 0 2 10)
    (hf 0 2 0 (by decide) (by decide) (by decide))
    (hf 0 2 2 (by decide) (by decide) (by decide))
    (hf 0 2 8 (by decide) (by decide) (by decide))
    (hf 0 2 10 (by decide) (by decide) (by decide))
    (by change 4 ≤ (g 5 - g 1 - g 4 + g 0) - (g 7 - g 3 - g 6 + g 2) - (g 13 - g 9 - g 12 + g 8) + (g 15 - g 11 - g 14 + g 10); linarith)
  have h03 := saturate (face g 0 3 0) (face g 0 3 2) (face g 0 3 4) (face g 0 3 6)
    (hf 0 3 0 (by decide) (by decide) (by decide))
    (hf 0 3 2 (by decide) (by decide) (by decide))
    (hf 0 3 4 (by decide) (by decide) (by decide))
    (hf 0 3 6 (by decide) (by decide) (by decide))
    (by change 4 ≤ (g 9 - g 1 - g 8 + g 0) - (g 11 - g 3 - g 10 + g 2) - (g 13 - g 5 - g 12 + g 4) + (g 15 - g 7 - g 14 + g 6); linarith)
  have h12 := saturate (face g 1 2 0) (face g 1 2 1) (face g 1 2 8) (face g 1 2 9)
    (hf 1 2 0 (by decide) (by decide) (by decide))
    (hf 1 2 1 (by decide) (by decide) (by decide))
    (hf 1 2 8 (by decide) (by decide) (by decide))
    (hf 1 2 9 (by decide) (by decide) (by decide))
    (by change 4 ≤ (g 6 - g 2 - g 4 + g 0) - (g 7 - g 3 - g 5 + g 1) - (g 14 - g 10 - g 12 + g 8) + (g 15 - g 11 - g 13 + g 9); linarith)
  have h13 := saturate (face g 1 3 0) (face g 1 3 1) (face g 1 3 4) (face g 1 3 5)
    (hf 1 3 0 (by decide) (by decide) (by decide))
    (hf 1 3 1 (by decide) (by decide) (by decide))
    (hf 1 3 4 (by decide) (by decide) (by decide))
    (hf 1 3 5 (by decide) (by decide) (by decide))
    (by change 4 ≤ (g 10 - g 2 - g 8 + g 0) - (g 11 - g 3 - g 9 + g 1) - (g 14 - g 6 - g 12 + g 4) + (g 15 - g 7 - g 13 + g 5); linarith)
  have h23 := saturate (face g 2 3 0) (face g 2 3 1) (face g 2 3 2) (face g 2 3 3)
    (hf 2 3 0 (by decide) (by decide) (by decide))
    (hf 2 3 1 (by decide) (by decide) (by decide))
    (hf 2 3 2 (by decide) (by decide) (by decide))
    (hf 2 3 3 (by decide) (by decide) (by decide))
    (by change 4 ≤ (g 12 - g 4 - g 8 + g 0) - (g 13 - g 5 - g 9 + g 1) - (g 14 - g 6 - g 10 + g 2) + (g 15 - g 7 - g 11 + g 3); linarith)
  exact no_checkerboard g hr
    h01.1
    h02.1
    h12.1
    h03.1
    h13.1
    h23.1
    h12.2.1
    h13.2.1
    h23.2.1
    h23.2.2.1
    h23.2.2.2

theorem bound (g : Fin 16 → ℤ) (hr : ∀ m, 0 ≤ g m ∧ g m ≤ 1)
    (hf : ∀ (i j : Fin 4) (base : Fin 16), i < j →
      base.val.testBit i.val = false → base.val.testBit j.val = false →
      |face g i j base| ≤ 1) : |alternating g| ≤ 3 := by
  have hp := upper g hr hf
  let g' (m : Fin 16) := 1 - g m
  have h' : ∀ (i j : Fin 4) (base : Fin 16), face g' i j base = -face g i j base := by
    intro i j b
    unfold face g'
    ring
  have hl := upper g' (fun m => by dsimp [g']; have := hr m; omega)
    (by intro i j b hij hi hj; rw [h', abs_neg]; exact hf i j b hij hi hj)
  have ha : alternating g' = -alternating g := by
    unfold alternating g'
    ring
  rw [ha] at hl
  rw [abs_le]
  omega

/-- Real increments with integer values satisfy the same bound. -/
theorem real_bound (g : Fin 16 → ℝ) (hr : ∀ m, 0 ≤ g m ∧ g m ≤ 1)
    (integral : ∀ m, ∃ z : ℤ, g m = z)
    (hf : ∀ (i j : Fin 4) (base : Fin 16), i < j →
      base.val.testBit i.val = false → base.val.testBit j.val = false →
      |face g i j base| ≤ 1) : |alternating g| ≤ 3 := by
  choose z hz using integral
  have hq : ∀ m, 0 ≤ z m ∧ z m ≤ 1 := by
    intro m
    have hh := hr m
    rw [hz] at hh
    exact_mod_cast hh
  have hcast (i j : Fin 4) (m : Fin 16) : ((face z i j m : ℤ) : ℝ) = face g i j m := by
    simp only [face, hz, Int.cast_add, Int.cast_sub]
  have hb := bound z hq (fun i j m hij hi hj => by
    have h := hf i j m hij hi hj
    rw [← hcast] at h
    exact_mod_cast h)
  have hc : ((alternating z : ℤ) : ℝ) = alternating g := by
    simp only [alternating, hz, Int.cast_add, Int.cast_sub]
  rw [← hc]
  exact_mod_cast hb

end OMA.FPPIntegerFifth

namespace OMA.FPPParityModel

private noncomputable def withBits {A : Type*} (E : Fin 4 → A) (ω : A → Bool)
    (mask : Fin 16) (x : A) : Bool := by
  classical
  exact if h : ∃ i, E i=x then mask.val.testBit (Classical.choose h).val else ω x

private theorem withBits_self {A : Type*} {E : Fin 4 → A} (hE : Function.Injective E)
    (ω : A → Bool) (mask : Fin 16) (i : Fin 4) :
    withBits E ω mask (E i) = mask.val.testBit i.val := by
  classical
  unfold withBits
  have h : ∃ j, E j=E i := ⟨i,rfl⟩
  rw [dif_pos h, hE (Classical.choose_spec h)]

private theorem withBits_off {A : Type*} {E : Fin 4 → A} (ω : A → Bool) (mask : Fin 16)
    {x : A} (h : ¬ ∃ i, E i=x) : withBits E ω mask x = ω x := by
  classical
  unfold withBits
  rw [dif_neg h]

private theorem bits_add_power : ∀ (m : Fin 16) (i j : Fin 4),
    m.val.testBit i.val = false →
    (m + Fin.ofNat 16 (2^i.val)).val.testBit j.val =
      if j=i then true else m.val.testBit j.val := by
  decide +kernel

open Classical in
private theorem bits_false {A : Type*} [DecidableEq A] {E : Fin 4 → A} (hE : Function.Injective E)
    (ω : A → Bool) (m : Fin 16) (i : Fin 4) (hbit : m.val.testBit i.val = false) :
    setEdge (withBits E ω m) (E i) false = withBits E ω m := by
  funext x
  by_cases ex : x=E i
  · subst x
    simp [setEdge, withBits_self hE _ _ _, hbit]
  · simp [setEdge, ex]

open Classical in
private theorem bits_true {A : Type*} [DecidableEq A] {E : Fin 4 → A} (hE : Function.Injective E)
    (ω : A → Bool) (m : Fin 16) (i : Fin 4) (hbit : m.val.testBit i.val = false) :
    setEdge (withBits E ω m) (E i) true =
      withBits E ω (m + Fin.ofNat 16 (2^i.val)) := by
  funext x
  by_cases hx : ∃ j, E j=x
  · obtain ⟨j,rfl⟩ := hx
    rw [withBits_self hE, bits_add_power _ _ _ hbit]
    unfold setEdge
    simp [hE.eq_iff, withBits_self hE _ _ _]
  · rw [withBits_off ω _ hx]
    unfold setEdge
    rw [if_neg (fun eq => hx ⟨i,eq.symm⟩), withBits_off ω _ hx]

theorem mixed_empty {d n : ℕ} (a b : ℝ) (x y : Box d n) (ω : Edge d n → Bool) :
    mixedDifference a b x y ∅ ω = passageTime a b ω x y := by
  classical
  simp [mixedDifference]

open Classical in
/-- Each two-face of the distinguished first increment is one normalized
third derivative in the exact box model. -/
theorem face_inc_eq {d n : ℕ} (a b : ℝ) (x y : Box d n) (ω : Edge d n → Bool)
    (E : Fin 4 → Edge d n) (he : Function.Injective E) (e : Edge d n)
    (hd : ∀ i, E i ≠ e) (i j : Fin 4) (hij : i ≠ j) (base : Fin 16)
    (hi : base.val.testBit i.val = false) (hj : base.val.testBit j.val = false) :
    let g : Fin 16 → ℝ := fun m =>
      (passageTime a b (setEdge (withBits E ω m) e true) x y -
        passageTime a b (setEdge (withBits E ω m) e false) x y)/(b-a)
    OMA.FPPIntegerFifth.face g i j base =
      mixedDifference a b x y {E i, E j, e} (withBits E ω base)/(b-a) := by
  classical
  let m := withBits E ω base
  have hab : E i ≠ E j := (he.ne_iff).mpr hij
  have H₁ (σ : Edge d n → Bool) :
      mixedDifference a b x y {E i, E j, e} σ =
        mixedDifference a b x y {E j, e} (setEdge σ (E i) true) -
        mixedDifference a b x y {E j, e} (setEdge σ (E i) false) := by
    exact mixed_insert a b x y {E j, e} σ (E i) (by simp [hab, hd])
  have H₂ (σ : Edge d n → Bool) :
      mixedDifference a b x y {E j, e} σ =
        mixedDifference a b x y {e} (setEdge σ (E j) true) -
        mixedDifference a b x y {e} (setEdge σ (E j) false) := by
    exact mixed_insert a b x y {e} σ (E j) (by simp [hd])
  have H₃ (σ : Edge d n → Bool) :
      mixedDifference a b x y {e} σ =
        passageTime a b (setEdge σ e true) x y - passageTime a b (setEdge σ e false) x y := by
    rw [show ({e} : Finset (Edge d n)) = insert e ∅ by simp]
    rw [mixed_insert a b x y ∅ σ e (by simp), mixed_empty, mixed_empty]
  have H₄ :
      (base + Fin.ofNat 16 (2^i.val)).val.testBit j.val = false := by
    rw [bits_add_power _ _ _ hi, if_neg (Ne.symm hij), hj]
  dsimp only
  rw [H₁, H₂, H₂]
  simp only [bits_true he ω base i hi, bits_false he ω base i hi]
  rw [bits_true he ω _ j H₄, bits_false he ω _ j H₄]
  rw [bits_true he ω base j hj, bits_false he ω base j hj]
  simp only [H₃, OMA.FPPIntegerFifth.face]
  ring

end OMA.FPPParityModel

namespace OMA.FPPParityModel

open Classical in
theorem order5_coordinate_eq {d n : ℕ} (a b : ℝ) (x y : Box d n)
    (ω : Edge d n → Bool) (E : Fin 4 → Edge d n) (he : Function.Injective E)
    (e : Edge d n) (hd : ∀ i, E i ≠ e) :
    let g : Fin 16 → ℝ := fun m =>
      (passageTime a b (setEdge (withBits E ω m) e true) x y -
       passageTime a b (setEdge (withBits E ω m) e false) x y)/(b-a)
    mixedDifference a b x y {E 0,E 1,E 2,E 3,e} ω / (b-a) =
      OMA.FPPIntegerFifth.alternating g := by
  classical
  have hne (i j : Fin 4) (h : i ≠ j) : E i ≠ E j := (he.ne_iff).mpr h
  have h01 := hne 0 1 (by decide)
  have h02 := hne 0 2 (by decide)
  have h03 := hne 0 3 (by decide)
  have h12 := hne 1 2 (by decide)
  have h13 := hne 1 3 (by decide)
  have h23 := hne 2 3 (by decide)
  have h₀ (σ : Edge d n → Bool) := mixed_insert a b x y {E 1,E 2,E 3,e}
    σ (E 0) (by simp [h01,h02,h03,hd])
  have h₁ (σ : Edge d n → Bool) := mixed_insert a b x y {E 2,E 3,e}
    σ (E 1) (by simp [h12,h13,hd])
  have h₂ (σ : Edge d n → Bool) := mixed_insert a b x y {E 3,e}
    σ (E 2) (by simp [h23,hd])
  have h₃ (σ : Edge d n → Bool) := mixed_insert a b x y {e} σ (E 3) (by simp [hd])
  have h₄ (σ : Edge d n → Bool) :
      mixedDifference a b x y {e} σ = passageTime a b (setEdge σ e true) x y -
          passageTime a b (setEdge σ e false) x y := by
    simpa only [Finset.insert_empty, mixed_empty] using
      mixed_insert a b x y ∅ σ e (by simp)
  have henv (m : Fin 16) :
      setEdge (setEdge (setEdge (setEdge ω (E 0) (m.val.testBit 0))
        (E 1) (m.val.testBit 1)) (E 2) (m.val.testBit 2)) (E 3) (m.val.testBit 3) =
          withBits E ω m := by
    funext r
    by_cases h : ∃ i, E i=r
    · obtain ⟨i,rfl⟩ := h
      rw [withBits_self he]
      fin_cases i <;> simp [setEdge, h01,h02,h03,h12,h13,h23]
    · rw [withBits_off ω _ h]
      have h' (i : Fin 4) : r ≠ E i := fun eq => h ⟨i,eq.symm⟩
      simp [setEdge,h']
  dsimp only
  simp only [h₀,h₁,h₂,h₃,h₄,OMA.FPPIntegerFifth.alternating]
  -- Replace the sixteen nested assignments using their binary encodings.
  have henv0 : setEdge (setEdge (setEdge (setEdge (ω) (E 0) false) (E 1) false) (E 2) false) (E 3) false = withBits E ω 0 := henv 0
  have henv1 : setEdge (setEdge (setEdge (setEdge (ω) (E 0) true) (E 1) false) (E 2) false) (E 3) false = withBits E ω 1 := henv 1
  have henv2 : setEdge (setEdge (setEdge (setEdge (ω) (E 0) false) (E 1) true) (E 2) false) (E 3) false = withBits E ω 2 := henv 2
  have henv3 : setEdge (setEdge (setEdge (setEdge (ω) (E 0) true) (E 1) true) (E 2) false) (E 3) false = withBits E ω 3 := henv 3
  have henv4 : setEdge (setEdge (setEdge (setEdge (ω) (E 0) false) (E 1) false) (E 2) true) (E 3) false = withBits E ω 4 := henv 4
  have henv5 : setEdge (setEdge (setEdge (setEdge (ω) (E 0) true) (E 1) false) (E 2) true) (E 3) false = withBits E ω 5 := henv 5
  have henv6 : setEdge (setEdge (setEdge (setEdge (ω) (E 0) false) (E 1) true) (E 2) true) (E 3) false = withBits E ω 6 := henv 6
  have henv7 : setEdge (setEdge (setEdge (setEdge (ω) (E 0) true) (E 1) true) (E 2) true) (E 3) false = withBits E ω 7 := henv 7
  have henv8 : setEdge (setEdge (setEdge (setEdge (ω) (E 0) false) (E 1) false) (E 2) false) (E 3) true = withBits E ω 8 := henv 8
  have henv9 : setEdge (setEdge (setEdge (setEdge (ω) (E 0) true) (E 1) false) (E 2) false) (E 3) true = withBits E ω 9 := henv 9
  have henv10 : setEdge (setEdge (setEdge (setEdge (ω) (E 0) false) (E 1) true) (E 2) false) (E 3) true = withBits E ω 10 := henv 10
  have henv11 : setEdge (setEdge (setEdge (setEdge (ω) (E 0) true) (E 1) true) (E 2) false) (E 3) true = withBits E ω 11 := henv 11
  have henv12 : setEdge (setEdge (setEdge (setEdge (ω) (E 0) false) (E 1) false) (E 2) true) (E 3) true = withBits E ω 12 := henv 12
  have henv13 : setEdge (setEdge (setEdge (setEdge (ω) (E 0) true) (E 1) false) (E 2) true) (E 3) true = withBits E ω 13 := henv 13
  have henv14 : setEdge (setEdge (setEdge (setEdge (ω) (E 0) false) (E 1) true) (E 2) true) (E 3) true = withBits E ω 14 := henv 14
  have henv15 : setEdge (setEdge (setEdge (setEdge (ω) (E 0) true) (E 1) true) (E 2) true) (E 3) true = withBits E ω 15 := henv 15
  simp only [henv0,henv1,henv2,henv3,henv4,henv5,henv6,henv7,henv8,henv9,henv10,henv11,henv12,henv13,henv14,henv15]
  ring

end OMA.FPPParityModel

namespace OMA.FPPParityModel

private theorem passage_no_path {d n : ℕ} {x y : Box d n}
    (hP : ¬ ∃ p, goodPath x y p) (a b : ℝ) (ω : Edge d n → Bool) :
    passageTime a b ω x y = 0 := by
  unfold passageTime
  rw [show {t : ℝ | ∃ p : List (Box d n), p.head? = some x ∧ p.getLast? = some y ∧
      p.Nodup ∧ p.IsChain adjacent ∧
      t = ((p.zip p.tail).map fun uv => if ω (s(uv.1,uv.2)) then b else a).sum}
      = ∅ by
    ext t
    constructor
    · rintro ⟨p,hx,hy,hn,hc,_⟩
      exact (hP ⟨p,hx,hy,hn,hc⟩).elim
    · simp]
  exact Real.sInf_empty

set_option maxHeartbeats 600000 in
theorem order_five {d n : ℕ} {x y : Box d n} {a b : ℝ} (hab : a < b)
    (hweight : ∃ m : ℕ, 2*a = m*(b-a))
    (hthird : ∀ (T : Finset (Edge d n)) (σ : Edge d n → Bool), T.card = 3 →
      (∀ v ∈ T, isGridEdge v) → |mixedDifference a b x y T σ / (b-a)| ≤ 1)
    (S : Finset (Edge d n)) (ω : Edge d n → Bool) (hS : S.card = 5)
    (hgrid : ∀ v ∈ S, isGridEdge v) :
    |mixedDifference a b x y S ω / (b-a)| ≤ 3 := by
  classical
  by_cases hP : ∃ p, goodPath x y p
  · obtain ⟨m,hm⟩ := hweight
    let idx : Fin 5 ≃ {v // v ∈ S} :=
      (Fintype.equivFinOfCardEq (by simpa using hS)).symm
    let E (i : Fin 4) : Edge d n := (idx i.castSucc).val
    let e : Edge d n := (idx 4).val
    have hidx : Function.Injective (fun i => (idx i).val) :=
      Subtype.val_injective.comp idx.injective
    have he : Function.Injective E := hidx.comp (Fin.castSucc_injective 4)
    have hd (i : Fin 4) : E i ≠ e := by
      intro hh
      have hi := congrArg Fin.val (hidx hh)
      have hi' := i.isLt
      change i.val = 4 at hi
      omega
    have memE (i : Fin 4) : E i ∈ S := (idx i.castSucc).property
    have meme : e ∈ S := (idx 4).property
    have hset : S = {E 0, E 1, E 2, E 3,e} := by
      ext v
      constructor
      · intro hv
        obtain ⟨i,hi⟩ := idx.surjective ⟨v,hv⟩
        have hv' : (idx i).val = v := congrArg Subtype.val hi
        rw [← hv']
        fin_cases i <;> simp [E,e]
      · intro hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        exacts [memE 0,memE 1,memE 2,memE 3,meme]
    let g : Fin 16 → ℝ := fun k =>
      (passageTime a b (setEdge (withBits E ω k) e true) x y -
       passageTime a b (setEdge (withBits E ω k) e false) x y)/(b-a)
    rw [hset,order5_coordinate_eq a b x y ω E he e hd]
    apply OMA.FPPIntegerFifth.real_bound g
    · intro k
      exact first_increment a b hab (withBits E ω k) e x y hP
    · intro k
      exact passage_integral hab hm _ _ x y hP
    · intro i j k hij hi hj
      rw [face_inc_eq a b x y ω E he e hd i j hij.ne k hi hj]
      have hne : E i ≠ E j := (he.ne_iff).mpr hij.ne
      apply hthird
      · simp [Finset.card_insert_of_notMem, hne, hd]
      · intro v hv
        apply hgrid
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        exacts [memE i, memE j, meme]
  · simp [mixedDifference, passage_no_path hP]

end OMA.FPPParityModel

namespace OMA.FPPParityModel

private theorem next_bound {d n : ℕ} {x y : Box d n} {a b : ℝ}
    {k : ℕ} {C : ℝ}
    (hprev : ∀ (T : Finset (Edge d n)) (σ : Edge d n → Bool), T.card = k →
      (∀ v ∈ T, isGridEdge v) → |mixedDifference a b x y T σ / (b-a)| ≤ C)
    (S : Finset (Edge d n)) (ω : Edge d n → Bool) (hS : S.card = k+1)
    (hgrid : ∀ v ∈ S, isGridEdge v) :
    |mixedDifference a b x y S ω / (b-a)| ≤ 2*C := by
  classical
  have hnon : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e,he⟩ := hnon
  let U := S.erase e
  have hU : U.card = k := by
    simp [U,Finset.card_erase_of_mem he,hS]
  have hUg : ∀ v ∈ U, isGridEdge v := fun v hv => hgrid v (Finset.mem_of_mem_erase hv)
  have hins : insert e U = S := Finset.insert_erase he
  have hno : e ∉ U := Finset.notMem_erase e S
  have ha := hprev U (setEdge ω e true) hU hUg
  have hb := hprev U (setEdge ω e false) hU hUg
  rw [← hins,mixed_insert a b x y U ω e hno,sub_div]
  exact (abs_sub _ _).trans (by linarith)

private theorem order_two {d n : ℕ} {x y : Box d n} {a b : ℝ} (hab : a < b)
    (S : Finset (Edge d n)) (ω : Edge d n → Bool) (hS : S.card = 2) :
    |mixedDifference a b x y S ω / (b-a)| ≤ 1 := by
  classical
  by_cases hP : ∃ p, goodPath x y p
  · have hnon : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e,he⟩ := hnon
    let U := S.erase e
    have hU : U.card = 1 := by simp [U,Finset.card_erase_of_mem he,hS]
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hU
    have hsingle (σ : Edge d n → Bool) :
        0 ≤ mixedDifference a b x y U σ/(b-a) ∧
            mixedDifference a b x y U σ/(b-a) ≤ 1 := by
      rw [hv,show ({v} : Finset (Edge d n)) = insert v ∅ by simp]
      rw [mixed_insert a b x y ∅ σ v (by simp), mixed_empty,mixed_empty]
      exact first_increment a b hab σ v x y hP
    have h₁ := hsingle (setEdge ω e true)
    have h₂ := hsingle (setEdge ω e false)
    have hins : insert e U = S := Finset.insert_erase he
    have hno : e ∉ U := Finset.notMem_erase e S
    rw [← hins,mixed_insert a b x y U ω e hno,sub_div,abs_le]
    constructor <;> linarith
  · simp [mixedDifference, passage_no_path hP]

theorem order_six {d n : ℕ} {x y : Box d n} {a b : ℝ} (hab : a < b)
    (hweight : ∃ m : ℕ, 2*a = m*(b-a))
    (hthird : ∀ (T : Finset (Edge d n)) (σ : Edge d n → Bool), T.card = 3 →
      (∀ v ∈ T, isGridEdge v) → |mixedDifference a b x y T σ / (b-a)| ≤ 1)
    (S : Finset (Edge d n)) (ω : Edge d n → Bool) (hS : S.card = 6)
    (hgrid : ∀ v ∈ S, isGridEdge v) :
    |mixedDifference a b x y S ω / (b-a)| ≤ 6 := by
  have h := next_bound (order_five hab hweight hthird) S ω hS hgrid
  norm_num at h
  exact h

end OMA.FPPParityModel

namespace OMA.R_arxiv_2504_08938_R1

open _root_.OMA.FPPParityModel

/-- The third-order upper bound in the normalized model. -/
def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ a b : ℝ, 0 < a → a < b →
    ∀ r ∈ normalizedValues d 3 a b, |r| ≤ 1

/-- Attainment of both conjectured extrema. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ k : ℕ, 2 ≤ k → ∀ a b : ℝ, 0 < a → a < b →
    let c : ℝ := ((k - 2).choose ((k - 1) / 2) : ℝ)
    c ∈ normalizedValues d k a b ∧ -c ∈ normalizedValues d k a b

/-- The remaining upper bounds, starting at order five and excluding the two parity-integral cases. -/
def H3 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ k : ℕ, 5 ≤ k →
    ∀ a b : ℝ, 0 < a → a < b →
      ¬ ((k = 5 ∨ k = 6) ∧ ∃ m : ℕ, 2*a = m*(b-a)) →
      ∀ r ∈ normalizedValues d k a b, |r| ≤ ((k - 2).choose ((k - 1) / 2) : ℝ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2504_08938.main := by
  intro h1 h2 h3
  apply normalized_model_type.mpr
  intro d hd k hk a b ha hab
  dsimp only
  have hbnd (r : ℝ) (hr : r ∈ normalizedValues d k a b) :
      |r| ≤ ((k - 2).choose ((k - 1) / 2) : ℝ) := by
    obtain ⟨n,x,y,S,ω,hn,hxy,hS,hgrid,rfl⟩ := hr
    have hthird (T : Finset (Edge d n)) (σ : Edge d n → Bool) (ht : T.card = 3)
        (hg : ∀ v ∈ T, isGridEdge v) :
        |mixedDifference a b x y T σ / (b-a)| ≤ 1 :=
      h1 d hd a b ha hab _ ⟨n,x,y,T,σ,hn,hxy,ht,hg,rfl⟩
    by_cases h2k : k = 2
    · rw [h2k] at hS ⊢
      simpa using order_two hab S ω hS
    by_cases h3k : k = 3
    · rw [h3k] at hS ⊢
      simpa using hthird S ω hS hgrid
    by_cases h4k : k = 4
    · rw [h4k] at hS ⊢
      have hh := next_bound hthird S ω hS hgrid
      norm_num [Nat.choose] at hh ⊢
      exact hh
    by_cases ht : (k = 5 ∨ k = 6) ∧ ∃ m : ℕ, 2*a = m*(b-a)
    · obtain ⟨horder,hm⟩ := ht
      rcases horder with rfl | rfl
      · simpa using order_five hab hm hthird S ω hS hgrid
      · have hc : (Nat.choose 4 2 : ℝ) = 6 := by norm_num [Nat.choose]
        simpa only [hc] using order_six hab hm hthird S ω hS hgrid
    · exact h3 d hd k (by omega) a b ha hab ht _ ⟨n,x,y,S,ω,hn,hxy,hS,hgrid,rfl⟩
  obtain ⟨hp,hn⟩ := h2 d hd k hk a b ha hab
  exact ⟨⟨hp,fun r hr => (abs_le.mp (hbnd r hr)).2⟩,
    ⟨hn,fun r hr => (abs_le.mp (hbnd r hr)).1⟩⟩

end OMA.R_arxiv_2504_08938_R1

