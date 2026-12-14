import OMAStatements.S_mo_128754
open OMA.S_mo_128754
open Set Filter Topology
namespace OMACounter
universe u
abbrev Alpha := ULift.{u} (ℕ ⊕ ((ℕ → ℕ) × ℕ))
abbrev W := SignedWords Alpha
abbrev Q := wordToGroup Alpha

def eps (j : ℕ) : ℚ := (j+1 : ℚ)⁻¹
def weight : ℕ → ℚ
  | 0 => 0
  | k+1 => eps k
def mass (a : ℕ → ℕ) (n : ℕ) : ℚ := ∑ i ∈ Finset.range n, weight (a i)
def tail (a : ℕ → ℕ) (k m : ℕ) : ℚ := ∑ i ∈ Finset.Ico k m, weight (a i)
def cost (a : ℕ → ℕ) (j m : ℕ) : ℕ := ((Finset.range m).filter (fun k => eps j < tail a k m)).card
def trim (a : ℕ → ℕ) (n : ℕ) : ℕ → ℕ := fun i => if i < n then a i else 0
abbrev Bounded (a : ℕ → ℕ) := ∃ c : ℚ, ∀ n, mass a n ≤ c
abbrev E := {a : ℕ → ℕ // Bounded a}

@[simp] theorem weight_zero : weight 0 = 0 := rfl
@[simp] theorem weight_succ (k : ℕ) : weight (k+1) = eps k := rfl
theorem w_nonneg (k : ℕ) : 0 ≤ weight k := by cases k <;> simp [eps]; positivity
theorem eps_pos (j : ℕ) : 0 < eps j := by unfold eps; positivity
theorem eps_anti : Antitone eps := by
  intro i j hij
  unfold eps
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
theorem eps_small {d : ℚ} (hd : 0 < d) : ∃ j, eps j < d := by
  obtain ⟨j,hj⟩ := exists_nat_gt d⁻¹
  refine ⟨j, ?_⟩
  unfold eps
  rw [inv_lt_comm₀ (by positivity) hd]
  linarith

theorem mass_mono (a : ℕ → ℕ) : Monotone (mass a) := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun i _ _ => w_nonneg (a i))
theorem tail_eq (a : ℕ → ℕ) {k m : ℕ} (h : k ≤ m) : tail a k m = mass a m - mass a k :=
  Finset.sum_Ico_eq_sub (f := fun i => weight (a i)) h
theorem tail_empty (a : ℕ → ℕ) {k m : ℕ} (h : m ≤ k) : tail a k m = 0 := by
  simp [tail, Finset.Ico_eq_empty_of_le h]
theorem tail_mono (a : ℕ → ℕ) (k : ℕ) : Monotone (tail a k) := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (fun _ hi => Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1,(Finset.mem_Ico.mp hi).2.trans_le h⟩) (fun i _ _ => w_nonneg (a i))
theorem tail_anti (a : ℕ → ℕ) (m : ℕ) : Antitone (fun k => tail a k m) := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (fun _ hi => Finset.mem_Ico.mpr ⟨h.trans (Finset.mem_Ico.mp hi).1,(Finset.mem_Ico.mp hi).2⟩) (fun i _ _ => w_nonneg (a i))
theorem tail_add (a : ℕ → ℕ) {k l m : ℕ} (h₁ : k ≤ l) (h₂ : l ≤ m) : tail a k l + tail a l m = tail a k m := by
  rw [tail_eq a h₁, tail_eq a h₂, tail_eq a (h₁.trans h₂)]; ring
theorem tail_small {a : ℕ → ℕ} (h : Bounded a) {d : ℚ} (hd : 0 < d) : ∃ k, ∀ m, tail a k m ≤ d := by
  obtain ⟨c,hc⟩ := h
  by_contra! nh
  choose f hf using nh
  have fk (k : ℕ) : k ≤ f k := by
    by_contra! hlt
    exact (not_lt_of_ge hd.le) (by simpa only [tail_empty a hlt.le] using hf k)
  let b : ℕ → ℕ := fun n => f^[n] 0
  have bstep (n : ℕ) : b (n+1) = f (b n) := by simp [b, Function.iterate_succ_apply']
  have lb (n : ℕ) : n * d ≤ mass a (b n) := by
    induction n with
    | zero => simp [b, mass]
    | succ n ih =>
      rw [bstep]
      have h' := hf (b n)
      rw [tail_eq a (fk (b n))] at h'
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (c / d)
  have := (div_lt_iff₀ hd).mp hn
  linarith [lb n, hc (b n)]

theorem cost_mono (a : ℕ → ℕ) (j : ℕ) : Monotone (cost a j) := by
  intro m l h
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
  exact ⟨hk.1.trans_le h, hk.2.trans_le (tail_mono a k h)⟩
theorem cost_le {a : ℕ → ℕ} {j k m : ℕ} (h : tail a k m ≤ eps j) : cost a j m ≤ k := by
  rw [← Finset.card_range k]
  apply Finset.card_le_card
  intro l hl
  simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢
  by_contra! hn
  exact (not_lt_of_ge ((tail_anti a m hn).trans h)) hl.2
theorem le_cost {a : ℕ → ℕ} {j k m : ℕ} (hkm : k ≤ m) (h : eps j < tail a k m) : k ≤ cost a j m := by
  rw [← Finset.card_range k]
  apply Finset.card_le_card
  intro l hl
  simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢
  exact ⟨hl.trans_le hkm, h.trans_le (tail_anti a m hl.le)⟩

@[simp] theorem trim_apply (a : ℕ → ℕ) (n k : ℕ) : trim a n k = if k < n then a k else 0 := rfl
theorem trim_trim_of_le (a : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) : trim (trim a m) n = trim a n := by
  funext k
  by_cases hk : k < n
  · simp [hk,hk.trans_le h]
  · simp [hk]
theorem mass_congr {a b : ℕ → ℕ} {k : ℕ} (h : trim a k = trim b k) : mass a k = mass b k := by
  apply Finset.sum_congr rfl
  intro i hi
  simpa [Finset.mem_range.mp hi] using congrArg weight (congrFun h i)
theorem tail_congr {a b : ℕ → ℕ} {k m : ℕ} (h : trim a m = trim b m) : tail a k m = tail b k m := by
  apply Finset.sum_congr rfl
  intro i hi
  simpa [(Finset.mem_Ico.mp hi).2] using congrArg weight (congrFun h i)
theorem cost_trim (a : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) (j : ℕ) : cost (trim a m) j n = cost a j n := by
  unfold cost
  congr 1
  apply Finset.filter_congr
  intro k _
  rw [tail_congr (trim_trim_of_le a h)]

def gen (p : ℕ → ℕ) : Alpha.{u} := ⟨Sum.inr (p, 0)⟩
def mark (j : ℕ) : Alpha.{u} := ⟨Sum.inl j⟩
abbrev letter (a : Alpha.{u}) (b : Bool) : W.{u} := FreeMonoid.of (a,b)
def pad (j : ℕ) : W.{u} := letter (mark j) true * letter (mark j) false

def inc (a : ℕ → ℕ) (j n : ℕ) : ℕ := cost a j (n+1) - cost a j n
def patch (a : ℕ → ℕ) (n : ℕ) : ℕ → W.{u}
  | 0 => 1
  | b+1 => patch a n b * pad b ^ inc a b n

def revw (w : W.{u}) : W.{u} := FreeMonoid.ofList (FreeGroup.invRev w.toList)
@[simp] theorem Q_letter (a : Alpha.{u}) (b : Bool) : Q (letter a b) = if b then FreeGroup.of a else (FreeGroup.of a)⁻¹ := by
  cases b <;> simp [wordToGroup]
theorem Q_mk (w : W.{u}) : Q w = FreeGroup.mk w.toList := by
  induction w using FreeMonoid.inductionOn with
  | one => rfl
  | of x => obtain ⟨a,b⟩ := x; cases b <;> rw [Q_letter] <;> rfl
  | mul _ _ ih ih' => rw [map_mul, ih, ih', FreeMonoid.toList_mul, FreeGroup.mul_mk]
@[simp] theorem Q_rev (w : W.{u}) : Q (revw w) = (Q w)⁻¹ := by simp [Q_mk, revw]
@[simp] theorem rev_mul (u v : W.{u}) : revw (u*v) = revw v * revw u := by simp [revw, FreeGroup.invRev_append]
@[simp] theorem rev_l (a : Alpha.{u}) (b : Bool) : revw (letter a b) = letter a (!b) := rfl
@[simp] theorem rev_rev (w : W.{u}) : revw (revw w) = w := by simp [revw]
@[simp] theorem rev_one : revw (1 : W.{u}) = 1 := rfl
@[simp] theorem q_pad (j : ℕ) : Q (pad j : W.{u}) = 1 := by simp [pad]
@[simp] theorem q_patch (a : ℕ → ℕ) (n b : ℕ) : Q (patch a n b : W.{u}) = 1 := by induction b <;> simp [patch, *]

def onPos (n : ℕ) (a : Alpha.{u}) : W.{u} := match a.down with
  | Sum.inl j => if j ≤ n then letter (mark j) true else if j = n+1 then 1 else letter (mark (j-1)) true
  | Sum.inr (p, 0) => patch p n (n+1) * letter (gen (trim p n)) true
  | Sum.inr (p, k+1) => letter ⟨Sum.inr (p,k)⟩ true

def r (n : ℕ) : W.{u} →* W.{u} := FreeMonoid.lift (fun ab : Alpha.{u} × Bool => if ab.2 then onPos n ab.1 else revw (onPos n ab.1))
def s (n : ℕ) : FreeGroup Alpha.{u} →* FreeGroup Alpha.{u} := FreeGroup.lift (fun a => Q (onPos n a))
@[simp] theorem r_letter (n : ℕ) (a : Alpha.{u}) (b : Bool) : r n (letter a b) = if b then onPos n a else revw (onPos n a) := by simp [r]
theorem comm (n : ℕ) (w : W.{u}) : s n (Q w) = Q (r n w) := by
  induction w using FreeMonoid.inductionOn with
  | one => simp
  | of ab => obtain ⟨a,b⟩ := ab; cases b <;> simp [s]
  | mul _ _ ih ih' => simp [ih, ih']
theorem r_rev (n : ℕ) (w : W.{u}) : r n (revw w) = revw (r n w) := by
  induction w using FreeMonoid.inductionOn with
  | one => simp
  | of ab => obtain ⟨a,b⟩ := ab; cases b <;> simp
  | mul _ _ ih ih' => simp [ih, ih']

def i (n : ℕ) : W.{u} →* W.{u} := FreeMonoid.lift (fun ab : Alpha.{u} × Bool =>
  letter (match ab.1.down with | Sum.inl j => mark (if j ≤ n then j else j+1) | Sum.inr (p,k) => ⟨Sum.inr (p,k+1)⟩) ab.2)
theorem ret (n : ℕ) (w : W.{u}) : r n (i n w) = w := by
  induction w using FreeMonoid.inductionOn with
  | one => simp
  | of ab =>
    obtain ⟨⟨a⟩,b⟩ := ab
    cases a with
    | inl j =>
      by_cases h : j ≤ n
      · cases b <;> simp [i, onPos, mark, h]
      · have h₁ : ¬j+1 ≤ n := by omega
        have h₂ : j ≠ n := by omega
        cases b <;> simp [i, onPos, mark, h, h₁, h₂]
    | inr pk =>
      obtain ⟨p,k⟩ := pk
      cases b <;> simp [i, onPos]
  | mul _ _ ih ih' => simp [ih, ih']
theorem r_pad (n j : ℕ) (h : j ≤ n) : r n (pad j : W.{u}) = pad j := by simp [pad, onPos, mark, h]
@[simp] theorem r_pad_new (n : ℕ) : r n (pad (n+1) : W.{u}) = 1 := by simp [pad, onPos, mark]
theorem r_patch (a : ℕ → ℕ) (n k b : ℕ) (h : b ≤ n+1) : r n (patch a k b : W.{u}) = patch a k b := by
  induction b with
  | zero => simp [patch]
  | succ b ih => simp [patch, ih (by omega), r_pad n b (by omega)]
@[simp] theorem r_patch_new (a : ℕ → ℕ) (n k : ℕ) : r n (patch a k (n+2) : W.{u}) = patch a k (n+1) := by
  rw [patch, map_mul, map_pow, r_pad_new, one_pow, mul_one, r_patch a n k (n+1) le_rfl]
theorem patch_trim (a : ℕ → ℕ) (n b : ℕ) : (patch (trim a (n+1)) n b : W.{u}) = patch a n b := by
  induction b <;> simp [patch, *, inc, cost_trim a (Nat.le_succ n), cost_trim a (le_refl (n+1))]

def blocks (a : ℕ → ℕ) (n : ℕ) : ℕ → W.{u}
  | 0 => 1
  | m+1 => (if n ≤ m then patch a m (n+1) else 1) * blocks a n m

def stage (a : ℕ → ℕ) (n m : ℕ) : W.{u} := blocks a n m * letter (gen (trim a n)) true

theorem blocks_one (a : ℕ → ℕ) {n m : ℕ} (h : m ≤ n) : (blocks a n m : W.{u}) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [blocks, show ¬n ≤ m by omega, ih (by omega)]
theorem r_blocks (a : ℕ → ℕ) (n m : ℕ) (h : n+1 ≤ m) :
    r n (blocks a (n+1) m : W.{u}) * patch a n (n+1) = blocks a n m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h' : n+1 ≤ m
    · simp only [blocks, if_pos h', if_pos (show n ≤ m by omega), map_mul, r_patch_new, mul_assoc, ih h']
    · have hm : m = n := by omega
      subst m
      simp [blocks, blocks_one a (le_refl n), blocks_one a (Nat.le_succ n)]
theorem r_stage (a : ℕ → ℕ) {n m : ℕ} (h : n+1 ≤ m) : r n (stage a (n+1) m : W.{u}) = stage a n m := by
  simp only [stage, map_mul, r_letter, if_true, onPos, gen]
  change r n (blocks a (n+1) m) * (patch (trim a (n+1)) n (n+1) * letter (gen (trim (trim a (n+1)) n)) true) = _
  rw [patch_trim, trim_trim_of_le _ (Nat.le_succ n), ← mul_assoc, r_blocks a n m h]
  rfl
@[simp] theorem q_stage (a : ℕ → ℕ) (n m : ℕ) : Q (stage a n m : W.{u}) = FreeGroup.of (gen (trim a n)) := by
  have hb : Q (blocks a n m : W.{u}) = 1 := by
    induction m with
    | zero => simp [blocks]
    | succ m ih => by_cases hn : n ≤ m <;> simp [blocks, hn, ih]
  simp [stage, hb]

theorem stage_stable (a : ℕ → ℕ) (h : Bounded a) (n : ℕ) : ∃ N, ∀ m ≥ N, (stage a n m : W.{u}) = stage a n N := by
  have hx (j : ℕ) : ∃ N, ∀ m ≥ N, cost a j m = cost a j N := by
    obtain ⟨k,hk⟩ := tail_small h (eps_pos j)
    obtain ⟨c,N,hN⟩ := converges_of_monotone_of_bounded (cost_mono a j) (fun m => cost_le (hk m))
    exact ⟨N, fun m hm => (hN m hm).trans (hN N le_rfl).symm⟩
  classical
  choose N hN using hx
  let M := (Finset.range (n+1)).sup N
  have hp (m : ℕ) (hm : M ≤ m) (b : ℕ) (hb : b ≤ n+1) : (patch a m b : W.{u}) = 1 := by
    induction b with
    | zero => rfl
    | succ b ih =>
      have he : N b ≤ m := (Finset.le_sup (f := N) (Finset.mem_range.mpr (show b < n+1 by omega))).trans hm
      simp [patch, ih (by omega), inc, hN b m he, hN b (m+1) (by omega)]
  have hh (m : ℕ) (hm : M ≤ m) : (blocks a n m : W.{u}) = blocks a n M := by
    induction m with
    | zero =>
      have he : M = 0 := by omega
      rw [he]
    | succ m ih =>
      by_cases he : M ≤ m
      · simp [blocks, hp m he (n+1) le_rfl, ih he]
      · have he' : M = m+1 := by omega
        rw [he']
  exact ⟨M, fun m hm => by simp only [stage, hh m hm]⟩

abbrev M := CompatibleSeq (fun n (w : W.{u}) => r n w)
abbrev q := limitQuotientMap (L := fun _ => Alpha.{u}) r s comm
abbrev G := ↥(range q.{u})
abbrev f : M.{u} → G.{u} := rangeFactorization q
instance : TopologicalSpace W.{u} := ⊥
instance : DiscreteTopology W.{u} := ⟨rfl⟩
instance : TopologicalSpace G.{u} := TopologicalSpace.coinduced f inferInstance
instance : TopologicalSpace (FreeGroup Alpha.{u}) := ⊥
instance : DiscreteTopology (FreeGroup Alpha.{u}) := ⟨rfl⟩

theorem eval_cont (n : ℕ) : Continuous (fun (x : M.{u}) => x.val n) := (continuous_apply n).comp continuous_subtype_val
theorem f_cont : Continuous (f : M.{u} → G.{u}) := continuous_coinduced_rng
theorem coord_cont (n : ℕ) : Continuous (fun (x : G.{u}) => x.val.val n) := by
  apply (continuous_coinduced_dom (f := f)).mpr
  exact (continuous_of_discreteTopology (f := (Q : W.{u} → FreeGroup Alpha.{u}))).comp (eval_cont n)
theorem lift_inv (x : M.{u}) : ∃ y : M.{u}, ∀ n, (q y).val n = ((q x).val n)⁻¹ := by
  refine ⟨⟨fun n => revw (x.val n), fun n => ?_⟩, fun n => Q_rev _⟩
  change r n (revw (x.val (n+1))) = revw (x.val n)
  rw [r_rev]
  exact congrArg revw (x.property n)

noncomputable def endStage (a : E) (n : ℕ) : ℕ := (stage_stable.{u} a.val a.property n).choose
theorem end_eq (a : E) (n : ℕ) {m : ℕ} (hm : endStage.{u} a n ≤ m) :
    stage a.val n m = (stage a.val n (endStage.{u} a n) : W.{u}) :=
  (stage_stable.{u} a.val a.property n).choose_spec m hm

noncomputable def liftE (a : E) : M.{u} := ⟨fun n => stage a.val n (endStage.{u} a n), by
  intro n
  let m := max (n+1) (max (endStage.{u} a n) (endStage.{u} a (n+1)))
  change r n (stage a.val (n+1) (endStage.{u} a (n+1))) = stage a.val n (endStage.{u} a n)
  rw [← end_eq a (n+1) (m := m) (by dsimp [m]; omega), ← end_eq a n (m := m) (by dsimp [m]; omega), r_stage _ (by dsimp [m]; omega)]⟩

noncomputable def embedE (a : E) : G.{u} := f (liftE a)
@[simp] theorem embed_coord (a : E) (n : ℕ) : (embedE a : G.{u}).val.val n = FreeGroup.of (gen (trim a.val n)) := q_stage a.val n _

abbrev len (w : W.{u}) := w.toList.length
@[simp] theorem len_mul (a b : W.{u}) : len (a*b) = len a + len b := List.length_append
@[simp] theorem len_pow (a : W.{u}) (k : ℕ) : len (a^k) = k * len a := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, len_mul, ih, Nat.succ_mul]

def budget (a : ℕ → ℕ) (b m : ℕ) : ℕ := ∑ j ∈ Finset.range b, cost a j m

theorem len_patch (a : ℕ → ℕ) (b m : ℕ) : len (patch a m b : W.{u}) + 2 * budget a b m = 2 * budget a b (m+1) := by
  induction b with
  | zero => simp [budget, patch]
  | succ b ih =>
    simp only [patch, len_mul, len_pow, show len (pad b : W.{u}) = 2 from rfl, budget, Finset.sum_range_succ, inc]
    unfold budget at ih
    have hh := cost_mono a b (Nat.le_succ m)
    simp only [Nat.succ_eq_add_one] at *
    omega

theorem len_blocks (a : ℕ → ℕ) (n m : ℕ) (h : n ≤ m) :
    len (blocks a n m : W.{u}) + 2 * budget a (n+1) n = 2 * budget a (n+1) m := by
  induction m with
  | zero =>
    have he : n = 0 := by omega
    subst n
    simp [blocks]
  | succ m ih =>
    by_cases h' : n ≤ m
    · simp only [blocks, if_pos h', len_mul]
      have h₁ := len_patch.{u} a (n+1) m
      have h₂ := ih h'
      omega
    · have he : n = m+1 := by omega
      subst n
      simp [blocks_one a le_rfl]

theorem budget_bound (a : ℕ → ℕ) (n m k : ℕ) (h : ∀ j ≤ n, cost a j m ≤ k) : budget a (n+1) m ≤ (n+1)*k := by
  unfold budget
  calc
    _ ≤ ∑ _j ∈ Finset.range (n+1), k := Finset.sum_le_sum fun j hj => h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ = _ := by simp

theorem len_lift_bound (a : E) (n k : ℕ) (h : ∀ m, tail a.val k m ≤ eps n) :
    len ((liftE a : M.{u}).val n) ≤ 2 * ((n+1)*k) + 1 := by
  let m := max n (endStage.{u} a n)
  change len (stage a.val n (endStage.{u} a n) : W.{u}) ≤ _
  rw [← end_eq a n (m := m) (le_max_right _ _)]
  have hlen := len_blocks.{u} a.val n m (le_max_left _ _)
  have hbud := budget_bound a.val n m k (fun j hj => cost_le ((h m).trans (eps_anti hj)))
  rw [stage, len_mul]
  change len (blocks a.val n m : W.{u}) + 1 ≤ _
  omega

def letters (n : ℕ) (p : ℕ → ℕ) : Set (Alpha.{u} × Bool) :=
  insert (gen p, true) ((fun jb : ℕ × Bool => (mark jb.1,jb.2)) '' (Set.Iic n ×ˢ Set.univ))

theorem letters_finite (n : ℕ) (p : ℕ → ℕ) : (letters.{u} n p).Finite :=
  (((Set.finite_Iic n).prod Set.finite_univ).image _).insert _

theorem all_patch (a : ℕ → ℕ) (n m b : ℕ) (hb : b ≤ n+1) (p : ℕ → ℕ) :
    ∀ x ∈ (patch a m b : W.{u}).toList, x ∈ letters n p := by
  have hp (j k : ℕ) (hj : j ≤ n) : ∀ x ∈ ((pad j : W.{u})^k).toList, x ∈ letters n p := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro x hx
      rw [pow_succ, FreeMonoid.toList_mul, List.mem_append] at hx
      rcases hx with hx|hx
      · exact ih x hx
      · change x ∈ [(mark j,true),(mark j,false)] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl
        · exact Or.inr ⟨(j,true),⟨hj,trivial⟩,rfl⟩
        · exact Or.inr ⟨(j,false),⟨hj,trivial⟩,rfl⟩
  induction b with
  | zero => simp [patch]
  | succ b ih =>
    intro x hx
    rw [patch, FreeMonoid.toList_mul, List.mem_append] at hx
    exact hx.elim (ih (by omega) x) (hp b _ (by omega) x)

theorem all_stage (a : ℕ → ℕ) (n m : ℕ) : ∀ x ∈ (stage a n m : W.{u}).toList, x ∈ letters n (trim a n) := by
  have hb : ∀ x ∈ (blocks a n m : W.{u}).toList, x ∈ letters n (trim a n) := by
    induction m with
    | zero => simp [blocks]
    | succ m ih =>
      by_cases hh : n ≤ m
      · intro x hx
        rw [blocks, if_pos hh, FreeMonoid.toList_mul, List.mem_append] at hx
        exact hx.elim (all_patch a n m (n+1) le_rfl _ x) (ih x)
      · simpa [blocks, hh] using ih
  intro x hx
  rw [stage, FreeMonoid.toList_mul, List.mem_append] at hx
  rcases hx with hx|hx
  · exact hb x hx
  · have he : x = (gen (trim a n), true) := List.mem_singleton.mp hx
    exact Or.inl he

theorem list_inj {A : Type u} : Function.Injective (FreeMonoid.toList : FreeMonoid A → List A) := by
  intro a b h
  simpa using congrArg FreeMonoid.ofList h

theorem words_finite {A : Type u} (S : Set A) (hs : S.Finite) (b : ℕ) :
    {w : FreeMonoid A | w.toList.length ≤ b ∧ ∀ a ∈ w.toList, a ∈ S}.Finite := by
  induction b with
  | zero =>
    apply (finite_singleton (1 : FreeMonoid A)).subset
    intro w hw
    exact Set.mem_singleton_iff.mpr (list_inj (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw.1)))
  | succ b ih =>
    have hf := (hs.prod ih).image (fun aw : A × FreeMonoid A => FreeMonoid.of aw.1 * aw.2)
    apply (hf.insert (1 : FreeMonoid A)).subset
    intro w hw
    cases he : w.toList with
    | nil => exact Or.inl (list_inj he)
    | cons a l =>
      refine Or.inr ⟨(a, FreeMonoid.ofList l), ⟨hw.2 a (by simp [he]), ?_⟩, ?_⟩
      · refine ⟨?_, fun t ht => hw.2 t (by rw [he]; exact List.mem_cons_of_mem _ ht)⟩
        have h := hw.1
        rw [he, List.length_cons] at h
        exact Nat.le_of_succ_le_succ h
      · apply list_inj
        simpa [FreeMonoid.toList_mul] using he.symm

theorem eventual_discrete {A : Type*} [TopologicalSpace A] [DiscreteTopology A] {g : ℕ → A} {x : A}
    (h : Tendsto g atTop (𝓝 x)) : ∀ᶠ m in atTop, g m = x :=
  h ((isOpen_discrete ({x} : Set A)).mem_nhds (by simp))

theorem product_subseq {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    (v : ℕ → ℕ → A) (h : ∀ n, ∃ S : Set A, S.Finite ∧ ∀ᶠ m in atTop, v m n ∈ S) :
    ∃ x : ℕ → A, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, ∀ᶠ m in atTop, v (φ m) n = x n := by
  classical
  choose S hS he using h
  have H (n : ℕ) : ∃ N, ∀ m ≥ N, v m n ∈ S n := eventually_atTop.mp (he n)
  choose N hN using H
  let T (n : ℕ) := S n ∪ ((fun m => v m n) '' (↑(Finset.range (N n)) : Set ℕ))
  have hT (n : ℕ) : (T n).Finite := (hS n).union ((Finset.range (N n)).finite_toSet.image _)
  have hm (m : ℕ) : v m ∈ Set.pi Set.univ T := by
    intro n _
    by_cases hh : N n ≤ m
    · exact Or.inl (hN n m hh)
    · exact Or.inr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩
  obtain ⟨x, _, φ, hφ, ht⟩ := (isCompact_univ_pi fun n => (hT n).isCompact).tendsto_subseq hm
  exact ⟨x,φ,hφ,fun n => eventual_discrete ((continuous_apply n).continuousAt.tendsto.comp ht)⟩

theorem closed_transfer (C : Set G.{u}) (hC : IsClosed C) (a : E) (b : ℕ → E)
    (hp : ∀ n, ∀ᶠ m in atTop, trim (b m).val n = trim a.val n)
    (ht : ∀ n, ∃ k, ∀ᶠ m in atTop, ∀ l, tail (b m).val k l ≤ eps n)
    (hm : ∀ m, (embedE (b m) : G.{u}) ∈ C) : (embedE a : G.{u}) ∈ C := by
  have hf (n : ℕ) : ∃ S : Set W.{u}, S.Finite ∧ ∀ᶠ m in atTop, (liftE (b m) : M.{u}).val n ∈ S := by
    obtain ⟨k,hk⟩ := ht n
    refine ⟨_, words_finite _ (letters_finite n (trim a.val n)) (2*((n+1)*k)+1), ?_⟩
    filter_upwards [hp n,hk] with m hmp hmk
    refine ⟨len_lift_bound _ _ _ hmk, ?_⟩
    change ∀ x ∈ (stage (b m).val n (endStage.{u} (b m) n) : W.{u}).toList, x ∈ letters n (trim a.val n)
    rw [← hmp]
    exact all_stage _ _ _
  obtain ⟨x,φ,hφ,hx⟩ := product_subseq (fun m n => (liftE (b m) : M.{u}).val n) hf
  have hcomp (n : ℕ) : r n (x (n+1)) = x n := by
    obtain ⟨m,h₁,h₂⟩ := ((hx n).and (hx (n+1))).exists
    rw [← h₁, ← h₂]
    exact (liftE (b (φ m)) : M.{u}).property n
  let y : M.{u} := ⟨x,hcomp⟩
  have hy : Tendsto (fun m => (liftE (b (φ m)) : M.{u})) atTop (𝓝 y) := by
    apply tendsto_subtype_rng.mpr
    exact tendsto_pi_nhds.mpr fun n => Filter.EventuallyEq.tendsto (hx n)
  have hyC : f y ∈ C := hC.mem_of_tendsto (f_cont.continuousAt.tendsto.comp hy) (Eventually.of_forall fun m => hm (φ m))
  suffices he : f y = embedE a from he ▸ hyC
  apply Subtype.ext
  apply Subtype.ext
  funext n
  obtain ⟨m,h₁,h₂⟩ := ((hx n).and (hφ.tendsto_atTop.eventually (hp n))).exists
  change Q (x n) = (embedE a : G.{u}).val.val n
  rw [← h₁, ← show (embedE (b (φ m)) : G.{u}).val.val n = Q ((liftE (b (φ m)) : M.{u}).val n) from rfl,
    embed_coord, embed_coord, h₂]

def box (P : E → Prop) (a : E) : Prop :=
  ∃ k j : ℕ, (∀ m, tail a.val k m ≤ eps j / 2) ∧
    ∀ b : E, trim b.val k = trim a.val k → (∀ m, tail b.val k m ≤ eps j) → P b

theorem box_of_closed (C : Set G.{u}) (hC : IsClosed C) (a : E) (ha : embedE a ∉ C) :
    box (fun b => embedE b ∉ C) a := by
  classical
  unfold box
  by_contra! h
  have step (j : ℕ) : ∃ k : ℕ, j ≤ k ∧ ∃ b : E, trim b.val k = trim a.val k ∧ (∀ m, tail b.val k m ≤ eps j) ∧ embedE b ∈ C := by
    obtain ⟨k,hk⟩ := tail_small a.property (show 0 < eps j / 2 by linarith [eps_pos j])
    let l := max j k
    obtain ⟨b,hb,hb',hb''⟩ := h l j (fun m => (tail_anti a.val m (le_max_right _ _)).trans (hk m))
    exact ⟨l,le_max_left _ _,b,hb,hb',hb''⟩
  choose k hj b hp ht hm using step
  apply ha (closed_transfer C hC a b _ _ hm)
  · intro n
    refine eventually_atTop.mpr ⟨n, fun j hnj => ?_⟩
    have hle := hnj.trans (hj j)
    rw [← trim_trim_of_le (b j).val hle, hp j, trim_trim_of_le a.val hle]
  · intro n
    have ep := eps_pos n
    obtain ⟨K,hK⟩ := tail_small a.property (show 0 < eps n / 2 by linarith)
    obtain ⟨J,hJ⟩ := eps_small (show 0 < eps n / 2 by linarith)
    refine ⟨K,eventually_atTop.mpr ⟨max K J, fun j hj' m => ?_⟩⟩
    have hKj : K ≤ k j := (le_max_left K J).trans (hj'.trans (hj j))
    have hd := (eps_anti ((le_max_right K J).trans hj')).trans hJ.le
    by_cases hkm : k j ≤ m
    · rw [← tail_add _ hKj hkm, tail_congr (hp j)]
      linarith [hK (k j), ht j m]
    · have hle : m ≤ k j := by omega
      have he := congrArg (fun p => trim p m) (hp j)
      change trim (trim (b j).val (k j)) m = trim (trim a.val (k j)) m at he
      rw [trim_trim_of_le _ hle, trim_trim_of_le _ hle] at he
      rw [tail_congr he]
      linarith [hK m]

theorem preserves_subword {A B : Type u} (g : FreeMonoid A →* FreeMonoid B) (a b : FreeMonoid A)
    (h : a.toList.Sublist b.toList) : (g a).toList.Sublist (g b).toList := by
  have H (w : FreeMonoid A) : (g w).toList = w.toList.flatMap (fun x => (g (FreeMonoid.of x)).toList) := by
    induction w using FreeMonoid.inductionOn with
    | one => simp
    | of x => simp
    | mul _ _ ih ih' => simp [ih, ih', FreeMonoid.toList_mul]
  rw [H,H]
  exact h.flatMap _

theorem red_subword {A : Type u} (w : List (A × Bool)) (b : A)
    (h : FreeGroup.mk w = FreeGroup.of b) : [(b,true)].Sublist w := by
  change FreeGroup.mk w = FreeGroup.mk [(b,true)] at h
  obtain ⟨l, hl, hl'⟩ := FreeGroup.Red.exact.mp h
  have he := (FreeGroup.IsReduced.singleton (a := (b,true))).red_iff_eq.mp hl'
  rw [he] at hl
  exact hl.sublist

theorem subword_stage (a : ℕ → ℕ) (x : M.{u}) (m : ℕ)
    (h : Q (x.val m) = FreeGroup.of (gen (trim a m))) (n : ℕ) (hn : n ≤ m) :
    (stage a n m : W.{u}).toList.Sublist (x.val n).toList := by
  apply Nat.decreasingInduction (motive := fun j _ => (stage a j m : W.{u}).toList.Sublist (x.val j).toList) _ _ hn
  · intro j hj ih
    have hh := preserves_subword (r j) _ _ ih
    rw [r_stage _ hj, show r j (x.val (j+1)) = x.val j from x.property j] at hh
    exact hh
  · simpa [stage, blocks_one a le_rfl] using red_subword (x.val m).toList (gen (trim a m)) ((Q_mk _).symm.trans h)

theorem gen_inj : Function.Injective (gen.{u}) := by
  intro a b h
  exact (Prod.mk.inj (Sum.inr.inj (congrArg ULift.down h))).1

theorem lift_tail (a : E) (x : M.{u}) (hx : f x = embedE a) (j : ℕ) (k : ℕ)
    (hk : len (x.val j) + (j+1)*j < k) (hjk : j ≤ k) (m : ℕ) : tail a.val k m ≤ eps j := by
  by_cases hm : k ≤ m
  · by_contra! hn
    have hq : Q (x.val m) = FreeGroup.of (gen (trim a.val m)) :=
      (congrArg (fun g : G.{u} => g.val.val m) hx).trans (embed_coord a m)
    have hs := (subword_stage a.val x m hq j (hjk.trans hm)).length_le
    change len (stage a.val j m : W.{u}) ≤ len (x.val j) at hs
    rw [stage, len_mul] at hs
    have hl := len_blocks.{u} a.val j m (hjk.trans hm)
    have hb := budget_bound a.val j j j (fun p _ => by
      simpa only [cost, Finset.card_range] using (Finset.card_filter_le (Finset.range j) (fun k => eps p < tail a.val k j)))
    have hc : cost a.val j m ≤ budget a.val (j+1) m :=
      Finset.single_le_sum (fun p _ => Nat.zero_le (cost a.val p m)) (Finset.mem_range.mpr (Nat.lt_succ_self j))
    have hkc := le_cost hm hn
    omega
  · rw [tail_empty _ (by omega)]
    exact (eps_pos j).le

def Heavy (a : E) : Prop := ∀ c : ℚ, c < 1 → ∃ m, c < mass a.val m
def heavySet : Set G.{u} := {g | ∃ a : E, Heavy a ∧ (embedE a : G.{u}) = g}

theorem heavy_closed : IsClosed (heavySet.{u}) := by
  classical
  have hpre : IsClosed (f ⁻¹' heavySet.{u}) := by
    apply isSeqClosed_iff_isClosed.mp
    intro v x hv hvx
    change ∀ n, ∃ a : E, Heavy a ∧ (embedE a : G.{u}) = f (v n) at hv
    choose a ha he using hv
    have ev (n : ℕ) : ∀ᶠ m in atTop, (v m).val n = x.val n :=
      eventual_discrete ((eval_cont n).continuousAt.tendsto.comp hvx)
    have haf (n : ℕ) (m : ℕ) : Q ((v m).val n) = FreeGroup.of (gen (trim (a m).val n)) :=
      (congrArg (fun g : G.{u} => g.val.val n) (he m).symm).trans (embed_coord (a m) n)
    have hp0 (n : ℕ) : ∃ p : ℕ → ℕ, Q (x.val n) = FreeGroup.of (gen p) ∧
        ∀ᶠ m in atTop, trim (a m).val n = p := by
      obtain ⟨l,hl⟩ := (ev n).exists
      have hi : Q (x.val n) = FreeGroup.of (gen (trim (a l).val n)) := (congrArg Q hl.symm).trans (haf n l)
      refine ⟨_,hi,?_⟩
      filter_upwards [ev n] with m hm
      exact gen_inj (FreeGroup.of_injective ((haf n m).symm.trans ((congrArg Q hm).trans hi)))
    choose p hpq hp using hp0
    let b (k : ℕ) := p (k+1) k
    have pb (n : ℕ) : trim b n = p n := by
      funext k
      obtain ⟨m,hm,hk⟩ := ((hp n).and (hp (k+1))).exists
      rw [← hm, trim_apply, trim_apply]
      by_cases hkn : k < n
      · simp only [hkn, if_true]
        change p (k+1) k = _
        rw [← hk]
        simp
      · simp [hkn]
    have ht (j : ℕ) : ∃ k, ∀ᶠ m in atTop, ∀ t, tail (a m).val k t ≤ eps j := by
      let k := j + len (x.val j) + (j+1)*j + 1
      refine ⟨k, ?_⟩
      filter_upwards [ev j] with m hm t
      apply lift_tail (a m) (v m) (he m).symm j k _ _ t
      · rw [hm]
        dsimp [k]
        omega
      · dsimp [k]
        omega
    have ab (k : ℕ) : ∀ᶠ m in atTop, mass (a m).val k = mass b k := by
      filter_upwards [hp k] with m hm
      exact mass_congr (hm.trans (pb k).symm)
    have hb : Bounded b := by
      obtain ⟨k,hk⟩ := ht 0
      refine ⟨mass b k + eps 0, fun t => ?_⟩
      by_cases hkt : k ≤ t
      · obtain ⟨m, h₁, h₂, h₃⟩ := ((ab t).and ((ab k).and hk)).exists
        have hh := h₃ t
        rw [tail_eq _ hkt, h₁, h₂] at hh
        linarith
      · linarith [mass_mono b (show t ≤ k by omega), eps_pos 0]
    let B : E := ⟨b,hb⟩
    refine ⟨B, ?_, ?_⟩
    · intro c hc
      obtain ⟨j,hj⟩ := eps_small (sub_pos.mpr hc)
      obtain ⟨k,hk⟩ := ht j
      obtain ⟨m,hm,hm'⟩ := ((ab k).and hk).exists
      obtain ⟨t,ht'⟩ := ha m (c + eps j) (by linarith)
      refine ⟨k, ?_⟩
      change c < mass b k
      by_cases hkt : k ≤ t
      · have hmt := hm' t
        rw [tail_eq _ hkt, hm] at hmt
        linarith
      · have hle := mass_mono (a m).val (show t ≤ k by omega)
        rw [hm] at hle
        linarith [eps_pos j]
    · apply Subtype.ext
      apply Subtype.ext
      funext n
      change (embedE B : G.{u}).val.val n = Q (x.val n)
      rw [embed_coord]
      change FreeGroup.of (gen (trim b n)) = _
      rw [pb n, hpq n]
  refine ⟨?_⟩
  change IsOpen (f ⁻¹' (heavySet.{u})ᶜ)
  exact hpre.isOpen_compl

def z : E := ⟨fun _ => 0, ⟨0, fun n => by simp [mass]⟩⟩
theorem z_not_heavy : (embedE z : G.{u}) ∉ heavySet.{u} := by
  rintro ⟨a,ha,he⟩
  obtain ⟨m,hm⟩ := ha 0 zero_lt_one
  have hh := congrArg (fun g : G.{u} => g.val.val m) he
  change (embedE a : G.{u}).val.val m = (embedE z : G.{u}).val.val m at hh
  rw [embed_coord, embed_coord] at hh
  have hs := mass_congr (gen_inj (FreeGroup.of_injective hh))
  change mass a.val m = mass (fun _ => 0) m at hs
  simp [mass] at hs
  exact (ne_of_gt hm) hs

theorem singleton_closed (g : G.{u}) : IsClosed ({g} : Set G.{u}) := by
  have he : ({g} : Set G.{u}) = ⋂ n : ℕ, (fun (x : G.{u}) => x.val.val n) ⁻¹' {g.val.val n} := by
    ext x
    simp only [mem_singleton_iff, mem_iInter, mem_preimage]
    exact ⟨fun h => h ▸ fun _ => rfl, fun h => Subtype.ext (Subtype.ext (funext h))⟩
  rw [he]
  exact isClosed_iInter (fun n => isClosed_singleton.preimage (coord_cont n))

theorem tail_trim_le (a : ℕ → ℕ) (k m l : ℕ) : tail (trim a l) k m ≤ tail a k m := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i < l <;> simp [hi, w_nonneg]

def addEntry (a : ℕ → ℕ) (l j : ℕ) : ℕ → ℕ := Function.update a l (j+1)

theorem sum_entry_le (a : ℕ → ℕ) (l j : ℕ) (s : Finset ℕ) :
    (∑ i ∈ s, weight (addEntry a l j i)) ≤ (∑ i ∈ s, weight (a i)) + eps j := by
  by_cases h : l ∈ s
  · rw [← Finset.sum_erase_add _ _ h, ← Finset.sum_erase_add (f := fun i => weight (a i)) _ h]
    have he : (∑ i ∈ s.erase l, weight (addEntry a l j i)) = ∑ i ∈ s.erase l, weight (a i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [addEntry, (Finset.mem_erase.mp hi).1]
    rw [he]
    simp [addEntry]
    linarith [w_nonneg (a l)]
  · have he : (∑ i ∈ s, weight (addEntry a l j i)) = ∑ i ∈ s, weight (a i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hn : i ≠ l := by rintro rfl; exact h hi
      simp [addEntry, hn]
    rw [he]
    linarith [eps_pos j]

def addE (a : E) (l j : ℕ) : E := ⟨addEntry a.val l j, by
  obtain ⟨c,hc⟩ := a.property
  exact ⟨c+eps j, fun m => (sum_entry_le a.val l j (Finset.range m)).trans (add_le_add_left (hc m) _)⟩⟩

theorem trim_add {a : ℕ → ℕ} {k l j : ℕ} (h : k ≤ l) : trim (addEntry a l j) k = trim a k := by
  funext i
  by_cases hi : i < k
  · simp [hi, addEntry, show i ≠ l by omega]
  · simp [hi]

theorem add_mass (a : ℕ → ℕ) {k l j : ℕ} (ha : trim a k = a) (hl : k ≤ l) :
    mass (addEntry a l j) (l+1) = mass a k + eps j := by
  rw [mass, Finset.sum_range_succ]
  have he : mass (addEntry a l j) l = mass a l := mass_congr (trim_add le_rfl)
  change mass (addEntry a l j) l + weight (addEntry a l j l) = _
  rw [he]
  have hz : tail a k l = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hx := congrFun ha i
    simpa [not_lt.mpr (Finset.mem_Ico.mp hi).1] using congrArg weight hx.symm
  rw [tail_eq a hl] at hz
  simp [addEntry, sub_eq_zero.mp hz]

theorem no_box_bounded (P : E → Prop)
    (hyes : ∀ a, P a → box P a) (hno : ∀ a, ¬P a → box (fun b => ¬P b) a)
    (hP : P z) (hbound : ∀ a, P a → ∀ m, mass a.val m ≤ 1) : False := by
  classical
  have move (a : E) (ha : P a) (t : ℕ) : ∃ j l : ℕ, t ≤ l ∧ P (addE a l j) := by
    obtain ⟨k,j,hk,hbox⟩ := hyes a ha
    obtain ⟨d,hd⟩ := eps_small (show 0 < eps j / 2 by linarith [eps_pos j])
    let l := max t k
    refine ⟨d,l,le_max_left _ _,hbox (addE a l d) (trim_add (le_max_right _ _)) ?_⟩
    intro m
    have hh := sum_entry_le a.val l d (Finset.Ico k m)
    change tail (addEntry a.val l d) k m ≤ tail a.val k m + eps d at hh
    change tail (addEntry a.val l d) k m ≤ eps j
    linarith [hk m]
  let T := {p : E × ℕ // P p.1 ∧ trim p.1.val p.2 = p.1.val}
  have step (p : T) : ∃ j l : ℕ, p.val.2 ≤ l ∧ P (addE p.val.1 l j) ∧
      ∀ d t : ℕ, p.val.2 ≤ t → P (addE p.val.1 t d) → j ≤ d := by
    have he := move p.val.1 p.property.1 p.val.2
    obtain ⟨l,hl,hpl⟩ := Nat.find_spec he
    exact ⟨Nat.find he,l,hl,hpl,fun d t ht hpt => Nat.find_min' he ⟨t,ht,hpt⟩⟩
  choose j l hl hpl hmin using step
  let next (p : T) : T := ⟨(addE p.val.1 (l p) (j p), l p + 1), hpl p, by
    funext i
    by_cases hi : i < l p+1
    · simp [hi]
    · have hpi := congrFun p.property.2 i
      have hnot : ¬i < p.val.2 := by have := hl p; omega
      have hz : p.val.1.val i = 0 := by simpa [hnot] using hpi.symm
      change trim (addEntry p.val.1.val (l p) (j p)) (l p + 1) i = addEntry p.val.1.val (l p) (j p) i
      simp [hi, addEntry, show i ≠ l p by omega, hz]⟩
  let seq : ℕ → T := fun n => next^[n] ⟨(z,0), hP, by funext k; simp [z]⟩
  let k (n : ℕ) := (seq n).val.2
  let a (n : ℕ) := (seq n).val.1
  have recS (n : ℕ) : seq (n+1) = next (seq n) := by simp [seq, Function.iterate_succ_apply']
  have rk (n : ℕ) : k (n+1) = l (seq n)+1 := congrArg (fun p : T => p.val.2) (recS n)
  have ra (n : ℕ) : a (n+1) = addE (a n) (l (seq n)) (j (seq n)) := congrArg (fun p : T => p.val.1) (recS n)
  have hk : StrictMono k := strictMono_nat_of_lt_succ fun n => by
    rw [rk]; exact Nat.lt_succ_of_le (hl (seq n))
  have kn (n : ℕ) : n ≤ k n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact (Nat.succ_le_succ ih).trans (hk (Nat.lt_succ_self n))
  have sealed (n : ℕ) : trim (a n).val (k n) = (a n).val := (seq n).property.2
  have compat (n m : ℕ) (h : n ≤ m) : trim (a m).val (k n) = (a n).val := by
    induction m, h using Nat.le_induction with
    | base => exact sealed n
    | succ m h ih =>
      rw [ra m]
      change trim (addEntry (a m).val (l (seq m)) (j (seq m))) (k n) = _
      rw [trim_add ((hk.monotone h).trans (hl (seq m))), ih]
  let b (t : ℕ) := (a (t+1)).val t
  have pref (n : ℕ) : trim b (k n) = (a n).val := by
    funext t
    by_cases ht : t < k n
    · rw [trim_apply,if_pos ht]
      let m := max n (t+1)
      have h₁ := congrFun (compat n m (le_max_left _ _)) t
      have h₂ := congrFun (compat (t+1) m (le_max_right _ _)) t
      have hh : t < k (t+1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (kn _)
      simp only [trim_apply, if_pos ht] at h₁
      simp only [trim_apply, if_pos hh] at h₂
      exact h₂.symm.trans h₁
    · simpa [ht] using congrFun (sealed n) t
  have hb : Bounded b := by
    refine ⟨1,fun m => ?_⟩
    have ht : trim b m = trim (a m).val m := by
      rw [← trim_trim_of_le b (kn m), pref m]
    rw [mass_congr ht]
    exact hbound _ (seq m).property.1 m
  let B : E := ⟨b,hb⟩
  have hBP : P B := by
    by_contra h
    obtain ⟨t,d,ht,hbox⟩ := hno B h
    have hpre : trim (a t).val t = trim B.val t := by rw [← pref t, trim_trim_of_le _ (kn t)]
    have htail (m : ℕ) : tail (a t).val t m ≤ eps d := by
      rw [← pref t]
      linarith [tail_trim_le b t m (k t), ht m, eps_pos d]
    exact (hbox (a t) hpre htail) (seq t).property.1
  obtain ⟨t,d,ht,hbox⟩ := hyes B hBP
  obtain ⟨e,he⟩ := eps_small (show 0 < eps d / 2 by linarith [eps_pos d])
  have hgood (n : ℕ) (hn : t ≤ n) : P (addE (a n) (k n) e) := by
    have ht' := hn.trans (kn n)
    apply hbox
    · change trim (addEntry (a n).val (k n) e) t = trim b t
      rw [trim_add ht', ← pref n, trim_trim_of_le _ ht']
    · intro m
      have hh := sum_entry_le (a n).val (k n) e (Finset.Ico t m)
      change tail (addEntry (a n).val (k n) e) t m ≤ tail (a n).val t m + eps e at hh
      change tail (addEntry (a n).val (k n) e) t m ≤ eps d
      have hh' : tail (a n).val t m ≤ tail b t m := by rw [← pref n]; exact tail_trim_le b t m (k n)
      have htm : tail b t m ≤ eps d / 2 := ht m
      linarith
  have hincr (n : ℕ) : mass (a (n+1)).val (k (n+1)) = mass (a n).val (k n) + eps (j (seq n)) := by
    rw [ra, rk]
    exact add_mass _ (sealed n) (hl (seq n))
  have hu (n : ℕ) : n * eps e ≤ mass (a (t+n)).val (k (t+n)) := by
    induction n with
    | zero => simpa [mass] using (Finset.sum_nonneg (s := Finset.range (k t)) fun i _ => w_nonneg ((a t).val i))
    | succ n ih =>
      have hj : j (seq (t+n)) ≤ e := hmin _ e (k (t+n)) le_rfl (hgood _ (Nat.le_add_right _ _))
      change (↑(n+1) : ℚ) * eps e ≤ mass (a (t+n+1)).val (k (t+n+1))
      rw [hincr]
      push_cast
      linarith [eps_anti hj]
  obtain ⟨N,hN⟩ := exists_nat_gt ((1 : ℚ) / eps e)
  have := (div_lt_iff₀ (eps_pos e)).mp hN
  linarith [hu N, hbound (a (t+N)) (seq (t+N)).property.1 (k (t+N))]

theorem no_separator (C : Set G.{u}) (hC : IsClopen C) (hz : embedE z ∈ C) (hd : Disjoint C heavySet.{u}) : False := by
  refine no_box_bounded (fun a => (embedE a : G.{u}) ∈ C) ?_ ?_ hz ?_
  · intro a ha
    have hb := box_of_closed Cᶜ hC.2.isClosed_compl a (by simpa using ha)
    simpa [box] using hb
  · exact box_of_closed C hC.1
  · intro a ha m
    by_contra! hm
    exact Set.disjoint_left.mp hd ha ⟨a, fun c hc => ⟨m,hc.trans hm⟩,rfl⟩

end OMACounter

open OMACounter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_128754.main) := by
  intro h
  have hh := h (fun _ => Alpha) i r ret s comm lift_inv {embedE z} heavySet (singleton_closed _) heavy_closed
    (Set.disjoint_left.mpr fun x hx => by
      have he := Set.mem_singleton_iff.mp hx
      subst x
      exact z_not_heavy)
  obtain ⟨C,hC,hz,hd⟩ := hh
  exact no_separator C hC (hz (Set.mem_singleton _)) hd
