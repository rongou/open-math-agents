import OMAReductions.R_arxiv_2202_10388_R2

-- Credit: @mrcoven94
-- SPDX-License-Identifier: Apache-2.0

/-!
Ramsey bounds for connected graphs of excess at most one and four.
The neighborhood argument is inspired by Bradač, Gishboliner and Sudakov,
arXiv:2202.10388. We use finitely many rounds of triangle deletion.

Each round reserves common neighbors for one step of a greedy embedding.
The number of rounds depends only on the order of the target. The lemma
`focus` gives a large neighborhood in which every original edge survives
all rounds. It also controls pairs with few common neighbors.

On the target side, delete vertices of degree at most two, joining their
neighbors. In the cubic bound this leaves at most eight vertices. An apex
can be put at the center of the neighborhood from `focus`. The remaining
vertices fit by the quadratic bound or by the four-vertex configuration
in `Pattern`.
-/

namespace SparseRamsey
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V W : Type} {G H R : SimpleGraph V} {S A B : Finset V} {x y : V} {n m : ℕ}

def nb (G : SimpleGraph V) (S : Finset V) (x : V) := S.filter (G.Adj x)

@[simp] lemma mem_nb : y ∈ nb G S x ↔ y ∈ S ∧ G.Adj x y := mem_filter

lemma sub_nb : nb G S x ⊆ S := filter_subset _ _

/-- Sum of degrees within the indicated set, counting each edge twice. -/
def vol (G : SimpleGraph V) (S : Finset V) := ∑ x ∈ S, #(nb G S x)

def Small (G : SimpleGraph V) (S : Finset V) (n : ℕ) :=
  ∀ A ⊆ S, (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) → #A ≤ n

lemma Small.sub (h : Small G S n) (ha : A ⊆ S) : Small G A n :=
  fun _ hb => h _ (hb.trans ha)

lemma bounded (h : Small G S n) (d : ℕ)
    (hd : ∀ x ∈ S, #(nb G S x) ≤ d) : #S ≤ (d+1)*n := by
  induction n generalizing S with
  | zero =>
    by_contra! hh
    obtain ⟨x,hx⟩ := card_pos.mp (by simpa using hh : 0 < #S)
    have := h {x} (singleton_subset_iff.mpr hx) (by simp)
    simp at this
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    let T := insert x (nb G S x)
    have ht : x ∈ T := mem_insert_self ..
    have hs : Small G (S \ T) n := by
      intro A ha hi
      have hn : x ∉ A := fun e => (mem_sdiff.mp (ha e)).2 ht
      have hn' (y) (hy : y ∈ A) : ¬G.Adj x y := by
        obtain ⟨hs',hf⟩ := mem_sdiff.mp (ha hy)
        exact fun e => hf (mem_insert_of_mem (mem_nb.mpr ⟨hs',e⟩))
      have hh := h (insert x A) (insert_subset hx (ha.trans sdiff_subset)) (by
        intro u hu v hv
        rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv
        · exact G.loopless.irrefl _
        · exact hn' _ hv
        · exact fun e => hn' _ hu' e.symm
        · exact hi _ hu' _ hv)
      rw [card_insert_of_notMem hn] at hh
      omega
    have hi := ih hs (fun y hy => le_trans (card_le_card (filter_subset_filter _
      (show S \ T ⊆ S from sdiff_subset))) (hd y (mem_sdiff.mp hy).1))
    have ht' : #T ≤ d + 1 := (card_insert_le ..).trans (Nat.add_le_add_right (hd _ hx) _)
    rw [Nat.mul_succ]
    have := card_le_card_sdiff_add_card (s := S) (t := T)
    omega

/-- The low-degree vertices form a bounded-degree graph. Charge the rest to the degree sum. -/
lemma pressure (h : Small G S n) (d : ℕ) :
    d * #S ≤ vol G S + d * ((d+1)*n) := by
  let A := S.filter fun x => #(nb G S x) ≤ d
  have ha : A ⊆ S := filter_subset _ _
  have h₁ := bounded (h.sub ha) d (fun x hx =>
    (card_le_card (filter_subset_filter _ ha)).trans (mem_filter.mp hx).2)
  have h₂ : d * #(S \ A) ≤ vol G S := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (f := fun x => #(nb G S x)) sdiff_subset)
    intro x hx
    exact le_of_not_ge fun he => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he⟩)
  exact (Nat.mul_le_mul_left d (card_le_card_sdiff_add_card (s := S) (t := A))).trans
    (by rw [mul_add]; exact add_le_add h₂ (Nat.mul_le_mul_left d h₁))

def co (G : SimpleGraph V) (S : Finset V) (x y : V) :=
  nb G S x ∩ nb G S y

@[simp] lemma mem_co {z : V} : z ∈ co G S x y ↔ z ∈ S ∧ G.Adj x z ∧ G.Adj y z := by
  simp [co, and_assoc, and_left_comm]

lemma co_comm : co G S x y = co G S y x := inter_comm ..

def trim (G : SimpleGraph V) (S : Finset V) (L : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ L ≤ #(co G S x y)
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [co_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def core (G : SimpleGraph V) (S : Finset V) (L : ℕ) : ℕ → SimpleGraph V
  | 0 => G
  | i+1 => trim (core G S L i) S L

variable {L i : ℕ}

lemma core_le : core G S L i ≤ G := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [core]; exact fun _ _ h => ih h.1

lemma nb_mono (h : R ≤ G) : nb R S x ⊆ nb G S x :=
  fun _ hy => mem_nb.mpr ⟨(mem_nb.mp hy).1,h (mem_nb.mp hy).2⟩

lemma vol_sub (h : A ⊆ S) : vol G A ≤ vol G S :=
  (sum_le_sum (s := A) fun x _ => card_le_card (filter_subset_filter (G.Adj x) h)).trans
    (sum_le_sum_of_subset h)

lemma units (A : Finset V) : #A = ∑ _x ∈ A, (1 : ℕ) := by simp

lemma count_pairs (P : V → V → Prop) (R : SimpleGraph V) (S : Finset V) :
    (∑ v ∈ S, ∑ x ∈ nb R S v, #((nb R S v).filter (P x))) =
    ∑ x ∈ S, ∑ y ∈ S, if P x y then #(co R S x y) else 0 := by
  have hc (x y : V) : co R S x y = S.filter (fun v => R.Adj v x ∧ R.Adj v y) := by
    ext v
    simp [adj_comm (v := v)]
  simp only [hc, nb, units, sum_filter, ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro v _
  split_ifs <;> simp_all

/-- Count deleted edges inside surviving neighborhoods. In the round when
an edge disappears it has fewer than `L` surviving common neighbors. -/
lemma defects (G : SimpleGraph V) (S : Finset V) (L i : ℕ) :
    (∑ v ∈ S, vol (G \ core G S L i) (nb (core G S L i) S v)) ≤ i*L*vol G S := by
  induction i with
  | zero => simp [core, vol, nb]
  | succ i ih =>
    let R := core G S L i
    let T := trim R S L
    have ht : T ≤ R := fun _ _ h => h.1
    have h₁ : (∑ v ∈ S, vol (R \ T) (nb R S v)) ≤ L * vol G S := by
      unfold vol nb
      have eq := count_pairs (R \ T).Adj R S
      unfold nb at eq
      rw [eq, mul_sum]
      apply sum_le_sum
      intro x _
      rw [units (S.filter (G.Adj x)), sum_filter, mul_sum]
      apply sum_le_sum
      intro y _
      split
      · rename_i h
        rw [if_pos ((show G.Adj x y from core_le (i := i) (S := S) (L := L) h.1)), mul_one]
        exact le_of_not_ge fun he => h.2 ⟨h.1,he⟩
      · exact Nat.zero_le _
    rw [Nat.succ_mul, add_mul]
    rw [core]
    refine le_trans ?_ (add_le_add ih h₁)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro v _
    refine (vol_sub (nb_mono ht)).trans ?_
    unfold vol
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    refine le_trans (card_le_card ?_) (card_union_le ..)
    intro y hy
    simp only [mem_nb, sdiff_adj, mem_union] at hy ⊢
    by_cases hh : R.Adj x y
    · exact Or.inr ⟨hy.1,hh,hy.2.2⟩
    · exact Or.inl ⟨hy.1,hy.2.1,hh⟩

/-- Among the neighbors lost in one round, a set avoiding previously deleted
edges induces a graph of maximum degree at most `L`. -/
lemma lost (h : Small G S n) (R : SimpleGraph V) (x : V) (L : ℕ) :
    Small (G \ R) (nb R S x \ nb (trim R S L) S x) ((L+1)*n) := by
  intro A ha hi
  have hs : A ⊆ S := ha.trans (sdiff_subset.trans sub_nb)
  apply bounded (h.sub hs) L
  intro y hy
  obtain ⟨hy₁,hy₂⟩ := mem_sdiff.mp (ha hy)
  obtain ⟨ys,xy⟩ := mem_nb.mp hy₁
  have hl : #(co R S x y) ≤ L := le_of_not_ge fun he => hy₂ (mem_nb.mpr ⟨ys,xy,he⟩)
  refine (card_le_card ?_).trans hl
  intro z hz
  obtain ⟨za,yz⟩ := mem_nb.mp hz
  exact mem_co.mpr ⟨hs za,(mem_nb.mp (mem_sdiff.mp (ha za)).1).2,
    of_not_not fun hn => hi _ hy _ za ⟨yz,hn⟩⟩

lemma step (h : Small G S n) (L i t : ℕ) :
    t * vol (core G S L i) S ≤ t * vol (core G S L (i+1)) S +
      i*L*vol G S + #S * (t * ((t+1)*((L+1)*n))) := by
  rw [core]
  let R := core G S L i
  let T := trim R S L
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (defects G S L i)) le_rfl)
  unfold vol
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
  apply sum_le_sum
  intro v _
  have hh := pressure (lost h R v L) t
  have hv := vol_sub (G := G \ R) (show nb R S v \ nb T S v ⊆ nb R S v from sdiff_subset)
  have hc := Nat.mul_le_mul_left t (card_le_card_sdiff_add_card (s := nb R S v) (t := nb T S v))
  rw [mul_add] at hc
  change t * #(nb R S v) ≤ t * #(nb T S v) + vol (G \ R) (nb R S v) + _
  dsimp only [T] at hc hv ⊢
  omega

lemma density (L m : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ {V : Type} {G : SimpleGraph V} {S : Finset V} {n : ℕ},
      Small G S n → c * (#S*n) ≤ vol G S → vol G S ≤ c * vol (core G S L m) S := by
  induction m with
  | zero => exact ⟨1, by decide, fun _ _ => by simp [core]⟩
  | succ i ih =>
    obtain ⟨c,hc,ih⟩ := ih
    let t := 2*(c*(i*L)+1)
    let u := t*(t+1)*(L+1)
    let C := 2*c*(u+1)
    have h₁ : 2*c ≤ C := Nat.le_mul_of_pos_right _ (by omega)
    have h₂ : c*u ≤ C := by unfold C; nlinarith
    refine ⟨C, by omega, ?_⟩
    intro V G S n h he
    have hi := ih h ((Nat.mul_le_mul_right _ (by omega : c ≤ C)).trans he)
    have ha := Nat.mul_le_mul_left t hi
    have hb := Nat.mul_le_mul_left c (step h L i t)
    have hd := (Nat.mul_le_mul_right (#S*n) h₂).trans he
    have ht : 0 < t := by unfold t; omega
    apply Nat.le_of_mul_le_mul_left _ ht
    refine le_trans ?_ (Nat.mul_le_mul_left t (Nat.mul_le_mul_right _ h₁))
    dsimp [u] at hd
    have eq : t * vol G S = 2*(c*(i*L)+1) * vol G S := rfl
    linarith only [ha,hb,hd,eq]

lemma lower (h : Small G S n) (hn : 0 < n) (hs : 8*n ≤ #S) :
    #S * #S ≤ 8*n * vol G S := by
  let d := #S / (2*n)
  have hd : 2*n*d ≤ #S := Nat.mul_div_le _ _
  have hu : #S < (d+1)*(2*n) := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*n)).mp (Nat.lt_succ_self _)
  have ha : #S ≤ 4*n*d := by linarith
  have hb := pressure h d
  have hc : 2*((d+1)*n) ≤ #S + 2*n := by linarith
  have he : 3*(d*#S) ≤ 8*vol G S := by
    linarith only [hb, Nat.mul_le_mul_left d hc, Nat.mul_le_mul_left d hs]
  have hf := Nat.mul_le_mul_right (#S) (show 3*#S ≤ 8*n*d from by linarith)
  linarith only [hf, Nat.mul_le_mul_left n he, Nat.zero_le (n * vol G S)]


def poor (R : SimpleGraph V) (S : Finset V) (L : ℕ) (x y : V) :=
  #(co R S x y) < L

def cost (R : SimpleGraph V) (S : Finset V) (L : ℕ) (A : Finset V) :=
  ∑ x ∈ A, #(A.filter (poor R S L x))

lemma cost_le (R : SimpleGraph V) (S : Finset V) (L : ℕ) :
    (∑ v ∈ S, cost R S L (nb R S v)) ≤ L * (#S * #S) := by
  unfold cost
  rw [count_pairs]
  have hc : L * (#S * #S) = ∑ _x ∈ S, ∑ _y ∈ S, L := by simp; ring
  rw [hc]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  split
  · rename_i h
    exact Nat.le_of_lt h
  · exact Nat.zero_le _

/-- Choose a center by averaging the number of surviving neighbors against
two costs, deleted edges and pairs with few surviving common neighbors. -/
lemma average (L m : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {V : Type} {G : SimpleGraph V} {S : Finset V} {n a : ℕ},
    0 < n → n ≤ a → C*n*a ≤ #S → Small G S n →
    let R := core G S L m
    ∃ v ∈ S, ∃ t : ℕ, 0 < t ∧
      64*t*a < #(nb R S v) ∧ vol (G \ R) (nb R S v) ≤ t * #(nb R S v) ∧
      cost R S L (nb R S v) ≤ t*n * #(nb R S v) := by
  obtain ⟨c,hc,hd⟩ := density L m
  let t := c * (m*L + 8*L + 2)
  have hct : c ≤ t := Nat.le_mul_of_pos_right _ (by omega)
  have ht : 0 < t := by omega
  refine ⟨512*t*t, by positivity, ?_⟩
  intro V G S n a hn ha hs h R
  have hta : c ≤ t*t*a := hct.trans ((Nat.le_mul_of_pos_right _ ht).trans
    (Nat.le_mul_of_pos_right _ (by omega : 0 < a)))
  have hN : 8*n ≤ #S := by
    have := Nat.mul_le_mul_right n (show 1 ≤ t*t*a by omega)
    linarith
  have hl := lower h hn hN
  have hp : 64*t*t*a * #S ≤ vol G S := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 8*n)
    refine le_trans ?_ hl
    linarith only [Nat.mul_le_mul_right (#S) hs]
  have he : c*(#S*n) ≤ vol G S := by
    refine le_trans ?_ hp
    have ht' : c*n ≤ t*t*a := (Nat.mul_le_mul_right n
      (hct.trans (Nat.le_mul_of_pos_right t ht))).trans (Nat.mul_le_mul_left _ ha)
    linarith only [Nat.mul_le_mul_left (#S) ht', Nat.zero_le (t*t*a*#S)]
  have hh : vol G S ≤ c * vol R S := hd h he
  have hp' : 0 < n * vol G S := Nat.mul_pos hn (lt_of_lt_of_le (by
    have : 0 < #S := by omega
    have : 0 < a := by omega
    positivity) hp)
  have key : (∑ v ∈ S, (n * vol (G \ R) (nb R S v) + cost R S L (nb R S v) +
      t*n*(64*t*a))) < ∑ v ∈ S, t*n * #(nb R S v) := by
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, ← mul_sum]
    change _ < t*n * vol R S
    have h₁ := Nat.mul_le_mul_left n (defects G S L m)
    have h₂ := cost_le R S L
    have h₃ := Nat.mul_le_mul_left (n*(m*L+8*L+2)) hh
    change n * (∑ v ∈ S, vol (G \ R) (nb R S v)) ≤ _ at h₁
    unfold t at hp ⊢
    linarith only [h₁,h₂,h₃, Nat.mul_le_mul_left L hl, Nat.mul_le_mul_left n hp,hp']
  obtain ⟨v,hv,hv'⟩ := exists_lt_of_sum_lt key
  refine ⟨v,hv,t,ht,?_,?_,by omega⟩
  · exact Nat.lt_of_mul_lt_mul_left (show t*n*(64*t*a) < t*n * #(nb R S v) by omega)
  · apply Nat.le_of_mul_le_mul_left _ hn
    rw [← mul_assoc, mul_comm n t]
    omega


lemma focus (L m : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {V : Type} {G : SimpleGraph V} {S : Finset V} {n a : ℕ},
    0 < n → n ≤ a → C*n*a ≤ #S → Small G S n →
    let R := core G S L m
    ∃ v ∈ S, ∃ A ⊆ nb R S v, a < #A ∧
      (∀ x ∈ A, ∀ y ∈ A, G.Adj x y → R.Adj x y) ∧
      ∀ x ∈ A, ∀ y ∈ A, ∃ w ∈ nb R S v, w ≠ x ∧ w ≠ y ∧
        L ≤ #(co R S x w) ∧ L ≤ #(co R S y w) := by
  obtain ⟨C,hC,h⟩ := average L m
  refine ⟨C,hC,?_⟩
  intro V G S n a hn ha hs hG R
  obtain ⟨v,hv,t,ht,hsize,hbad,hcost⟩ := h hn ha hs hG
  let U := nb R S v
  let P := fun x => U.filter (poor R S L x)
  let B := U.filter fun x => #(P x) ≤ 4*t*n
  have hb : B ⊆ U := filter_subset _ _
  have hlarge : 3 * #U ≤ 4 * #B := by
    have hh : 4*t*n * #(U \ B) ≤ t*n * #U := by
      refine le_trans ?_ hcost
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (f := fun x => #(P x)) sdiff_subset)
      intro x hx
      exact le_of_not_ge fun he => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he⟩)
    have hh' : 4 * #(U \ B) ≤ #U := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos ht hn)
      linarith only [hh]
    have := card_le_card_sdiff_add_card (s := U) (t := B)
    omega
  change 64*t*a < #U at hsize
  change vol (G \ R) U ≤ t * #U at hbad
  have hnB : ¬ Small (G \ R) B a := by
    intro hh
    have h₁ := pressure hh (4*t)
    have h₂ := (vol_sub hb).trans hbad
    have h₃ := Nat.mul_le_mul_left t hlarge
    have h₄ := Nat.mul_lt_mul_of_pos_left hsize ht
    have h₅ := Nat.mul_le_mul_left (t*a) ht
    linarith only [h₁,h₂,h₃,h₄,h₅,Nat.zero_le (t*t*a)]
  unfold Small at hnB
  push Not at hnB
  obtain ⟨A,hA,hi,hcard⟩ := hnB
  refine ⟨v,hv,A,hA.trans hb,hcard,fun x hx y hy e =>
    of_not_not fun hh => hi x hx y hy ⟨e,hh⟩,?_⟩
  intro x hx y hy
  have hx' : #(P x) ≤ 4*t*n := (mem_filter.mp (hA hx)).2
  have hy' : #(P y) ≤ 4*t*n := (mem_filter.mp (hA hy)).2
  have hh : #(insert x (insert y (P x ∪ P y))) < #U := by
    have ht' := Nat.mul_le_mul_left t ha
    have htn := Nat.mul_pos ht hn
    have hh₁ := card_insert_le x (insert y (P x ∪ P y))
    have hh₂ := card_insert_le y (P x ∪ P y)
    have hh₃ := card_union_le (P x) (P y)
    linarith
  obtain ⟨w,hw,hw'⟩ := exists_mem_notMem_of_card_lt_card hh
  simp only [mem_insert, mem_union, not_or] at hw'
  exact ⟨w,hw,hw'.1,hw'.2.1,le_of_not_gt fun e => hw'.2.2.1 (mem_filter.mpr ⟨hw,e⟩),
    le_of_not_gt fun e => hw'.2.2.2 (mem_filter.mpr ⟨hw,e⟩)⟩


/-! ## Counting edges during elimination -/

def cross (G : SimpleGraph V) (A B : Finset V) := ∑ x ∈ A, #(nb G B x)

lemma cross_comm (G : SimpleGraph V) (A B : Finset V) :
    cross G A B = cross G B A := by
  simp only [cross,nb,units,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [adj_comm]

lemma split_vol (G : SimpleGraph V) (h : A ⊆ S) :
    vol G S = vol G A + vol G (S \ A) + 2 * cross G A (S \ A) ∧
    cross G (S \ A) S = vol G (S \ A) + cross G A (S \ A) := by
  have eq : A ∪ (S \ A) = S := union_sdiff_of_subset h
  have hd : Disjoint A (S \ A) := disjoint_sdiff_self_right
  have hh (B : Finset V) : cross G B S = cross G B A + cross G B (S \ A) := by
    unfold cross nb
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    conv_lhs => rw [← eq, filter_union]
    exact card_union_of_disjoint (hd.mono (filter_subset ..) (filter_subset ..))
  have h₁ : vol G S = cross G A S + cross G (S \ A) S := by
    unfold vol cross
    rw [← sum_union hd, eq]
  rw [hh, hh (S \ A), cross_comm G (S \ A) A] at h₁
  rw [hh, cross_comm G (S \ A) A]
  change cross G S S = _ at h₁
  unfold vol cross at *
  constructor <;> omega

lemma erase_vol (G : SimpleGraph V) (hx : x ∈ S) :
    vol G S = vol G (S.erase x) + 2 * #(nb G S x) := by
  have ⟨h₁,h₂⟩ := split_vol G (singleton_subset_iff.mpr hx)
  rw [sdiff_singleton_eq_erase, show vol G {x} = 0 by simp [vol,nb]] at h₁
  have he : nb G (S.erase x) x = nb G S x := by
    ext y
    simp only [mem_nb,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
  simpa [cross,he] using h₁

lemma deg_lt (G : SimpleGraph V) (hx : x ∈ S) : #(nb G S x) < #S := by
  apply card_lt_card
  exact ⟨sub_nb, fun hh => (mem_nb.mp (hh hx)).2.ne rfl⟩

lemma max_vol (G : SimpleGraph V) (S : Finset V) : vol G S ≤ #S * (#S - 1) := by
  rw [← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun x hx => Nat.le_sub_one_of_lt (deg_lt G hx)

lemma min_cross (h : ∀ x ∈ S, 3 ≤ #(nb G S x)) (ha : A ⊆ S) :
    3 * #A ≤ cross G A S := by
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun x hx => h x (ha hx)

def fill (H : SimpleGraph V) (x : V) : SimpleGraph V where
  Adj y z := H.Adj y z ∨ (H.Adj x y ∧ H.Adj x z ∧ y ≠ z)
  symm := ⟨fun _ _ h => h.elim (fun e => Or.inl e.symm)
    (fun e => Or.inr ⟨e.2.1,e.1,e.2.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.ne rfl) (fun e => e.2.2 rfl)⟩

lemma fill_bound (H : SimpleGraph V) (A : Finset V) (x : V) :
    vol (fill H x) A ≤ vol H A + #(nb H A x) * (#(nb H A x) - 1) := by
  let B := nb H A x
  have hb : B ⊆ A := sub_nb
  have eq : #B * (#B - 1) = ∑ y ∈ A, if y ∈ B then #B - 1 else 0 := by
    rw [← sum_filter, show A.filter (· ∈ B) = B by ext; simp; grind]
    simp
  change _ ≤ _ + #B * (#B - 1)
  unfold vol
  rw [eq, ← sum_add_distrib]
  apply sum_le_sum
  intro y hy
  by_cases hh : y ∈ B
  · rw [if_pos hh, ← card_erase_of_mem hh]
    refine (card_le_card ?_).trans (card_union_le ..)
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_nb.mp hz
    rcases hz' with e|e
    · exact mem_union_left _ (mem_nb.mpr ⟨hz,e⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨e.2.2.symm,mem_nb.mpr ⟨hz,e.2.1⟩⟩)
  · rw [if_neg hh, add_zero]
    apply card_le_card
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_nb.mp hz
    exact mem_nb.mpr ⟨hz,hz'.resolve_right (fun e => hh (mem_nb.mpr ⟨hy,e.1⟩))⟩


/-- The extra unit of slack is harmless since degree sums are even. -/
def Sparse (H : SimpleGraph V) (S : Finset V) :=
  ∀ A ⊆ S, vol H A ≤ 2 * #A + 3

lemma peel_bound (hx : x ∈ S) (hd : #(nb H S x) ≤ 2) (b : ℕ)
    (hs : vol H S ≤ 2 * #S + b)
    (hz : #(nb H S x) = 0 → vol H (S.erase x) ≤ 2 * #(S.erase x) + b) :
    vol (fill H x) (S.erase x) ≤ 2 * #(S.erase x) + b := by
  have he := erase_vol H hx
  have hc := card_erase_of_mem hx
  have hh := fill_bound H (S.erase x) x
  have hd' : #(nb H (S.erase x) x) ≤ #(nb H S x) :=
    card_le_card (filter_subset_filter _ (erase_subset ..))
  have h₁ : #(nb H (S.erase x) x) ≤ 2 := hd'.trans hd
  have hn : #(nb H (S.erase x) x) = 0 ∨ #(nb H (S.erase x) x) = 1 ∨
      #(nb H (S.erase x) x) = 2 := by omega
  rcases hn with d|d|d <;> rw [d] at hh <;> omega

lemma Sparse.peel (h : Sparse H S) (hx : x ∈ S) (hd : #(nb H S x) ≤ 2) :
    Sparse (fill H x) (S.erase x) := by
  intro A ha
  have h₁ : insert x A ⊆ S := insert_subset hx (ha.trans (erase_subset ..))
  have h₂ : (insert x A).erase x = A :=
    erase_insert (fun e => (mem_erase.mp (ha e)).1 rfl)
  have hh := peel_bound (mem_insert_self x A) ((card_le_card
    (filter_subset_filter _ h₁)).trans hd) 3 (h _ h₁) (fun _ => h _ ((erase_subset ..).trans h₁))
  rwa [h₂] at hh

def Joined (H : SimpleGraph V) (S : Finset V) :=
  ∀ P : V → Prop, (∀ x ∈ S, ∀ y ∈ S, H.Adj x y → P x → P y) →
    ∀ x ∈ S, P x → ∀ y ∈ S, P y

lemma Joined.peel (h : Joined H S) (x : V) : Joined (fill H x) (S.erase x) := by
  intro P hc a ha pa b hb
  let Q := fun y => if y = x then ∃ z ∈ S.erase x, H.Adj x z ∧ P z else P y
  have hq : ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → Q u → Q v := by
    intro u hu v hv e
    by_cases ux : u = x
    · subst u
      simp only [Q, if_pos rfl, if_neg e.ne.symm]
      rintro ⟨z,hz,ez,pz⟩
      by_cases zv : z = v
      · exact zv ▸ pz
      exact hc z hz v (mem_erase.mpr ⟨e.ne.symm,hv⟩) (Or.inr ⟨ez,e,zv⟩) pz
    by_cases vx : v = x
    · subst v
      simp only [Q,if_neg ux,if_pos rfl]
      exact fun pu => ⟨u,mem_erase.mpr ⟨ux,hu⟩,e.symm,pu⟩
    simp only [Q,if_neg ux,if_neg vx]
    exact hc u (mem_erase.mpr ⟨ux,hu⟩) v (mem_erase.mpr ⟨vx,hv⟩) (Or.inl e)
  have hh := h Q hq a (mem_erase.mp ha).2 (by simp [Q,(mem_erase.mp ha).1,pa]) b (mem_erase.mp hb).2
  simpa [Q,(mem_erase.mp hb).1] using hh

lemma Joined.edge (h : Joined H S) (ha : A ⊆ S) (hp : 0 < #A) (hlt : #A < #S) :
    0 < cross H A (S \ A) := by
  obtain ⟨x,hx⟩ := card_pos.mp hp
  obtain ⟨y,hy,hy'⟩ := exists_mem_notMem_of_card_lt_card hlt
  by_contra! hh
  apply hy'
  refine h (· ∈ A) ?_ x (ha hx) hx y hy
  intro u _ v hv e hu
  by_contra hn
  have hp' : 0 < #(nb H (S \ A) u) :=
    card_pos.mpr ⟨v,mem_nb.mpr ⟨mem_sdiff.mpr ⟨hv,hn⟩,e⟩⟩
  exact (not_le_of_gt (lt_of_lt_of_le hp' (single_le_sum
    (f := fun z => #(nb H (S \ A) z)) (fun _ _ => Nat.zero_le _) hu))) hh


/-- Removing at least two vertices from the minimum-degree-three graph
leaves a set satisfying the quadratic degree-sum bound. -/
lemma two_removed (h : Joined H S) (hv : vol H S ≤ 2 * #S + 8)
    (hd : ∀ x ∈ S, 3 ≤ #(nb H S x)) (ha : A ⊆ S) (hlt : #A + 2 ≤ #S) :
    vol H A ≤ 2 * #A + 3 := by
  let B := S \ A
  obtain ⟨h₁,h₂⟩ := split_vol H ha
  have hc : #B + #A = #S := card_sdiff_add_card_eq_card ha
  have hm : 3 * #B ≤ cross H B S := min_cross hd sdiff_subset
  change vol H S = vol H A + vol H B + 2 * cross H A B at h₁
  change cross H B S = vol H B + cross H A B at h₂
  by_cases hp : 0 < #A
  · have he : 0 < cross H A B := h.edge ha hp (by omega)
    have hb := max_vol H B
    by_cases hh : #B = 2
    · rw [hh] at hb
      omega
    by_cases hh' : #B = 3
    · rw [hh'] at hb
      omega
    omega
  · have := max_vol H A
    rw [show #A = 0 by omega] at this
    omega

lemma high_removed (h : Joined H S) (hv : vol H S ≤ 2 * #S + 8)
    (hd : ∀ x ∈ S, 3 ≤ #(nb H S x)) (hx : x ∈ S) (hhi : 4 ≤ #(nb H S x)) :
    Sparse H (S.erase x) := by
  intro A ha
  have hc := card_erase_of_mem hx
  by_cases hh : A = S.erase x
  · subst A
    have := erase_vol H hx
    omega
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ha,hh⟩)
  exact two_removed h hv hd (ha.trans (erase_subset ..)) (by omega)


/-! ## Extending injective maps -/

variable {J K : SimpleGraph W} {U : Finset W} {f : V → W}

structure Draw (H : SimpleGraph V) (S : Finset V) (J : SimpleGraph W) (U : Finset W)
    (f : V → W) : Prop where
  mem : ∀ x ∈ S, f x ∈ U
  inj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y
  adj : ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → J.Adj (f x) (f y)

def Live (H : SimpleGraph V) (S : Finset V) (J : SimpleGraph W) (U : Finset W) :=
  ∃ f : V → W, Draw H S J U f ∧ ∀ x ∈ S, ∃ y ∈ U, J.Adj (f x) y

def Seed (J : SimpleGraph W) (U : Finset W) := ∃ x ∈ U, ∃ y ∈ U, J.Adj x y

lemma Live.mono (h : Live H S J U) (hle : J ≤ K) : Live H S K U := by
  obtain ⟨f,hf,hl⟩ := h
  refine ⟨f,⟨hf.mem,hf.inj,fun x hx y hy e => hle (hf.adj x hx y hy e)⟩,?_⟩
  intro x hx
  obtain ⟨y,hy,e⟩ := hl x hx
  exact ⟨y,hy,hle e⟩

lemma Draw.add (h : Draw H A J U f) (hx : x ∉ A) {z : W} (hz : z ∈ U)
    (hn : z ∉ A.image f) (he : ∀ y ∈ A, H.Adj x y → J.Adj z (f y)) :
    Draw H (insert x A) J U (Function.update f x z) := by
  have hne (y) (hy : y ∈ A) : y ≠ x := by rintro rfl; contradiction
  have hn' (y) (hy : y ∈ A) : f y ≠ z := fun e => hn (mem_image.mpr ⟨y,hy,e⟩)
  constructor
  · intro y hy
    rcases mem_insert.mp hy with rfl | hya
    · simpa
    · simpa [hne _ hya] using h.mem y hya
  · intro a ha b hb
    rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
    · simp
    · simp [hne _ hb', (hn' _ hb').symm]
    · simp [hne _ ha', hn' _ ha']
    · simpa [hne _ ha',hne _ hb'] using h.inj a ha' b hb'
  · intro a ha b hb e
    rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
    · exact (e.ne rfl).elim
    · simpa [hne _ hb'] using he _ hb' e
    · simpa [hne _ ha'] using (he _ ha' e.symm).symm
    · simpa [hne _ ha',hne _ hb'] using h.adj a ha' b hb' e

lemma core_anti (J : SimpleGraph W) (U : Finset W) (L : ℕ) (hi : i ≤ m) :
    core J U L m ≤ core J U L i := by
  induction m,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    rw [core]
    exact fun _ _ e => ih e.1

lemma Live.return_vertex (hx : x ∈ S) (hd : #(nb H S x) ≤ 2)
    (hsize : #S ≤ L) (hs : Seed (trim J U L) U)
    (h : Live (fill H x) (S.erase x) (trim J U L) U) : Live H S J U := by
  obtain ⟨f,hf,hl⟩ := h
  have hb : nb H S x ⊆ S.erase x := fun y hy =>
    mem_erase.mpr ⟨(mem_nb.mp hy).2.ne.symm,(mem_nb.mp hy).1⟩
  have hp : ∃ a ∈ U, ∃ b ∈ U, (trim J U L).Adj a b ∧
      ∀ y ∈ nb H S x, f y = a ∨ f y = b := by
    by_cases h₂ : #(nb H S x) = 2
    · obtain ⟨u,v,huv,eq⟩ := card_eq_two.mp h₂
      have hu : u ∈ nb H S x := by simp [eq]
      have hv : v ∈ nb H S x := by simp [eq]
      refine ⟨f u,hf.mem _ (hb hu),f v,hf.mem _ (hb hv),hf.adj _ (hb hu) _ (hb hv)
        (Or.inr ⟨(mem_nb.mp hu).2,(mem_nb.mp hv).2,huv⟩),?_⟩
      simp [eq]
    rcases (nb H S x).eq_empty_or_nonempty with eq|⟨u,hu⟩
    · obtain ⟨a,ha,b,hb',e⟩ := hs
      exact ⟨a,ha,b,hb',e,by simp [eq]⟩
    obtain ⟨v,hv,e⟩ := hl u (hb hu)
    refine ⟨f u,hf.mem _ (hb hu),v,hv,e,fun y hy => Or.inl (congrArg f ?_)⟩
    exact card_le_one.mp (by omega : #(nb H S x) ≤ 1) _ hy _ hu
  obtain ⟨a,ha,b,_,he,hh⟩ := hp
  have hlt : #((S.erase x).image f) < #(co J U a b) :=
    lt_of_le_of_lt card_image_le ((card_erase_lt_of_mem hx).trans_le (hsize.trans he.2))
  obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hzu,ea,eb⟩ := mem_co.mp hz
  have hf' : Draw H (S.erase x) J U f :=
    ⟨hf.mem,hf.inj,fun u hu v hv e => (hf.adj u hu v hv (Or.inl e)).1⟩
  have hnew := hf'.add (notMem_erase x S) hzu hn (by
    intro y hy e
    rcases hh y (mem_nb.mpr ⟨(mem_erase.mp hy).2,e⟩) with eq | eq
    · rw [eq]; exact ea.symm
    · rw [eq]; exact eb.symm)
  rw [insert_erase hx] at hnew
  refine ⟨_,hnew,?_⟩
  intro y hy
  by_cases ey : y = x
  · subst y; exact ⟨a,ha,by simpa using ea.symm⟩
  obtain ⟨w,hw,ew⟩ := hl y (mem_erase.mpr ⟨ey,hy⟩)
  exact ⟨w,hw,by simpa [ey] using ew.1⟩


lemma sparse_draw (h : Sparse H S) (hs : Seed (core J U L m) U)
    (hl : m ≤ L) (hi : i + #S ≤ m) : Live H S (core J U L i) U := by
  induction S using Finset.strongInductionOn generalizing H i with
  | _ S ih =>
    obtain ⟨a,ha,b,hb,he⟩ := hs
    rcases S.eq_empty_or_nonempty with rfl|⟨u,hu⟩
    · exact ⟨fun _ => a,⟨by simp,by simp,by simp⟩,by simp⟩
    have hx : ∃ x ∈ S, #(nb H S x) ≤ 2 := by
      by_contra! hn
      have ht : 3 * #S ≤ vol H S := min_cross hn (Subset.refl S)
      have := h S (Subset.refl S)
      have := deg_lt H hu
      have := hn u hu
      omega
    obtain ⟨x,hx,hd⟩ := hx
    have hc := card_erase_lt_of_mem hx
    have hh := ih _ (erase_ssubset hx) (h.peel hx hd) (i := i+1) (by omega)
    have he' := core_anti J U L (show i+1 ≤ m by omega) he
    rw [core] at hh he'
    exact Live.return_vertex hx hd (by omega : #S ≤ L) ⟨a,ha,b,hb,he'⟩ hh

lemma exists_edge (h : Small J U n) (hu : n < #U) : Seed J U := by
  by_contra! hn
  apply (not_le_of_gt hu)
  apply h U (Subset.refl _)
  exact fun x hx y hy e => hn ⟨x,hx,y,hy,e⟩

structure Pattern (J : SimpleGraph W) (U : Finset W) (L : ℕ) (r p q w : W) : Prop where
  mr : r ∈ U
  mp : p ∈ U
  mq : q ∈ U
  mw : w ∈ U
  rp : J.Adj r p
  rq : J.Adj r q
  rw : J.Adj r w
  pq : J.Adj p q
  wp : w ≠ p
  wq : w ≠ q
  rich : ∀ a ∈ ({r,p,q,w} : Finset W), ∀ b ∈ ({r,p,q,w} : Finset W),
    a ≠ b → L ≤ #(co J U a b)

lemma quadratic (L m : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {W : Type} {J : SimpleGraph W} {U : Finset W} {n : ℕ},
      0 < n → C*n*n ≤ #U → Small J U n →
      Seed (core J U L m) U ∧ ∃ r p q w, Pattern J U L r p q w := by
  obtain ⟨C,hC,h⟩ := focus L (m+1)
  refine ⟨C,hC,?_⟩
  intro W J U n hn hs hj
  let R := core J U L (m+1)
  obtain ⟨r,hr,A,ha,hsize,he,hpair⟩ := h hn le_rfl hs hj
  have hsub : A ⊆ U := ha.trans sub_nb
  obtain ⟨p,hp,q,hq,pq⟩ := exists_edge (hj.sub hsub) hsize
  obtain ⟨w,hw,wp,wq,hpw,hqw⟩ := hpair p hp q hq
  have rp : R.Adj r p := (mem_nb.mp (ha hp)).2
  have rq : R.Adj r q := (mem_nb.mp (ha hq)).2
  have rw' : R.Adj r w := (mem_nb.mp hw).2
  have pq' : R.Adj p q := he p hp q hq pq
  have hle : R ≤ J := core_le
  have hco (x y : W) : co R U x y ⊆ co J U x y :=
    inter_subset_inter (nb_mono hle) (nb_mono hle)
  have hrich (x y) (e : R.Adj x y) : L ≤ #(co J U x y) := by
    unfold R at e
    rw [core] at e
    exact e.2.trans (card_le_card (inter_subset_inter (nb_mono core_le) (nb_mono core_le)))
  refine ⟨⟨r,hr,p,hsub hp,core_anti J U L (Nat.le_succ m) rp⟩,
    r,p,q,w,hr,hsub hp,hsub hq,(mem_nb.mp hw).1,hle rp,hle rq,hle rw',pq,wp,wq,?_⟩
  have hpw' := hpw.trans (card_le_card (hco p w))
  have hqw' := hqw.trans (card_le_card (hco q w))
  have hwp : L ≤ #(co J U w p) := by rw [co_comm]; exact hpw'
  have hwq : L ≤ #(co J U w q) := by rw [co_comm]; exact hqw'
  intro a ha' b hb' hne
  simp only [mem_insert, mem_singleton] at ha' hb'
  rcases ha' with rfl|rfl|rfl|rfl <;> rcases hb' with rfl|rfl|rfl|rfl <;>
    first | contradiction | assumption | apply hrich; assumption | apply hrich; exact Adj.symm (by assumption)


variable {r p q w : W}

lemma draw_two (pat : Pattern J U L r p q w) (H : SimpleGraph V) (ha : #A ≤ 2) :
    ∃ f, Draw H A J U f ∧ ∀ y ∈ A, f y = p ∨ f y = q := by
  rcases A.eq_empty_or_nonempty with rfl|⟨a,ha'⟩
  · exact ⟨fun _ => p,⟨by simp,by simp,by simp⟩,by simp⟩
  have hc := card_erase_of_mem ha'
  have h₁ : #(A.erase a) ≤ 1 := by omega
  have h : Draw H (A.erase a) J U (fun _ => q) := by
    refine ⟨fun _ _ => pat.mq,fun x hx y hy _ => card_le_one.mp h₁ _ hx _ hy,?_⟩
    exact fun x hx y hy e => (e.ne (card_le_one.mp h₁ _ hx _ hy)).elim
  have hh := h.add (notMem_erase a A) pat.mp (by simp [pat.pq.ne.symm]) (fun _ _ _ => pat.pq)
  rw [insert_erase ha'] at hh
  exact ⟨_,hh,fun y _ => by by_cases e : y = a <;> simp [e]⟩

lemma draw_four (pat : Pattern J U L r p q w) (ha : #A ≤ 4) (hl : 2 ≤ #A)
    (hx : x ∈ A) (hd : #(nb H A x) ≤ 1) :
    ∃ f, Draw H A J U f ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → L ≤ #(co J U (f a) (f b)) := by
  have hc := card_erase_of_mem hx
  have hcent : ∃ c ∈ A.erase x, ∀ y ∈ A, H.Adj x y → y = c := by
    rcases (nb H A x).eq_empty_or_nonempty with eq|⟨c,hm⟩
    · obtain ⟨c,hc'⟩ := card_pos.mp (by omega : 0 < #(A.erase x))
      refine ⟨c,hc',fun y hy e => ?_⟩
      have hh : y ∈ nb H A x := mem_nb.mpr ⟨hy,e⟩
      simp [eq] at hh
    exact ⟨c,mem_erase.mpr ⟨(mem_nb.mp hm).2.ne.symm,(mem_nb.mp hm).1⟩,
      fun _ hy e => card_le_one.mp hd _ (mem_nb.mpr ⟨hy,e⟩) _ hm⟩
  obtain ⟨c,hc',hce⟩ := hcent
  have hc₂ := card_erase_of_mem hc'
  obtain ⟨f,hf,hpq⟩ := draw_two pat H (by omega : #((A.erase x).erase c) ≤ 2)
  have h₁ := hf.add (notMem_erase c (A.erase x)) pat.mr (by
    intro he
    obtain ⟨y,hy,he⟩ := mem_image.mp he
    rcases hpq y hy with e|e
    · exact pat.rp.ne (he.symm.trans e)
    · exact pat.rq.ne (he.symm.trans e)) (by
    intro y hy _
    rcases hpq y hy with e|e
    · rw [e]; exact pat.rp
    · rw [e]; exact pat.rq)
  rw [insert_erase hc'] at h₁
  let g := Function.update f c r
  have hg (y) (hy : y ∈ A.erase x) : g y = r ∨ g y = p ∨ g y = q := by
    by_cases e : y = c
    · simp [g,e]
    exact Or.inr (by simpa [g,e] using hpq y (mem_erase.mpr ⟨e,hy⟩))
  have h₂ := h₁.add (notMem_erase x A) pat.mw (by
    intro he
    obtain ⟨y,hy,he⟩ := mem_image.mp he
    change g y = w at he
    have hh := hg y hy
    rw [he] at hh
    exact hh.elim pat.rw.ne.symm (fun h => h.elim pat.wp pat.wq)) (by
    intro y hy e
    rw [hce y (mem_erase.mp hy).2 e, Function.update_self]
    exact pat.rw.symm)
  rw [insert_erase hx] at h₂
  have hm (y) (hy : y ∈ A) : Function.update g x w y ∈ ({r,p,q,w} : Finset W) := by
    by_cases e : y = x
    · simp [e]
    simp only [Function.update_of_ne e,mem_insert,mem_singleton]
    exact (hg y (mem_erase.mpr ⟨e,hy⟩)).imp_right (fun h => h.imp_right Or.inl)
  exact ⟨_,h₂,fun a ha' b hb' e =>
    pat.rich _ (hm a ha') _ (hm b hb') (fun he => e (h₂.inj _ ha' _ hb' he))⟩

lemma add_independent (hdis : Disjoint A B)
    (hn : ∀ b ∈ B, #(nb H A b) = 2)
    (hi : ∀ b ∈ B, ∀ c ∈ B, ¬ H.Adj b c)
    (hs : #(A ∪ B) ≤ L) (hf : Draw H A J U f)
    (hr : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → L ≤ #(co J U (f a) (f b))) :
    ∃ g, Draw H (A ∪ B) J U g ∧ ∀ a ∈ A, g a = f a := by
  induction B using Finset.induction_on with
  | empty => exact ⟨f,by simpa,by simp⟩
  | @insert b B hb ih =>
    have hsub := subset_insert b B
    have hba : b ∉ A := fun he => disjoint_left.mp hdis he (mem_insert_self ..)
    have hnot : b ∉ A ∪ B := by simp [hba,hb]
    rw [union_insert,card_insert_of_notMem hnot] at hs
    obtain ⟨g,hg,he⟩ := ih (hdis.mono_right hsub) (fun c hc => hn c (hsub hc))
      (fun c hc d hd => hi c (hsub hc) d (hsub hd)) (by omega)
    obtain ⟨u,v,huv,eq⟩ := card_eq_two.mp (hn b (mem_insert_self ..))
    have hu : u ∈ A := sub_nb (G := H) (x := b) (by simp [eq])
    have hv : v ∈ A := sub_nb (G := H) (x := b) (by simp [eq])
    have hlt : #((A ∪ B).image g) < #(co J U (f u) (f v)) :=
      lt_of_le_of_lt card_image_le (lt_of_lt_of_le hs (hr u hu v hv huv))
    obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨hm,eu,ev⟩ := mem_co.mp hz
    rw [union_insert]
    refine ⟨_,hg.add hnot hm hz' ?_,?_⟩
    · intro y hy ey
      rcases mem_union.mp hy with hy|hy
      · have hh : y ∈ nb H A b := mem_nb.mpr ⟨hy,ey⟩
        rw [he y hy]
        simp only [eq,mem_insert,mem_singleton] at hh
        rcases hh with rfl|rfl
        · exact eu.symm
        · exact ev.symm
      · exact (hi b (mem_insert_self ..) y (hsub hy) ey).elim
    · intro a ha
      have hab : a ≠ b := by rintro rfl; contradiction
      simpa [hab] using he a ha


/-! ## The cubic case -/

/-- If the three neighbors of `x` are independent, each needs two neighbors
in the remaining set. That set has at most four vertices and at most three
edges, so it fits the triangle with a pendant edge in `Pattern`. -/
lemma cubic_free_draw (hd : ∀ x ∈ S, #(nb H S x) = 3)
    (hv : vol H S ≤ 2 * #S + 8) (hl : #S ≤ L) (hx : x ∈ S)
    (ht : ∀ a ∈ nb H S x, ∀ b ∈ nb H S x, ¬H.Adj a b)
    (pat : Pattern J U L r p q w) : ∃ f, Draw H (S.erase x) J U f := by
  let B := nb H S x
  let A := S.erase x \ B
  have hB : #B = 3 := hd x hx
  have hb : B ⊆ S.erase x := fun _ h => mem_erase.mpr
    ⟨(mem_nb.mp h).2.ne.symm,(mem_nb.mp h).1⟩
  have hn (b) (h : b ∈ B) : #(nb H A b) = 2 := by
    have he : x ∈ nb H S b := mem_nb.mpr ⟨hx,(mem_nb.mp h).2.symm⟩
    have eq : nb H A b = (nb H S b).erase x := by
      ext y
      simp only [mem_nb,A,mem_sdiff,mem_erase]
      exact ⟨fun h' => ⟨h'.1.1.1,h'.1.1.2,h'.2⟩,
        fun h' => ⟨⟨⟨h'.1,h'.2.1⟩,fun hy => ht _ h _ hy h'.2.2⟩,h'.2.2⟩⟩
    rw [eq,card_erase_of_mem he,hd b (mem_nb.mp h).1]
  have hc : cross H B A = 6 := by
    unfold cross
    rw [sum_congr rfl hn]
    simp [hB]
  have hvb : vol H B = 0 := by
    apply sum_eq_zero
    intro b h
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun c hc' =>
      ht _ h _ (mem_nb.mp hc').1 (mem_nb.mp hc').2
  have hs : vol H S = #S * 3 := by
    unfold vol
    rw [sum_congr rfl hd]
    simp
  have h₁ : vol H (S.erase x) = vol H B + vol H A + 2 * cross H B A :=
    (split_vol H hb).1
  have h₂ := erase_vol H hx
  rw [hd x hx] at h₂
  have h₃ : #A + #B = #(S.erase x) := card_sdiff_add_card_eq_card hb
  have h₄ := card_erase_of_mem hx
  have hlow : ∃ a ∈ A, #(nb H A a) ≤ 1 := by
    by_contra! h
    have he : 2 * #A ≤ vol H A := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum h
    omega
  obtain ⟨a,ha,ha'⟩ := hlow
  obtain ⟨f,hf,hr⟩ := draw_four pat (by omega : #A ≤ 4) (by omega) ha ha'
  have eq : A ∪ B = S.erase x := sdiff_union_of_subset hb
  obtain ⟨g,hg,_⟩ := add_independent disjoint_sdiff_self_left hn ht
    (by rw [eq]; omega) hf hr
  rw [eq] at hg
  exact ⟨g,hg⟩

/-- Delete the third neighbor of a vertex on a triangle. Its two remaining
neighbors are already adjacent, so eliminating it adds no edges. -/
lemma triangle_remove (hj : Joined H S) (hv : vol H S ≤ 2 * #S + 8)
    (hd : ∀ x ∈ S, #(nb H S x) = 3) (hx : x ∈ S)
    {a b : V} (ha : a ∈ nb H S x) (hb : b ∈ nb H S x) (e : H.Adj a b) :
    ∃ v ∈ S, x ∈ S.erase v ∧ #(nb H (S.erase v) x) ≤ 2 ∧
      Sparse (fill H x) ((S.erase v).erase x) := by
  obtain ⟨v,hm,hv'⟩ := exists_mem_notMem_of_card_lt_card
    (show #({a,b} : Finset V) < #(nb H S x) by rw [hd x hx]; exact card_le_two.trans_lt (by decide))
  have hvs := (mem_nb.mp hm).1
  have hxv : x ∈ S.erase v := mem_erase.mpr ⟨(mem_nb.mp hm).2.ne,hx⟩
  have eq : nb H (S.erase v) x = {a,b} := by
    have he : nb H (S.erase v) x = (nb H S x).erase v := by ext; simp [and_assoc]
    rw [he]
    symm
    apply eq_of_subset_of_card_le
    · simp only [mem_insert,mem_singleton,not_or] at hv'
      exact insert_subset (mem_erase.mpr ⟨Ne.symm hv'.1,ha⟩)
        (singleton_subset_iff.mpr (mem_erase.mpr ⟨Ne.symm hv'.2,hb⟩))
    · rw [card_erase_of_mem hm,hd x hx,card_insert_of_notMem (by simpa using e.ne),
        card_singleton]
  refine ⟨v,hvs,hxv,by rw [eq]; exact card_le_two,?_⟩
  intro A hA
  have hs : A ⊆ S.erase v := hA.trans (erase_subset ..)
  have hc := card_le_card hA
  rw [card_erase_of_mem hxv,card_erase_of_mem hvs] at hc
  have hsz := deg_lt H hx
  rw [hd x hx] at hsz
  refine le_trans ?_ (two_removed hj hv (fun y hy => (hd y hy).ge)
    (hs.trans (erase_subset ..)) (by omega))
  have he (y) (hy : y ∈ A) (h : H.Adj x y) : y = a ∨ y = b := by
    have := mem_nb.mpr ⟨hs hy,h⟩
    simpa [eq] using this
  apply sum_le_sum
  intro y hy
  apply card_le_card
  intro z hz
  obtain ⟨hz,hh⟩ := mem_nb.mp hz
  refine mem_nb.mpr ⟨hz,?_⟩
  rcases hh with hh|⟨ey,ez,ne⟩
  · exact hh
  rcases he y hy ey with rfl|rfl <;> rcases he z hz ez with h|h <;>
    first | exact (ne h.symm).elim | rw [h]; assumption | rw [h]; exact e.symm


lemma remainder_draw (hj : Joined H S) (hv : vol H S ≤ 2 * #S + 8)
    (hd : ∀ x ∈ S, 3 ≤ #(nb H S x)) (hne : S.Nonempty) (hl : #S ≤ m)
    (hs : Seed (core J U m m) U) (pat : Pattern J U m r p q w) :
    ∃ v ∈ S, ∃ f, Draw H (S.erase v) J U f := by
  by_cases hh : ∃ x ∈ S, 4 ≤ #(nb H S x)
  · obtain ⟨x,hx,hhi⟩ := hh
    have hc := card_erase_lt_of_mem hx
    have hh := sparse_draw (high_removed hj hv hd hx hhi) hs le_rfl (i := 0) (by omega)
    rw [core] at hh
    obtain ⟨f,hf,_⟩ := hh
    exact ⟨x,hx,f,hf⟩
  push Not at hh
  have h₃ : ∀ x ∈ S, #(nb H S x) = 3 := fun x hx => by
    have := hh x hx
    have := hd x hx
    omega
  by_cases ht : ∃ x ∈ S, ∃ a ∈ nb H S x, ∃ b ∈ nb H S x, H.Adj a b
  · obtain ⟨x,hx,a,ha,b,hb,e⟩ := ht
    obtain ⟨v,hv',hxv,hdeg,hsp⟩ := triangle_remove hj hv h₃ hx ha hb e
    have hc := card_erase_lt_of_mem hv'
    have hc' := card_erase_lt_of_mem hxv
    have hh := sparse_draw hsp hs le_rfl (i := 1) (by omega)
    obtain ⟨u,hu,z,hz,ez⟩ := hs
    have ez' := core_anti J U m (show 1 ≤ m by omega) ez
    rw [core,core] at hh ez'
    obtain ⟨f,hf,_⟩ := Live.return_vertex hxv hdeg (by omega : #(S.erase v) ≤ m)
      ⟨u,hu,z,hz,ez'⟩ hh
    exact ⟨v,hv',f,hf⟩
  push Not at ht
  obtain ⟨x,hx⟩ := hne
  exact ⟨x,hx,cubic_free_draw h₃ hv hl hx (ht x hx) pat⟩

lemma joined_draw (hj : Joined H S) (hv : vol H S ≤ 2 * #S + 8)
    (hi : i + #S ≤ m) {D : Finset W} {v : W} (hvu : v ∈ U)
    (hD : D ⊆ nb (core J U m m) U v)
    (he : ∀ a ∈ D, ∀ b ∈ D, J.Adj a b → (core J U m m).Adj a b)
    (hs : Seed (core J D m m) D) (pat : Pattern J D m r p q w) :
    Live H S (core J U m i) U := by
  have hd : D ⊆ U := hD.trans sub_nb
  have hseed : Seed (core J U m m) U :=
    ⟨v,hvu,p,hd pat.mp,(mem_nb.mp (hD pat.mp)).2⟩
  induction S using Finset.strongInductionOn generalizing H i with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · exact ⟨fun _ => v,⟨by simp,by simp,by simp⟩,by simp⟩
    by_cases hh : ∃ x ∈ S, #(nb H S x) ≤ 2
    · obtain ⟨x,hx,hdeg⟩ := hh
      have hc := card_erase_lt_of_mem hx
      have hfill := peel_bound hx hdeg 8 hv (by
        intro hz
        have hem : S.erase x = ∅ := by
          by_contra hn
          have hp := hj.edge (singleton_subset_iff.mpr hx) (by simp) (by
            have hc' := card_erase_of_mem hx
            have := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
            simp only [card_singleton]
            omega)
          simp only [cross,sum_singleton] at hp
          have hcard : #(nb H (S \ {x}) x) ≤ #(nb H S x) :=
            card_le_card (filter_subset_filter _ sdiff_subset)
          omega
        simp [hem,vol])
      have hl := ih _ (erase_ssubset hx) (hj.peel x) hfill (i := i+1) (by omega)
      obtain ⟨a,ha,b,hb,hab⟩ := hseed
      have hab' := core_anti J U m (show i+1 ≤ m by omega) hab
      rw [core] at hl hab'
      exact Live.return_vertex hx hdeg (by omega : #S ≤ m) ⟨a,ha,b,hb,hab'⟩ hl
    push Not at hh
    obtain ⟨x,hx,f,hf⟩ := remainder_draw hj hv hh hne (by omega) hs pat
    have hf' : Draw H (S.erase x) (core J U m m) U f :=
      ⟨fun a ha => hd (hf.mem _ ha),hf.inj,fun a ha b hb e =>
        he _ (hf.mem _ ha) _ (hf.mem _ hb) (hf.adj a ha b hb e)⟩
    have hev (y) (hy : y ∈ S.erase x) : (core J U m m).Adj v (f y) :=
      (mem_nb.mp (hD (hf.mem y hy))).2
    have hn : v ∉ (S.erase x).image f := by
      intro hv'
      obtain ⟨y,hy,eq⟩ := mem_image.mp hv'
      exact (hev y hy).ne eq.symm
    have hh' := hf'.add (notMem_erase x S) hvu hn (fun y hy _ => hev y hy)
    rw [insert_erase hx] at hh'
    apply Live.mono _ (core_anti J U m (show i ≤ m by omega))
    refine ⟨_,hh',?_⟩
    intro y hy
    by_cases e : y = x
    · subst y
      exact ⟨p,hd pat.mp,by simpa using (mem_nb.mp (hD pat.mp)).2⟩
    exact ⟨v,hvu,by simpa [e] using (hev y (mem_erase.mpr ⟨e,hy⟩)).symm⟩


lemma Joined.sparse (hj : Joined H S) (hv : vol H S ≤ 2 * #S + 2) :
    Sparse H S := by
  intro A ha
  suffices ∀ k : ℕ, ∀ B ⊆ S, #S ≤ #B + k → vol H B ≤ 2 * #B + 3 by
    exact this (#S) A ha (by omega)
  intro k
  induction k with
  | zero =>
    intro B hb hc
    have eq := eq_of_subset_of_card_le hb (by omega)
    rw [eq]
    omega
  | succ k ih =>
    intro B hb hc
    by_cases hh : #S ≤ #B
    · rw [eq_of_subset_of_card_le hb hh]; omega
    rcases B.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp [vol]
    have he : ∃ y ∈ S, y ∉ B ∧ ∃ z ∈ B, H.Adj y z := by
      by_contra! hn
      obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card (lt_of_not_ge hh)
      exact hz' (hj (· ∈ B) (fun a _ b hbs e hab =>
        of_not_not fun he => hn b hbs he a hab e.symm) x (hb hx) hx z hz)
    obtain ⟨y,hy,hn,z,hz,ey⟩ := he
    have hi := ih (insert y B) (insert_subset hy hb) (by rw [card_insert_of_notMem hn]; omega)
    have h₁ := erase_vol H (mem_insert_self y B)
    rw [erase_insert hn] at h₁
    rw [card_insert_of_notMem hn] at hi
    have h₂ : 0 < #(nb H (insert y B) y) :=
      card_pos.mpr ⟨z,mem_nb.mpr ⟨mem_insert_of_mem hz,ey⟩⟩
    omega

lemma bound_two (hj : Joined H S) (hv : vol H S ≤ 2 * #S + 2) :
    ∃ C : ℕ, ∀ {W : Type} {J : SimpleGraph W} {U : Finset W} {n : ℕ},
    0 < n → C * n^2 ≤ #U → Small J U n → ∃ f, Draw H S J U f := by
  obtain ⟨C,_,h⟩ := quadratic (#S) (#S)
  refine ⟨C,?_⟩
  intro W J U n hn hu hs
  obtain ⟨he,_⟩ := h hn (by simpa [pow_two,mul_assoc] using hu) hs
  obtain ⟨f,hf,_⟩ := sparse_draw (hj.sparse hv) he le_rfl (i := 0) (by omega)
  exact ⟨f,hf⟩

lemma bound_three (hj : Joined H S) (hv : vol H S ≤ 2 * #S + 8) :
    ∃ C : ℕ, ∀ {W : Type} {J : SimpleGraph W} {U : Finset W} {n : ℕ},
    0 < n → C * n^3 ≤ #U → Small J U n → ∃ f, Draw H S J U f := by
  obtain ⟨C,hC,h⟩ := quadratic (#S) (#S)
  obtain ⟨D,_,h'⟩ := focus (#S) (#S)
  refine ⟨D*C,?_⟩
  intro W J U n hn hu hs
  have ha : n ≤ C*n*n := Nat.le_mul_of_pos_left n (Nat.mul_pos hC hn)
  obtain ⟨v,hv',A,hA,hcard,he,_⟩ := h' hn ha (by linarith only [hu]) hs
  obtain ⟨hseed,r,p,q,w,hpat⟩ := h hn hcard.le (hs.sub (hA.trans sub_nb))
  obtain ⟨f,hf,_⟩ := joined_draw hj hv (i := 0) (by omega) hv' hA he hseed hpat
  exact ⟨f,hf⟩


/-! ## Translation to the Ramsey number in the statement -/

lemma joined_univ [Fintype V] (h : H.Connected) : Joined H univ := by
  intro P hc x hxu hx y hyu
  clear hxu hyu
  obtain ⟨p⟩ := h.preconnected x y
  induction p with
  | nil => exact hx
  | cons e _ ih => exact ih (hc _ (mem_univ _) _ (mem_univ _) e hx)

lemma vol_univ [Fintype V] (H : SimpleGraph V) :
    vol H univ = 2 * H.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← H.edgeFinset_card,
    ← H.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro x _
  rw [← H.card_neighborFinset_eq_degree x]
  congr 1
  ext y
  simp

open OMA.S_arxiv_2202_10388 Filter Asymptotics

lemma ramsey_bound {H : SimpleGraph (Fin m)} {k : ℕ}
    (h : ∃ C : ℕ, ∀ {W : Type} {J : SimpleGraph W} {U : Finset W} {n : ℕ},
      0 < n → C * n^k ≤ #U → Small J U n → ∃ f, Draw H univ J U f) :
    IsBigO atTop (fun n : ℕ => (ramsey H n : ℝ)) (fun n : ℕ => (n : ℝ) ^ k) := by
  obtain ⟨C,hC⟩ := h
  apply IsBigO.of_bound (C : ℝ)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hh : ramsey H n ≤ C * n^k := by
    apply Nat.sInf_le
    intro G
    by_cases hi : Small G univ n
    · obtain ⟨f,hf⟩ := hC hn (by simp) hi
      exact Or.inl ⟨f,fun a b e => hf.inj a (mem_univ _) b (mem_univ _) e,
        fun a b => hf.adj a (mem_univ _) b (mem_univ _)⟩
    · unfold Small at hi
      push Not at hi
      obtain ⟨A,_,ha,hcard⟩ := hi
      obtain ⟨B,hb,he⟩ := exists_subset_card_eq hcard.le
      exact Or.inr ⟨B,fun a ax b bx e => (G.compl_adj a b).mpr
        ⟨e,ha a (hb ax) b (hb bx)⟩,he⟩
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_pow]
  exact_mod_cast hh

end
end SparseRamsey

open SparseRamsey in
theorem OMA.solution : OMA.R_arxiv_2202_10388_R2.H2 := by
  intro k hk hk' m H hH he
  have hj := joined_univ hH
  rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl
  · rw [show Nat.choose (2 + 1) 2 = 3 by decide] at he
    apply ramsey_bound
    apply bound_two hj
    rw [vol_univ, Finset.card_univ, Fintype.card_fin]
    omega
  · rw [show Nat.choose (3 + 1) 2 = 6 by decide] at he
    apply ramsey_bound
    apply bound_three hj
    rw [vol_univ, Finset.card_univ, Fintype.card_fin]
    omega

