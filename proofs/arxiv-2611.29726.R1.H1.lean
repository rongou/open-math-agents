import OMAReductions.R_arxiv_2611_29726_R1

/-!
# Step arxiv-2611.29726.R1.H1

Schrijver's upper bound for Eulerian orientations of connected simple graphs with all degrees
in `{2, 4}` (in fact for every simple graph with all degrees in `{0, 2, 4}`).

Outline of the proof.

* A simple graph is encoded by its darts (ordered adjacent pairs), grouped into cells by their
  first vertex and matched by reversal.  Eulerian orientations of the graph are exactly the
  balanced signings of this dart structure (`count_bridge`).
* We allow arbitrary fixed-point-free matchings on the same darts.  Re-matching two darts of
  one cell (`rm`) either doubles the count (`strand`: a degree-two cell, or a degree-four cell
  with a loop) or gives the splitting identity `8 * eo = eo a + eo b + eo c` (`split4`).
* The potential `Psi` depends only on the multiplicity matrix `Wof`.  Every non-terminal
  matching admits a rule (strand, quadruple, triple, double, simple, or one of the exact
  configurations doubled triangle, `K₄` with a doubled perfect matching, `K₅`) whose children
  are bounded by induction (`main_bound`).
* For the matching of a simple graph the potential is the product of the local factors
  `24 ^ (1/5)` and `2 ^ (1/3)`, which are at most the factors of the statement.

The potential method follows Srimani, Verstraete and Yang, arXiv 2611.29726, Section 6.
-/


namespace OMAEO

open Finset

variable {V H : Type}

/-- sign of a boolean -/
def sg (b : Bool) : ℤ := if b then 1 else -1

/-- fixed-point-free involution on darts -/
structure Mat (H : Type) where
  f : H → H
  inv : ∀ h, f (f h) = h
  nf : ∀ h, f h ≠ h

theorem Mat.inj (m : Mat H) {a b : H} (e : m.f a = m.f b) : a = b := by
  have := congrArg m.f e
  rwa [m.inv, m.inv] at this

def IsEO [Fintype H] [DecidableEq V] (cell : H → V) (m : Mat H) (σ : H → Bool) : Prop :=
  (∀ h, σ (m.f h) = !σ h) ∧ ∀ v, ∑ h, (if cell h = v then sg (σ h) else 0) = 0

instance instDecIsEO [Fintype V] [DecidableEq V] [Fintype H] (cell : H → V) (m : Mat H) : DecidablePred (IsEO cell m) := by
  intro σ
  unfold IsEO
  infer_instance

def eo [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] (cell : H → V) (m : Mat H) : ℕ :=
  (univ.filter (fun σ : H → Bool => IsEO cell m σ)).card

/-- indicator that the pair `(p, q)` equals `(a, b)` -/
def dl [DecidableEq V] (p q a b : V) : ℕ := if p = a ∧ q = b then 1 else 0

def Wof [Fintype H] [DecidableEq V] (cell : H → V) (m : Mat H) (a b : V) : ℕ :=
  (univ.filter (fun h : H => cell h = a ∧ cell (m.f h) = b)).card

def sz [Fintype H] [DecidableEq V] (cell : H → V) (a : V) : ℕ := (univ.filter (fun h : H => cell h = a)).card

def nsm [Fintype H] [DecidableEq V] (cell : H → V) (m : Mat H) : ℕ :=
  (univ.filter (fun h : H => cell (m.f h) ≠ cell h)).card

/-- effect of one re-matching on the multiplicity matrix -/
def Wr [DecidableEq V] (W : V → V → ℕ) (c p q : V) (a b : V) : ℕ :=
  W a b + (2 * dl c c a b + dl p q a b + dl q p a b)
    - (dl c p a b + dl c q a b + dl p c a b + dl q c a b)

/-! ### the re-matching -/

def rmF [DecidableEq H] (m : Mat H) (h1 h2 : H) (h : H) : H :=
  if h = h1 then h2 else if h = h2 then h1 else
  if h = m.f h1 then m.f h2 else if h = m.f h2 then m.f h1 else m.f h

theorem rmF_h1 [DecidableEq H] (m : Mat H) (h1 h2 : H) : rmF m h1 h2 h1 = h2 := by
  simp [rmF]

theorem rmF_h2 [DecidableEq H] (m : Mat H) {h1 h2 : H} (h12 : h1 ≠ h2) : rmF m h1 h2 h2 = h1 := by
  simp [rmF, Ne.symm h12]

theorem rmF_k1 [DecidableEq H] (m : Mat H) {h1 h2 : H} (hk : m.f h1 ≠ h2) :
    rmF m h1 h2 (m.f h1) = m.f h2 := by
  simp [rmF, m.nf h1, hk]

theorem rm_d4 (m : Mat H) {h1 h2 : H} (hk : m.f h1 ≠ h2) : m.f h2 ≠ h1 := by
  intro e
  apply hk
  rw [← e, m.inv]

theorem rm_d5 (m : Mat H) {h1 h2 : H} (h12 : h1 ≠ h2) : m.f h1 ≠ m.f h2 :=
  fun e => h12 (m.inj e)

theorem rmF_k2 [DecidableEq H] (m : Mat H) {h1 h2 : H} (h12 : h1 ≠ h2) (hk : m.f h1 ≠ h2) :
    rmF m h1 h2 (m.f h2) = m.f h1 := by
  simp [rmF, rm_d4 m hk, m.nf h2, Ne.symm (rm_d5 m h12)]

theorem rmF_other [DecidableEq H] (m : Mat H) {h1 h2 h : H} (a1 : h ≠ h1) (a2 : h ≠ h2)
    (a3 : h ≠ m.f h1) (a4 : h ≠ m.f h2) : rmF m h1 h2 h = m.f h := by
  simp [rmF, a1, a2, a3, a4]

def rm [DecidableEq H] (m : Mat H) (h1 h2 : H) (h12 : h1 ≠ h2) (hk : m.f h1 ≠ h2) : Mat H where
  f := rmF m h1 h2
  inv := by
    intro h
    by_cases a1 : h = h1
    · rw [a1, rmF_h1, rmF_h2 m h12]
    by_cases a2 : h = h2
    · rw [a2, rmF_h2 m h12, rmF_h1]
    by_cases a3 : h = m.f h1
    · rw [a3, rmF_k1 m hk, rmF_k2 m h12 hk]
    by_cases a4 : h = m.f h2
    · rw [a4, rmF_k2 m h12 hk, rmF_k1 m hk]
    · rw [rmF_other m a1 a2 a3 a4]
      have b1 : m.f h ≠ h1 := fun e => a3 (by rw [← e, m.inv])
      have b2 : m.f h ≠ h2 := fun e => a4 (by rw [← e, m.inv])
      have b3 : m.f h ≠ m.f h1 := fun e => a1 (m.inj e)
      have b4 : m.f h ≠ m.f h2 := fun e => a2 (m.inj e)
      rw [rmF_other m b1 b2 b3 b4, m.inv]
  nf := by
    intro h
    by_cases a1 : h = h1
    · rw [a1, rmF_h1]; exact Ne.symm h12
    by_cases a2 : h = h2
    · rw [a2, rmF_h2 m h12]; exact h12
    by_cases a3 : h = m.f h1
    · rw [a3, rmF_k1 m hk]; exact Ne.symm (rm_d5 m h12)
    by_cases a4 : h = m.f h2
    · rw [a4, rmF_k2 m h12 hk]; exact rm_d5 m h12
    · rw [rmF_other m a1 a2 a3 a4]; exact m.nf h

theorem rm_f [DecidableEq H] (m : Mat H) (h1 h2 : H) (h12 : h1 ≠ h2) (hk : m.f h1 ≠ h2) (h : H) :
    (rm m h1 h2 h12 hk).f h = rmF m h1 h2 h := rfl

/-! ### boolean facts -/

theorem sg_pair : ∀ a b c d : Bool, a ≠ b → c ≠ d → sg a + sg b = sg c + sg d := by decide

theorem sg_ne : ∀ a b : Bool, sg a + sg b = 0 → a ≠ b := by decide

theorem sg_not : ∀ a : Bool, sg a + sg (!a) = 0 := by decide

theorem sg_four : ∀ a b c d : Bool, sg a + sg b + sg c + sg d = 0 →
    (if a ≠ b then 1 else 0) + (if a ≠ c then 1 else 0) + (if a ≠ d then 1 else 0) = 2 := by
  decide

theorem bal_eq [Fintype H] [DecidableEq V] (cell : H → V) {h1 h2 : H} (h12 : h1 ≠ h2) (hc : cell h1 = cell h2)
    (σ τ : H → Bool) (hagree : ∀ h, h ≠ h1 → h ≠ h2 → σ h = τ h)
    (hσ : σ h1 ≠ σ h2) (hτ : τ h1 ≠ τ h2) (v : V) :
    ∑ h, (if cell h = v then sg (σ h) else 0) = ∑ h, (if cell h = v then sg (τ h) else 0) := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_add h1 h2 h12 (fun c _ hc' => by rw [hagree c hc'.1 hc'.2]; simp)
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
  have key := sg_pair (σ h1) (σ h2) (τ h1) (τ h2) hσ hτ
  by_cases hv : cell h1 = v
  · have hv2 : cell h2 = v := by rw [← hc]; exact hv
    rw [if_pos hv, if_pos hv, if_pos hv2, if_pos hv2]
    linarith
  · have hv2 : ¬ cell h2 = v := by rw [← hc]; exact hv
    rw [if_neg hv, if_neg hv, if_neg hv2, if_neg hv2]
    simp

/-! ### counting lemma for the re-matching -/

def fwdσ [DecidableEq H] (m : Mat H) (h1 h2 : H) (σ' : H → Bool) : H → Bool :=
  fun h => if h = h1 then !σ' (m.f h1) else if h = h2 then !σ' (m.f h2) else σ' h

def bwdσ [DecidableEq H] (h1 h2 : H) (σ : H → Bool) (b : Bool) : H → Bool :=
  fun h => if h = h1 then b else if h = h2 then !b else σ h

theorem fwd_ok [Fintype H] [DecidableEq H] [DecidableEq V] (cell : H → V) (m : Mat H) {h1 h2 : H} (h12 : h1 ≠ h2) (hk : m.f h1 ≠ h2)
    (hc : cell h1 = cell h2) (σ' : H → Bool) (hσ' : IsEO cell (rm m h1 h2 h12 hk) σ') :
    IsEO cell m (fwdσ m h1 h2 σ') ∧ fwdσ m h1 h2 σ' h1 ≠ fwdσ m h1 h2 σ' h2 := by
  have d1 : m.f h1 ≠ h1 := m.nf h1
  have d3 : m.f h2 ≠ h2 := m.nf h2
  have d4 : m.f h2 ≠ h1 := rm_d4 m hk
  have e1 : σ' h2 = !σ' h1 := by have := hσ'.1 h1; rwa [rm_f, rmF_h1] at this
  have ek : σ' (m.f h2) = !σ' (m.f h1) := by
    have := hσ'.1 (m.f h1); rwa [rm_f, rmF_k1 m hk] at this
  have v1 : fwdσ m h1 h2 σ' h1 = !σ' (m.f h1) := by simp [fwdσ]
  have v2 : fwdσ m h1 h2 σ' h2 = !σ' (m.f h2) := by simp [fwdσ, Ne.symm h12]
  have vo : ∀ h, h ≠ h1 → h ≠ h2 → fwdσ m h1 h2 σ' h = σ' h := by
    intro h a1 a2; simp [fwdσ, a1, a2]
  have hne : fwdσ m h1 h2 σ' h1 ≠ fwdσ m h1 h2 σ' h2 := by
    rw [v1, v2, ek]; cases σ' (m.f h1) <;> simp
  refine ⟨⟨?_, ?_⟩, hne⟩
  · intro h
    by_cases a1 : h = h1
    · rw [a1, vo _ d1 hk, v1]; simp
    by_cases a2 : h = h2
    · rw [a2, vo _ d4 d3, v2]; simp
    by_cases a3 : h = m.f h1
    · rw [a3, m.inv, v1, vo _ d1 hk]
    by_cases a4 : h = m.f h2
    · rw [a4, m.inv, v2, vo _ d4 d3]
    · have b1 : m.f h ≠ h1 := fun e => a3 (by rw [← e, m.inv])
      have b2 : m.f h ≠ h2 := fun e => a4 (by rw [← e, m.inv])
      rw [vo _ b1 b2, vo _ a1 a2]
      have := hσ'.1 h
      rwa [rm_f, rmF_other m a1 a2 a3 a4] at this
  · intro v
    rw [bal_eq cell h12 hc (fwdσ m h1 h2 σ') σ' vo hne (by rw [e1]; cases σ' h1 <;> simp) v]
    exact hσ'.2 v

theorem bwd_ok [Fintype H] [DecidableEq H] [DecidableEq V] (cell : H → V) (m : Mat H) {h1 h2 : H} (h12 : h1 ≠ h2) (hk : m.f h1 ≠ h2)
    (hc : cell h1 = cell h2) (σ : H → Bool) (hσ : IsEO cell m σ) (hne : σ h1 ≠ σ h2) (b : Bool) :
    IsEO cell (rm m h1 h2 h12 hk) (bwdσ h1 h2 σ b) := by
  have d1 : m.f h1 ≠ h1 := m.nf h1
  have d3 : m.f h2 ≠ h2 := m.nf h2
  have d4 : m.f h2 ≠ h1 := rm_d4 m hk
  have v1 : bwdσ h1 h2 σ b h1 = b := by simp [bwdσ]
  have v2 : bwdσ h1 h2 σ b h2 = !b := by simp [bwdσ, Ne.symm h12]
  have vo : ∀ h, h ≠ h1 → h ≠ h2 → bwdσ h1 h2 σ b h = σ h := by
    intro h a1 a2; simp [bwdσ, a1, a2]
  have s1 : σ (m.f h1) = !σ h1 := hσ.1 h1
  have s2 : σ (m.f h2) = !σ h2 := hσ.1 h2
  constructor
  · intro h
    rw [rm_f]
    by_cases a1 : h = h1
    · rw [a1, rmF_h1, v1, v2]
    by_cases a2 : h = h2
    · rw [a2, rmF_h2 m h12, v1, v2]; simp
    by_cases a3 : h = m.f h1
    · rw [a3, rmF_k1 m hk, vo _ d4 d3, vo _ d1 hk, s1, s2]
      revert hne; cases σ h1 <;> cases σ h2 <;> simp
    by_cases a4 : h = m.f h2
    · rw [a4, rmF_k2 m h12 hk, vo _ d1 hk, vo _ d4 d3, s1, s2]
      revert hne; cases σ h1 <;> cases σ h2 <;> simp
    · have b1 : m.f h ≠ h1 := fun e => a3 (by rw [← e, m.inv])
      have b2 : m.f h ≠ h2 := fun e => a4 (by rw [← e, m.inv])
      rw [rmF_other m a1 a2 a3 a4, vo _ b1 b2, vo _ a1 a2]
      exact hσ.1 h
  · intro v
    rw [bal_eq cell h12 hc (bwdσ h1 h2 σ b) σ vo (by rw [v1, v2]; cases b <;> simp) hne v]
    exact hσ.2 v

theorem eo_rm [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] (cell : H → V) (m : Mat H) {h1 h2 : H} (h12 : h1 ≠ h2) (hk : m.f h1 ≠ h2)
    (hc : cell h1 = cell h2) :
    eo cell (rm m h1 h2 h12 hk) =
      2 * (univ.filter (fun σ : H → Bool => IsEO cell m σ ∧ σ h1 ≠ σ h2)).card := by
  have d1 : m.f h1 ≠ h1 := m.nf h1
  have d3 : m.f h2 ≠ h2 := m.nf h2
  have d4 : m.f h2 ≠ h1 := rm_d4 m hk
  let e : {σ' : H → Bool // IsEO cell (rm m h1 h2 h12 hk) σ'} ≃
      {σ : H → Bool // IsEO cell m σ ∧ σ h1 ≠ σ h2} × Bool :=
    { toFun := fun σ' => (⟨fwdσ m h1 h2 σ'.1, fwd_ok cell m h12 hk hc σ'.1 σ'.2⟩, σ'.1 h1)
      invFun := fun p => ⟨bwdσ h1 h2 p.1.1 p.2, bwd_ok cell m h12 hk hc p.1.1 p.1.2.1 p.1.2.2 p.2⟩
      left_inv := by
        rintro ⟨σ', hσ'⟩
        apply Subtype.ext
        funext h
        have e1 : σ' h2 = !σ' h1 := by have := hσ'.1 h1; rwa [rm_f, rmF_h1] at this
        by_cases a1 : h = h1
        · simp [bwdσ, a1]
        by_cases a2 : h = h2
        · simp [bwdσ, a2, Ne.symm h12, e1]
        · simp [bwdσ, fwdσ, a1, a2]
      right_inv := by
        rintro ⟨⟨σ, hσ, hne⟩, b⟩
        have s1 : σ (m.f h1) = !σ h1 := hσ.1 h1
        have s2 : σ (m.f h2) = !σ h2 := hσ.1 h2
        apply Prod.ext
        · apply Subtype.ext
          funext h
          by_cases a1 : h = h1
          · simp [bwdσ, fwdσ, a1, d1, hk, s1]
          by_cases a2 : h = h2
          · simp [bwdσ, fwdσ, a2, Ne.symm h12, d4, d3, s2]
          · simp [bwdσ, fwdσ, a1, a2]
        · simp [bwdσ] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype, Fintype.card_subtype] at hcard
  unfold eo
  omega

/-! ### effect on the multiplicity matrix and on the measure -/

theorem Wof_eq_sum [Fintype H] [DecidableEq V] (cell : H → V) (m : Mat H) (a b : V) :
    Wof cell m a b = ∑ h, dl (cell h) (cell (m.f h)) a b := by
  unfold Wof dl
  rw [Finset.card_filter]

theorem Wof_rm [Fintype H] [DecidableEq H] [DecidableEq V] (cell : H → V) (m : Mat H) {h1 h2 : H} (h12 : h1 ≠ h2) (hk : m.f h1 ≠ h2)
    (hc : cell h1 = cell h2) (a b : V) :
    Wof cell (rm m h1 h2 h12 hk) a b
      + (dl (cell h1) (cell (m.f h1)) a b + dl (cell h1) (cell (m.f h2)) a b
         + dl (cell (m.f h1)) (cell h1) a b + dl (cell (m.f h2)) (cell h1) a b)
    = Wof cell m a b
      + (2 * dl (cell h1) (cell h1) a b + dl (cell (m.f h1)) (cell (m.f h2)) a b
         + dl (cell (m.f h2)) (cell (m.f h1)) a b) := by
  have d1 : m.f h1 ≠ h1 := m.nf h1
  have d3 : m.f h2 ≠ h2 := m.nf h2
  have d4 : m.f h2 ≠ h1 := rm_d4 m hk
  have d5 : m.f h1 ≠ m.f h2 := rm_d5 m h12
  have key : ∑ h : H, (dl (cell h) (cell ((rm m h1 h2 h12 hk).f h)) a b
      + ((if h = h1 then dl (cell h1) (cell (m.f h1)) a b else 0)
        + (if h = h2 then dl (cell h1) (cell (m.f h2)) a b else 0)
        + (if h = m.f h1 then dl (cell (m.f h1)) (cell h1) a b else 0)
        + (if h = m.f h2 then dl (cell (m.f h2)) (cell h1) a b else 0)))
      = ∑ h : H, (dl (cell h) (cell (m.f h)) a b
      + ((if h = h1 then dl (cell h1) (cell h1) a b else 0)
        + (if h = h2 then dl (cell h1) (cell h1) a b else 0)
        + (if h = m.f h1 then dl (cell (m.f h1)) (cell (m.f h2)) a b else 0)
        + (if h = m.f h2 then dl (cell (m.f h2)) (cell (m.f h1)) a b else 0))) := by
    apply Finset.sum_congr rfl
    intro h _
    rw [rm_f]
    by_cases a1 : h = h1
    · rw [a1, rmF_h1, if_pos rfl, if_neg h12, if_neg (Ne.symm d1), if_neg (Ne.symm d4),
        if_pos rfl, if_neg h12, if_neg (Ne.symm d1), if_neg (Ne.symm d4), ← hc]
      omega
    by_cases a2 : h = h2
    · rw [a2, rmF_h2 m h12, if_neg (Ne.symm h12), if_pos rfl, if_neg (Ne.symm hk),
        if_neg (Ne.symm d3), if_neg (Ne.symm h12), if_pos rfl, if_neg (Ne.symm hk),
        if_neg (Ne.symm d3), ← hc]
      omega
    by_cases a3 : h = m.f h1
    · rw [a3, rmF_k1 m hk, if_neg d1, if_neg hk, if_pos rfl, if_neg d5,
        if_neg d1, if_neg hk, if_pos rfl, if_neg d5, m.inv]
      omega
    by_cases a4 : h = m.f h2
    · rw [a4, rmF_k2 m h12 hk, if_neg d4, if_neg d3, if_neg (Ne.symm d5), if_pos rfl,
        if_neg d4, if_neg d3, if_neg (Ne.symm d5), if_pos rfl, m.inv, ← hc]
      omega
    · rw [rmF_other m a1 a2 a3 a4, if_neg a1, if_neg a2, if_neg a3, if_neg a4,
        if_neg a1, if_neg a2, if_neg a3, if_neg a4]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
  rw [Wof_eq_sum, Wof_eq_sum]
  omega

theorem nsm_rm [Fintype H] [DecidableEq H] [DecidableEq V] (cell : H → V) (m : Mat H) {h1 h2 : H} (h12 : h1 ≠ h2) (hk : m.f h1 ≠ h2)
    (hc : cell h1 = cell h2) (o1 : cell (m.f h1) ≠ cell h1) (o2 : cell (m.f h2) ≠ cell h2) :
    nsm cell (rm m h1 h2 h12 hk) < nsm cell m := by
  unfold nsm
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨h1, ?_, ?_⟩
  · intro h hh
    rw [Finset.mem_filter] at hh ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hh2 := hh.2
    rw [rm_f] at hh2
    by_cases a1 : h = h1
    · rw [a1, rmF_h1] at hh2; exact absurd hc.symm hh2
    by_cases a2 : h = h2
    · rw [a2, rmF_h2 m h12] at hh2; exact absurd hc hh2
    by_cases a3 : h = m.f h1
    · rw [a3, m.inv]; exact Ne.symm o1
    by_cases a4 : h = m.f h2
    · rw [a4, m.inv]; exact Ne.symm o2
    · rw [rmF_other m a1 a2 a3 a4] at hh2; exact hh2
  · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, o1⟩
  · rw [Finset.mem_filter]
    intro hh
    apply hh.2
    rw [rm_f, rmF_h1]
    exact hc.symm

/-! ### general facts on the multiplicity matrix -/

theorem Wof_symm [Fintype H] [DecidableEq V] (cell : H → V) (m : Mat H) (a b : V) : Wof cell m a b = Wof cell m b a := by
  unfold Wof
  apply Finset.card_bij (fun h _ => m.f h)
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    rw [m.inv]; exact ⟨hh.2, hh.1⟩
  · intro h1 _ h2 _ e; exact m.inj e
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    refine ⟨m.f h, ?_, m.inv h⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [m.inv]; exact ⟨hh.2, hh.1⟩

theorem Wof_row [Fintype V] [DecidableEq V] [Fintype H] (cell : H → V) (m : Mat H) (a : V) : ∑ b, Wof cell m a b = sz cell a := by
  unfold Wof sz
  rw [Finset.card_eq_sum_card_fiberwise (f := fun h => cell (m.f h))
    (s := univ.filter (fun h : H => cell h = a)) (t := univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.filter_filter]

theorem Wof_le_sz [Fintype V] [DecidableEq V] [Fintype H] (cell : H → V) (m : Mat H) (a b : V) : Wof cell m a b ≤ sz cell a := by
  rw [← Wof_row cell m a]
  exact Finset.single_le_sum (f := fun b => Wof cell m a b) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ b)

theorem exists_dart [Fintype H] [DecidableEq V] (cell : H → V) (m : Mat H) (a b : V) (A : Finset H)
    (hlt : (A.filter (fun h : H => cell h = a ∧ cell (m.f h) = b)).card < Wof cell m a b) :
    ∃ h, cell h = a ∧ cell (m.f h) = b ∧ h ∉ A := by
  obtain ⟨e, he, hne⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
  refine ⟨e, he.1, he.2, ?_⟩
  intro hA
  apply hne
  simp only [Finset.mem_filter]
  exact ⟨hA, he⟩

end OMAEO

namespace OMAEO

open Finset

variable {V H : Type}

/-! ### enumerating the darts of a cell -/

theorem cell_two [Fintype H] [DecidableEq H] [DecidableEq V] (cell : H → V) (c : V) {h1 h2 : H}
    (hsz : sz cell c = 2) (h12 : h1 ≠ h2) (c1 : cell h1 = c) (c2 : cell h2 = c) :
    univ.filter (fun h : H => cell h = c) = {h1, h2} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro h hh
    rw [Finset.mem_insert, Finset.mem_singleton] at hh
    rw [Finset.mem_filter]
    rcases hh with e | e
    · rw [e]; exact ⟨Finset.mem_univ _, c1⟩
    · rw [e]; exact ⟨Finset.mem_univ _, c2⟩
  · rw [Finset.card_pair h12]
    unfold sz at hsz
    omega

theorem cell_four [Fintype H] [DecidableEq H] [DecidableEq V] (cell : H → V) (c : V)
    {h1 h2 h3 h4 : H} (hsz : sz cell c = 4)
    (h12 : h1 ≠ h2) (h13 : h1 ≠ h3) (h14 : h1 ≠ h4) (h23 : h2 ≠ h3) (h24 : h2 ≠ h4) (h34 : h3 ≠ h4)
    (c1 : cell h1 = c) (c2 : cell h2 = c) (c3 : cell h3 = c) (c4 : cell h4 = c) :
    univ.filter (fun h : H => cell h = c) = {h1, h2, h3, h4} := by
  have n1 : h1 ∉ ({h2, h3, h4} : Finset H) := by simp [h12, h13, h14]
  have n2 : h2 ∉ ({h3, h4} : Finset H) := by simp [h23, h24]
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro h hh
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hh
    rw [Finset.mem_filter]
    rcases hh with e | e | e | e
    · rw [e]; exact ⟨Finset.mem_univ _, c1⟩
    · rw [e]; exact ⟨Finset.mem_univ _, c2⟩
    · rw [e]; exact ⟨Finset.mem_univ _, c3⟩
    · rw [e]; exact ⟨Finset.mem_univ _, c4⟩
  · rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2, Finset.card_pair h34]
    unfold sz at hsz
    omega

theorem bal_four [Fintype H] [DecidableEq H] [DecidableEq V] (cell : H → V) (v : V)
    {h1 h2 h3 h4 : H} (hf : univ.filter (fun h : H => cell h = v) = {h1, h2, h3, h4})
    (h12 : h1 ≠ h2) (h13 : h1 ≠ h3) (h14 : h1 ≠ h4) (h23 : h2 ≠ h3) (h24 : h2 ≠ h4) (h34 : h3 ≠ h4)
    (σ : H → Bool) :
    ∑ h, (if cell h = v then sg (σ h) else 0)
      = sg (σ h1) + sg (σ h2) + sg (σ h3) + sg (σ h4) := by
  have n1 : h1 ∉ ({h2, h3, h4} : Finset H) := by simp [h12, h13, h14]
  have n2 : h2 ∉ ({h3, h4} : Finset H) := by simp [h23, h24]
  rw [← Finset.sum_filter, hf, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_pair h34]
  ring

/-! ### removing a strand (degree-two cell, or the non-loop part of a cell with a loop) -/

theorem strand [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] (cell : H → V) (m : Mat H)
    (c n1 n2 : V)
    (hc : (sz cell c = 2 ∧ Wof cell m c c = 0) ∨ (sz cell c = 4 ∧ Wof cell m c c = 2))
    (hn1 : n1 ≠ c) (hn2 : n2 ≠ c) (w1 : 1 ≤ Wof cell m c n1) (w2 : 1 ≤ Wof cell m c n2)
    (w12 : n1 = n2 → 2 ≤ Wof cell m c n1) :
    ∃ m' : Mat H, eo cell m' = 2 * eo cell m ∧ nsm cell m' < nsm cell m ∧
      ∀ a b, Wof cell m' a b = Wr (Wof cell m) c n1 n2 a b := by
  obtain ⟨h1, c1, l1, -⟩ := exists_dart cell m c n1 ∅ (by
    rw [Finset.filter_empty, Finset.card_empty]; omega)
  obtain ⟨h2, c2, l2, hh2⟩ := exists_dart cell m c n2 {h1} (by
    rw [Finset.card_filter, Finset.sum_singleton]
    by_cases e : n1 = n2
    · have := w12 e
      rw [← e]
      split_ifs <;> omega
    · rw [if_neg (fun hh => e (by rw [← l1, hh.2]))]
      omega)
  have h12 : h1 ≠ h2 := by
    intro e
    apply hh2
    rw [e]
    exact Finset.mem_singleton_self _
  have hk : m.f h1 ≠ h2 := by
    intro e
    apply hn1
    rw [← l1, e, c2]
  have hcc : cell h1 = cell h2 := by rw [c1, c2]
  refine ⟨rm m h1 h2 h12 hk, ?_, ?_, ?_⟩
  · rw [eo_rm cell m h12 hk hcc]
    congr 1
    unfold eo
    congr 1
    apply Finset.filter_congr
    intro σ _
    constructor
    · exact fun h => h.1
    · intro hσ
      refine ⟨hσ, ?_⟩
      rcases hc with ⟨hs, _⟩ | ⟨hs, hw⟩
      · have hf := cell_two cell c hs h12 c1 c2
        have hb := hσ.2 c
        rw [← Finset.sum_filter, hf, Finset.sum_pair h12] at hb
        exact sg_ne _ _ hb
      · obtain ⟨h3, c3, l3, -⟩ := exists_dart cell m c c ∅ (by
          rw [Finset.filter_empty, Finset.card_empty]; omega)
        have h13 : h1 ≠ h3 := by intro e; apply hn1; rw [← l1, e, l3]
        have h23 : h2 ≠ h3 := by intro e; apply hn2; rw [← l2, e, l3]
        have h14 : h1 ≠ m.f h3 := by intro e; apply hn1; rw [← l1, e, m.inv, c3]
        have h24 : h2 ≠ m.f h3 := by intro e; apply hn2; rw [← l2, e, m.inv, c3]
        have h34 : h3 ≠ m.f h3 := Ne.symm (m.nf h3)
        have hf := cell_four cell c hs h12 h13 h14 h23 h24 h34 c1 c2 c3 l3
        have hb := hσ.2 c
        rw [bal_four cell c hf h12 h13 h14 h23 h24 h34 σ, hσ.1 h3] at hb
        have h0 := sg_not (σ h3)
        apply sg_ne
        linarith
  · exact nsm_rm cell m h12 hk hcc (by rw [l1, c1]; exact hn1) (by rw [l2, c2]; exact hn2)
  · intro a b
    have key := Wof_rm cell m h12 hk hcc a b
    rw [c1, l1, l2] at key
    unfold Wr
    omega

/-! ### splitting a degree-four cell -/

theorem split_pair [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] (cell : H → V)
    (m : Mat H) (v : V) {h1 h2 h3 h4 : H}
    (hf : univ.filter (fun h : H => cell h = v) = {h1, h2, h3, h4})
    (h12 : h1 ≠ h2) (h13 : h1 ≠ h3) (h14 : h1 ≠ h4) (h23 : h2 ≠ h3) (h24 : h2 ≠ h4) (h34 : h3 ≠ h4)
    (c1 : cell h1 = v) (c2 : cell h2 = v) (c3 : cell h3 = v) (c4 : cell h4 = v)
    (o1 : cell (m.f h1) ≠ v) (o2 : cell (m.f h2) ≠ v) (o3 : cell (m.f h3) ≠ v)
    (o4 : cell (m.f h4) ≠ v) :
    ∃ m' : Mat H,
      eo cell m' = 4 * (univ.filter (fun σ : H → Bool => IsEO cell m σ ∧ σ h1 ≠ σ h2)).card ∧
      nsm cell m' < nsm cell m ∧
      ∀ a b, Wof cell m' a b =
        Wr (Wr (Wof cell m) v (cell (m.f h1)) (cell (m.f h2))) v (cell (m.f h3)) (cell (m.f h4))
          a b := by
  have hk : m.f h1 ≠ h2 := fun e => o1 (by rw [e, c2])
  have f1 : (rm m h1 h2 h12 hk).f h1 = h2 := by rw [rm_f, rmF_h1]
  have f3 : (rm m h1 h2 h12 hk).f h3 = m.f h3 := by
    rw [rm_f]
    exact rmF_other m (Ne.symm h13) (Ne.symm h23) (fun e => o1 (by rw [← e, c3]))
      (fun e => o2 (by rw [← e, c3]))
  have f4 : (rm m h1 h2 h12 hk).f h4 = m.f h4 := by
    rw [rm_f]
    exact rmF_other m (Ne.symm h14) (Ne.symm h24) (fun e => o1 (by rw [← e, c4]))
      (fun e => o2 (by rw [← e, c4]))
  have hk' : (rm m h1 h2 h12 hk).f h3 ≠ h4 := by
    rw [f3]
    exact fun e => o3 (by rw [e, c4])
  have hc12 : cell h1 = cell h2 := by rw [c1, c2]
  have hc34 : cell h3 = cell h4 := by rw [c3, c4]
  refine ⟨rm (rm m h1 h2 h12 hk) h3 h4 h34 hk', ?_, ?_, ?_⟩
  · rw [eo_rm cell (rm m h1 h2 h12 hk) h34 hk' hc34]
    have hforced : univ.filter (fun σ : H → Bool =>
        IsEO cell (rm m h1 h2 h12 hk) σ ∧ σ h3 ≠ σ h4)
        = univ.filter (fun σ : H → Bool => IsEO cell (rm m h1 h2 h12 hk) σ) := by
      apply Finset.filter_congr
      intro σ _
      constructor
      · exact fun h => h.1
      · intro hσ
        refine ⟨hσ, ?_⟩
        have hb := hσ.2 v
        rw [bal_four cell v hf h12 h13 h14 h23 h24 h34 σ] at hb
        have h2' := hσ.1 h1
        rw [f1] at h2'
        rw [h2'] at hb
        have h0 := sg_not (σ h1)
        apply sg_ne
        linarith
    rw [hforced]
    have key := eo_rm cell m h12 hk hc12
    unfold eo at key
    omega
  · calc nsm cell (rm (rm m h1 h2 h12 hk) h3 h4 h34 hk')
        < nsm cell (rm m h1 h2 h12 hk) :=
          nsm_rm cell (rm m h1 h2 h12 hk) h34 hk' hc34 (by rw [f3, c3]; exact o3)
            (by rw [f4, c4]; exact o4)
      _ < nsm cell m :=
          nsm_rm cell m h12 hk hc12 (by rw [c1]; exact o1) (by rw [c2]; exact o2)
  · intro a b
    have e2 := Wof_rm cell (rm m h1 h2 h12 hk) h34 hk' hc34 a b
    rw [f3, f4, c3] at e2
    have e1 := Wof_rm cell m h12 hk hc12 a b
    rw [c1] at e1
    unfold Wr
    omega

theorem dcount [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] (cell : H → V)
    (m : Mat H) (v : V) {h1 h2 h3 h4 : H}
    (hf : univ.filter (fun h : H => cell h = v) = {h1, h2, h3, h4})
    (h12 : h1 ≠ h2) (h13 : h1 ≠ h3) (h14 : h1 ≠ h4) (h23 : h2 ≠ h3) (h24 : h2 ≠ h4)
    (h34 : h3 ≠ h4) :
    (univ.filter (fun σ : H → Bool => IsEO cell m σ ∧ σ h1 ≠ σ h2)).card
      + (univ.filter (fun σ : H → Bool => IsEO cell m σ ∧ σ h1 ≠ σ h3)).card
      + (univ.filter (fun σ : H → Bool => IsEO cell m σ ∧ σ h1 ≠ σ h4)).card
      = 2 * eo cell m := by
  unfold eo
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hσ : IsEO cell m σ
  · have hb := hσ.2 v
    rw [bal_four cell v hf h12 h13 h14 h23 h24 h34 σ] at hb
    have key := sg_four (σ h1) (σ h2) (σ h3) (σ h4) hb
    simp only [hσ, true_and, if_true]
    omega
  · simp [hσ]

theorem split4 [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] (cell : H → V)
    (m : Mat H) (v n1 n2 n3 n4 : V) (hsz : sz cell v = 4) (hvv : Wof cell m v v = 0)
    (hen : ∀ b, Wof cell m v b = (if n1 = b then 1 else 0) + (if n2 = b then 1 else 0)
      + (if n3 = b then 1 else 0) + (if n4 = b then 1 else 0)) :
    ∃ ma mb mc : Mat H, eo cell ma + eo cell mb + eo cell mc = 8 * eo cell m ∧
      nsm cell ma < nsm cell m ∧ nsm cell mb < nsm cell m ∧ nsm cell mc < nsm cell m ∧
      (∀ a b, Wof cell ma a b = Wr (Wr (Wof cell m) v n1 n2) v n3 n4 a b) ∧
      (∀ a b, Wof cell mb a b = Wr (Wr (Wof cell m) v n1 n3) v n2 n4 a b) ∧
      (∀ a b, Wof cell mc a b = Wr (Wr (Wof cell m) v n1 n4) v n2 n3 a b) := by
  have hv := hen v
  rw [hvv] at hv
  have nv1 : n1 ≠ v := by intro e; rw [if_pos e] at hv; omega
  have nv2 : n2 ≠ v := by intro e; rw [if_pos e] at hv; omega
  have nv3 : n3 ≠ v := by intro e; rw [if_pos e] at hv; omega
  have nv4 : n4 ≠ v := by intro e; rw [if_pos e] at hv; omega
  have lab : ∀ (h : H) (p q : V), cell h = v → cell (m.f h) = p →
      (if cell h = v ∧ cell (m.f h) = q then 1 else 0) = (if p = q then 1 else 0) := by
    intro h p q ch lh
    rw [ch, lh]
    simp
  obtain ⟨h1, c1, l1, -⟩ := exists_dart cell m v n1 ∅ (by
    rw [Finset.filter_empty, Finset.card_empty]
    have := hen n1
    rw [if_pos rfl] at this
    omega)
  obtain ⟨h2, c2, l2, x2⟩ := exists_dart cell m v n2 {h1} (by
    rw [Finset.card_filter, Finset.sum_singleton, lab h1 n1 n2 c1 l1]
    have := hen n2
    rw [if_pos rfl] at this
    omega)
  have h12 : h1 ≠ h2 := by
    intro e; apply x2; rw [e]; exact Finset.mem_singleton_self _
  obtain ⟨h3, c3, l3, x3⟩ := exists_dart cell m v n3 {h1, h2} (by
    rw [Finset.card_filter, Finset.sum_pair h12, lab h1 n1 n3 c1 l1, lab h2 n2 n3 c2 l2]
    have := hen n3
    rw [if_pos rfl] at this
    omega)
  have h13 : h1 ≠ h3 := by
    intro e; apply x3; rw [e]; simp
  have h23 : h2 ≠ h3 := by
    intro e; apply x3; rw [e]; simp
  have n23 : h1 ∉ ({h2, h3} : Finset H) := by simp [h12, h13]
  obtain ⟨h4, c4, l4, x4⟩ := exists_dart cell m v n4 {h1, h2, h3} (by
    rw [Finset.card_filter, Finset.sum_insert n23, Finset.sum_pair h23, lab h1 n1 n4 c1 l1,
      lab h2 n2 n4 c2 l2, lab h3 n3 n4 c3 l3]
    have := hen n4
    rw [if_pos rfl] at this
    omega)
  have h14 : h1 ≠ h4 := by
    intro e; apply x4; rw [e]; simp
  have h24 : h2 ≠ h4 := by
    intro e; apply x4; rw [e]; simp
  have h34 : h3 ≠ h4 := by
    intro e; apply x4; rw [e]; simp
  have hf := cell_four cell v hsz h12 h13 h14 h23 h24 h34 c1 c2 c3 c4
  have o1 : cell (m.f h1) ≠ v := by rw [l1]; exact nv1
  have o2 : cell (m.f h2) ≠ v := by rw [l2]; exact nv2
  have o3 : cell (m.f h3) ≠ v := by rw [l3]; exact nv3
  have o4 : cell (m.f h4) ≠ v := by rw [l4]; exact nv4
  have hfb : univ.filter (fun h : H => cell h = v) = {h1, h3, h2, h4} := by
    rw [hf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hfc : univ.filter (fun h : H => cell h = v) = {h1, h4, h2, h3} := by
    rw [hf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  obtain ⟨ma, ea, na, wa⟩ := split_pair cell m v hf h12 h13 h14 h23 h24 h34 c1 c2 c3 c4
    o1 o2 o3 o4
  obtain ⟨mb, eb, nb, wb⟩ := split_pair cell m v hfb h13 h12 h14 (Ne.symm h23) h34 h24
    c1 c3 c2 c4 o1 o3 o2 o4
  obtain ⟨mc, ec, nc, wc⟩ := split_pair cell m v hfc h14 h12 h13 (Ne.symm h24) (Ne.symm h34) h23
    c1 c4 c2 c3 o1 o4 o2 o3
  have hd := dcount cell m v hf h12 h13 h14 h23 h24 h34
  refine ⟨ma, mb, mc, by omega, na, nb, nc, ?_, ?_, ?_⟩
  · intro a b; rw [wa a b, l1, l2, l3, l4]
  · intro a b; rw [wb a b, l1, l2, l3, l4]
  · intro a b; rw [wc a b, l1, l2, l3, l4]

/-! ### halving along the matching: parity and the crude bound -/

theorem half_card [Fintype H] [DecidableEq H] (m : Mat H) (P : H → Prop) [DecidablePred P]
    (hP : ∀ h, P h → P (m.f h)) :
    (univ.filter P).card = 2 * (univ.filter (fun h : H =>
      P h ∧ (Fintype.equivFin H) h < (Fintype.equivFin H) (m.f h))).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := univ.filter P)
    (fun h : H => (Fintype.equivFin H) h < (Fintype.equivFin H) (m.f h))
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have hbij : (univ.filter (fun h : H =>
      P h ∧ ¬ (Fintype.equivFin H) h < (Fintype.equivFin H) (m.f h))).card
      = (univ.filter (fun h : H =>
      P h ∧ (Fintype.equivFin H) h < (Fintype.equivFin H) (m.f h))).card := by
    apply Finset.card_bij (fun h _ => m.f h)
    · intro h hh
      rw [Finset.mem_filter] at hh ⊢
      refine ⟨Finset.mem_univ _, hP h hh.2.1, ?_⟩
      rw [m.inv]
      have hne : (Fintype.equivFin H) h ≠ (Fintype.equivFin H) (m.f h) := by
        intro e
        exact m.nf h ((Fintype.equivFin H).injective e).symm
      have := hh.2.2
      omega
    · intro a _ b _ e
      exact m.inj e
    · intro h hh
      rw [Finset.mem_filter] at hh
      refine ⟨m.f h, ?_, m.inv h⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hP h hh.2.1, ?_⟩
      rw [m.inv]
      have := hh.2.2
      omega
  omega

theorem Wof_self_even [Fintype H] [DecidableEq H] [DecidableEq V] (cell : H → V) (m : Mat H)
    (a : V) : ∃ k, Wof cell m a a = 2 * k := by
  refine ⟨_, half_card m (fun h => cell h = a ∧ cell (m.f h) = a) ?_⟩
  intro h hh
  rw [m.inv]
  exact ⟨hh.2, hh.1⟩

theorem eo_le_pow [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] (cell : H → V)
    (m : Mat H) (r : ℕ) (hr : Fintype.card H = 2 * r) : eo cell m ≤ 2 ^ r := by
  have hhalf := half_card m (fun _ : H => True) (fun _ _ => trivial)
  simp only [true_and, Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ]
    at hhalf
  have hR : (univ.filter (fun h : H =>
      (Fintype.equivFin H) h < (Fintype.equivFin H) (m.f h))).card = r := by omega
  have hinj : Function.Injective (fun (σ : {σ : H → Bool // IsEO cell m σ})
      (x : {h : H // h ∈ univ.filter (fun h : H =>
        (Fintype.equivFin H) h < (Fintype.equivFin H) (m.f h))}) => σ.1 x.1) := by
    rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩ e
    apply Subtype.ext
    funext h
    have hval : ∀ h : H, (Fintype.equivFin H) h < (Fintype.equivFin H) (m.f h) → σ h = τ h := by
      intro h hlt
      exact congrFun e ⟨h, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hlt⟩⟩
    by_cases hlt : (Fintype.equivFin H) h < (Fintype.equivFin H) (m.f h)
    · exact hval h hlt
    · have hne : (Fintype.equivFin H) h ≠ (Fintype.equivFin H) (m.f h) := by
        intro e'
        exact m.nf h ((Fintype.equivFin H).injective e').symm
      have hlt' : (Fintype.equivFin H) (m.f h) < (Fintype.equivFin H) (m.f (m.f h)) := by
        rw [m.inv]; omega
      have h1 := hval (m.f h) hlt'
      rw [hσ.1 h, hτ.1 h] at h1
      exact Bool.not_inj h1
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hR] at hle
  exact hle

theorem sum_sz [Fintype V] [DecidableEq V] [Fintype H] (cell : H → V) :
    ∑ a, sz cell a = Fintype.card H := by
  unfold sz
  rw [← Finset.card_univ]
  exact (Finset.card_eq_sum_card_fiberwise (f := cell) (s := univ) (t := univ)
    (fun _ _ => Finset.mem_univ _)).symm

end OMAEO

namespace OMAEO

open Finset

variable {V H : Type}

/-! ### constants -/

noncomputable def cs : ℝ := (24 : ℝ) ^ ((1 : ℝ) / 10)

noncomputable def cr : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 6)

theorem cs_pos : 0 < cs := Real.rpow_pos_of_pos (by norm_num) _

theorem cr_pos : 0 < cr := Real.rpow_pos_of_pos (by norm_num) _

theorem cs_pow : cs ^ 10 = 24 := by
  unfold cs
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem cr_pow : cr ^ 6 = 2 := by
  unfold cr
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem cs_lo : (13741 / 10000 : ℝ) < cs := by
  by_contra h
  have h' : cs ≤ 13741 / 10000 := not_lt.mp h
  have := pow_le_pow_left₀ cs_pos.le h' 10
  rw [cs_pow] at this
  norm_num at this

theorem cs_hi : cs < (13742 / 10000 : ℝ) := by
  by_contra h
  have h' : (13742 / 10000 : ℝ) ≤ cs := not_lt.mp h
  have := pow_le_pow_left₀ (by norm_num) h' 10
  rw [cs_pow] at this
  norm_num at this

theorem cr_lo : (11224 / 10000 : ℝ) < cr := by
  by_contra h
  have h' : cr ≤ 11224 / 10000 := not_lt.mp h
  have := pow_le_pow_left₀ cr_pos.le h' 6
  rw [cr_pow] at this
  norm_num at this

theorem cr_hi : cr < (11225 / 10000 : ℝ) := by
  by_contra h
  have h' : (11225 / 10000 : ℝ) ≤ cr := not_lt.mp h
  have := pow_le_pow_left₀ (by norm_num) h' 6
  rw [cr_pow] at this
  norm_num at this

/-! ### the potential -/

/-- diagonal weight of a cell of size `k` with `w` self-matched darts -/
noncomputable def dg (k w : ℕ) : ℝ :=
  if k = 4 then (if w = 0 then cs ^ 2 else if w = 2 then 2 * cs else 4)
  else if k = 2 then (if w = 0 then cr ^ 2 else 2)
  else 1

/-- weight of a pair of cells of sizes `k1`, `k2` joined by `w` edges -/
noncomputable def ec (k1 k2 w : ℕ) : ℝ :=
  if w ≤ 1 then 1
  else if k1 = 4 ∧ k2 = 4 then (if w = 2 then 8 / 7 else if w = 3 then 11 / 8 else 17 / 10)
  else cr ^ 2

noncomputable def Psi [Fintype V] [LinearOrder V] (k : V → ℕ) (W : V → V → ℕ) : ℝ :=
  (∏ a, dg (k a) (W a a)) *
    ∏ p : V × V, (if p.1 < p.2 then ec (k p.1) (k p.2) (W p.1 p.2) else 1)

theorem dg_pos (k w : ℕ) : 0 < dg k w := by
  have := cs_pos
  have := cr_pos
  unfold dg
  split_ifs <;> positivity

theorem ec_pos (k1 k2 w : ℕ) : 0 < ec k1 k2 w := by
  have := cr_pos
  unfold ec
  split_ifs <;> positivity

theorem ec_comm (k1 k2 w : ℕ) : ec k1 k2 w = ec k2 k1 w := by
  unfold ec
  simp only [and_comm]

theorem Psi_pos [Fintype V] [LinearOrder V] (k : V → ℕ) (W : V → V → ℕ) : 0 < Psi k W := by
  unfold Psi
  apply mul_pos
  · exact Finset.prod_pos (fun a _ => dg_pos _ _)
  · apply Finset.prod_pos
    intro p _
    split_ifs
    · exact ec_pos _ _ _
    · exact one_pos

theorem Psi_diag [Fintype V] [LinearOrder V] (k : V → ℕ) (W W' : V → V → ℕ) (a : V)
    (hag : ∀ p q, ¬ (p = a ∧ q = a) → W' p q = W p q) :
    Psi k W' * dg (k a) (W a a) = Psi k W * dg (k a) (W' a a) := by
  unfold Psi
  have hpair : ∏ p : V × V, (if p.1 < p.2 then ec (k p.1) (k p.2) (W' p.1 p.2) else 1)
      = ∏ p : V × V, (if p.1 < p.2 then ec (k p.1) (k p.2) (W p.1 p.2) else 1) := by
    apply Finset.prod_congr rfl
    intro p _
    by_cases hlt : p.1 < p.2
    · rw [if_pos hlt, if_pos hlt, hag p.1 p.2 (fun h => by rw [h.1, h.2] at hlt; exact lt_irrefl _ hlt)]
    · rw [if_neg hlt, if_neg hlt]
  have hd' := Finset.mul_prod_erase univ (fun b => dg (k b) (W' b b)) (Finset.mem_univ a)
  have hd := Finset.mul_prod_erase univ (fun b => dg (k b) (W b b)) (Finset.mem_univ a)
  have herase : ∏ b ∈ univ.erase a, dg (k b) (W' b b) = ∏ b ∈ univ.erase a, dg (k b) (W b b) := by
    apply Finset.prod_congr rfl
    intro b hb
    rw [hag b b (fun h => (Finset.mem_erase.mp hb).1 h.1)]
  rw [hpair, ← hd', ← hd, herase]
  ring

theorem Psi_pair [Fintype V] [LinearOrder V] (k : V → ℕ) (W W' : V → V → ℕ) (a b : V)
    (hab : a ≠ b)
    (hag : ∀ p q, ¬ (p = a ∧ q = b) → ¬ (p = b ∧ q = a) → W' p q = W p q)
    (hs : W a b = W b a) (hs' : W' a b = W' b a) :
    Psi k W' * ec (k a) (k b) (W a b) = Psi k W * ec (k a) (k b) (W' a b) := by
  have hdiag : ∏ c, dg (k c) (W' c c) = ∏ c, dg (k c) (W c c) := by
    apply Finset.prod_congr rfl
    intro c _
    rw [hag c c (fun h => hab (h.1.symm.trans h.2)) (fun h => hab (h.2.symm.trans h.1))]
  have main : ∀ x y : V, x < y → ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
      (∏ p : V × V, (if p.1 < p.2 then ec (k p.1) (k p.2) (W' p.1 p.2) else 1))
        * ec (k x) (k y) (W x y)
      = (∏ p : V × V, (if p.1 < p.2 then ec (k p.1) (k p.2) (W p.1 p.2) else 1))
        * ec (k x) (k y) (W' x y) := by
    intro x y hxy hor
    have h' := Finset.mul_prod_erase univ
      (fun p : V × V => if p.1 < p.2 then ec (k p.1) (k p.2) (W' p.1 p.2) else 1)
      (Finset.mem_univ (x, y))
    have h := Finset.mul_prod_erase univ
      (fun p : V × V => if p.1 < p.2 then ec (k p.1) (k p.2) (W p.1 p.2) else 1)
      (Finset.mem_univ (x, y))
    have herase : ∏ p ∈ univ.erase (x, y),
          (if p.1 < p.2 then ec (k p.1) (k p.2) (W' p.1 p.2) else 1)
        = ∏ p ∈ univ.erase (x, y),
          (if p.1 < p.2 then ec (k p.1) (k p.2) (W p.1 p.2) else 1) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hpne : p ≠ (x, y) := (Finset.mem_erase.mp hp).1
      by_cases hlt : p.1 < p.2
      · rw [if_pos hlt, if_pos hlt]
        have hp1 : ¬ (p.1 = x ∧ p.2 = y) := fun hh => hpne (Prod.ext hh.1 hh.2)
        have hp2 : ¬ (p.1 = y ∧ p.2 = x) := by
          intro hh
          rw [hh.1, hh.2] at hlt
          exact lt_asymm hlt hxy
        rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [hag p.1 p.2 (by rw [e1, e2]; exact hp1) (by rw [e1, e2]; exact hp2)]
        · rw [hag p.1 p.2 (by rw [e1, e2]; exact hp2) (by rw [e1, e2]; exact hp1)]
      · rw [if_neg hlt, if_neg hlt]
    simp only [if_pos hxy] at h' h
    rw [← h', ← h, herase]
    ring
  unfold Psi
  rw [hdiag]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have := main a b hlt (Or.inl ⟨rfl, rfl⟩)
    linear_combination (∏ c, dg (k c) (W c c)) * this
  · have := main b a hgt (Or.inr ⟨rfl, rfl⟩)
    rw [ec_comm (k a) (k b) (W a b), ec_comm (k a) (k b) (W' a b), hs, hs']
    linear_combination (∏ c, dg (k c) (W c c)) * this

/-! ### evaluating `Wr` -/

theorem dl_swap [DecidableEq V] (p q a b : V) : dl p q a b = dl q p b a := by
  unfold dl
  exact if_congr and_comm rfl rfl

theorem Wr_symm [DecidableEq V] (W : V → V → ℕ) (hsym : ∀ a b, W a b = W b a) (c p q a b : V) :
    Wr W c p q a b = Wr W c p q b a := by
  unfold Wr
  rw [hsym a b, dl_swap c c a b, dl_swap p q a b, dl_swap q p a b, dl_swap c p a b,
    dl_swap c q a b, dl_swap p c a b, dl_swap q c a b]
  omega

/-- value of `Wr` at the seven entries it changes (distinct `c`, `p`, `q`) -/
theorem Wr_cc [DecidableEq V] (W : V → V → ℕ) {c p q : V} (hp : p ≠ c) (hq : q ≠ c) :
    Wr W c p q c c = W c c + 2 := by
  have hp' := hp.symm
  have hq' := hq.symm
  simp [Wr, dl, *]

theorem Wr_cp [DecidableEq V] (W : V → V → ℕ) {c p q : V} (hp : p ≠ c) (hq : q ≠ c)
    (hpq : p ≠ q) : Wr W c p q c p = W c p - 1 := by
  have hp' := hp.symm
  have hq' := hq.symm
  have hpq' := hpq.symm
  simp [Wr, dl, *]

theorem Wr_pc [DecidableEq V] (W : V → V → ℕ) {c p q : V} (hp : p ≠ c) (hq : q ≠ c)
    (hpq : p ≠ q) : Wr W c p q p c = W p c - 1 := by
  have hp' := hp.symm
  have hq' := hq.symm
  have hpq' := hpq.symm
  simp [Wr, dl, *]

theorem Wr_cq [DecidableEq V] (W : V → V → ℕ) {c p q : V} (hp : p ≠ c) (hq : q ≠ c)
    (hpq : p ≠ q) : Wr W c p q c q = W c q - 1 := by
  have hp' := hp.symm
  have hq' := hq.symm
  have hpq' := hpq.symm
  simp [Wr, dl, *]

theorem Wr_qc [DecidableEq V] (W : V → V → ℕ) {c p q : V} (hp : p ≠ c) (hq : q ≠ c)
    (hpq : p ≠ q) : Wr W c p q q c = W q c - 1 := by
  have hp' := hp.symm
  have hq' := hq.symm
  have hpq' := hpq.symm
  simp [Wr, dl, *]

theorem Wr_pq [DecidableEq V] (W : V → V → ℕ) {c p q : V} (hp : p ≠ c) (hq : q ≠ c)
    (hpq : p ≠ q) : Wr W c p q p q = W p q + 1 := by
  have hp' := hp.symm
  have hq' := hq.symm
  have hpq' := hpq.symm
  simp [Wr, dl, *]

theorem Wr_qp [DecidableEq V] (W : V → V → ℕ) {c p q : V} (hp : p ≠ c) (hq : q ≠ c)
    (hpq : p ≠ q) : Wr W c p q q p = W q p + 1 := by
  have hp' := hp.symm
  have hq' := hq.symm
  have hpq' := hpq.symm
  simp [Wr, dl, *]

theorem dl_neg [DecidableEq V] {p q a b : V} (h : ¬ (a = p ∧ b = q)) : dl p q a b = 0 := by
  unfold dl
  rw [if_neg]
  intro hh
  exact h ⟨hh.1.symm, hh.2.symm⟩

theorem Wr_other [DecidableEq V] (W : V → V → ℕ) {c p q a b : V}
    (hcc : ¬ (a = c ∧ b = c)) (hcp : ¬ (a = c ∧ b = p)) (hpc : ¬ (a = p ∧ b = c))
    (hcq : ¬ (a = c ∧ b = q)) (hqc : ¬ (a = q ∧ b = c))
    (hpq : ¬ (a = p ∧ b = q)) (hqp : ¬ (a = q ∧ b = p)) :
    Wr W c p q a b = W a b := by
  unfold Wr
  rw [dl_neg hcc, dl_neg hpq, dl_neg hqp, dl_neg hcp, dl_neg hcq, dl_neg hpc, dl_neg hqc]
  omega

/-- value of `Wr` with a repeated neighbour -/
theorem Wr2_cc [DecidableEq V] (W : V → V → ℕ) {c n : V} (hn : n ≠ c) :
    Wr W c n n c c = W c c + 2 := by
  have hn' := hn.symm
  simp [Wr, dl, *]

theorem Wr2_cn [DecidableEq V] (W : V → V → ℕ) {c n : V} (hn : n ≠ c) :
    Wr W c n n c n = W c n - 2 := by
  have hn' := hn.symm
  simp [Wr, dl, *]

theorem Wr2_nc [DecidableEq V] (W : V → V → ℕ) {c n : V} (hn : n ≠ c) :
    Wr W c n n n c = W n c - 2 := by
  have hn' := hn.symm
  simp [Wr, dl, *]

theorem Wr2_nn [DecidableEq V] (W : V → V → ℕ) {c n : V} (hn : n ≠ c) :
    Wr W c n n n n = W n n + 2 := by
  have hn' := hn.symm
  simp [Wr, dl, *]

theorem Wr2_other [DecidableEq V] (W : V → V → ℕ) {c n a b : V}
    (hcc : ¬ (a = c ∧ b = c)) (hcn : ¬ (a = c ∧ b = n)) (hnc : ¬ (a = n ∧ b = c))
    (hnn : ¬ (a = n ∧ b = n)) : Wr W c n n a b = W a b := by
  unfold Wr
  rw [dl_neg hcc, dl_neg hnn, dl_neg hcn, dl_neg hnc]
  omega

theorem Psi_Wr_ne [Fintype V] [LinearOrder V] (k : V → ℕ) (W : V → V → ℕ)
    (hsym : ∀ a b, W a b = W b a) (c n1 n2 : V) (h1 : n1 ≠ c) (h2 : n2 ≠ c) (h12 : n1 ≠ n2) :
    Psi k (Wr W c n1 n2) * (dg (k c) (W c c) * ec (k c) (k n1) (W c n1)
        * ec (k c) (k n2) (W c n2) * ec (k n1) (k n2) (W n1 n2))
      = Psi k W * (dg (k c) (W c c + 2) * ec (k c) (k n1) (W c n1 - 1)
        * ec (k c) (k n2) (W c n2 - 1) * ec (k n1) (k n2) (W n1 n2 + 1)) := by
  have h1' : c ≠ n1 := Ne.symm h1
  have h2' : c ≠ n2 := Ne.symm h2
  have h12' : n2 ≠ n1 := Ne.symm h12
  obtain ⟨W1, hW1⟩ : ∃ W1 : V → V → ℕ, ∀ p q, W1 p q =
      if p = c ∧ q = c then W c c + 2 else W p q := ⟨_, fun _ _ => rfl⟩
  obtain ⟨W2, hW2⟩ : ∃ W2 : V → V → ℕ, ∀ p q, W2 p q =
      if (p = c ∧ q = n1) ∨ (p = n1 ∧ q = c) then W c n1 - 1 else W1 p q := ⟨_, fun _ _ => rfl⟩
  obtain ⟨W3, hW3⟩ : ∃ W3 : V → V → ℕ, ∀ p q, W3 p q =
      if (p = c ∧ q = n2) ∨ (p = n2 ∧ q = c) then W c n2 - 1 else W2 p q := ⟨_, fun _ _ => rfl⟩
  have hW4 : ∀ p q, Wr W c n1 n2 p q =
      if (p = n1 ∧ q = n2) ∨ (p = n2 ∧ q = n1) then W n1 n2 + 1 else W3 p q := by
    intro p q
    by_cases A : (p = n1 ∧ q = n2) ∨ (p = n2 ∧ q = n1)
    · rw [if_pos A]
      rcases A with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]; exact Wr_pq W h1 h2 h12
      · rw [e1, e2, Wr_qp W h1 h2 h12, hsym]
    rw [if_neg A, hW3]
    by_cases B : (p = c ∧ q = n2) ∨ (p = n2 ∧ q = c)
    · rw [if_pos B]
      rcases B with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]; exact Wr_cq W h1 h2 h12
      · rw [e1, e2, Wr_qc W h1 h2 h12, hsym]
    rw [if_neg B, hW2]
    by_cases C : (p = c ∧ q = n1) ∨ (p = n1 ∧ q = c)
    · rw [if_pos C]
      rcases C with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]; exact Wr_cp W h1 h2 h12
      · rw [e1, e2, Wr_pc W h1 h2 h12, hsym]
    rw [if_neg C, hW1]
    by_cases D : p = c ∧ q = c
    · rw [if_pos D, D.1, D.2]; exact Wr_cc W h1 h2
    · rw [if_neg D]
      exact Wr_other W D (fun h => C (Or.inl h)) (fun h => C (Or.inr h))
        (fun h => B (Or.inl h)) (fun h => B (Or.inr h))
        (fun h => A (Or.inl h)) (fun h => A (Or.inr h))
  have a1 : W1 c n1 = W c n1 := by rw [hW1, if_neg (fun h : c = c ∧ n1 = c => h1 h.2)]
  have a1' : W1 n1 c = W n1 c := by rw [hW1, if_neg (fun h : n1 = c ∧ c = c => h1 h.1)]
  have b1 : W2 c n1 = W c n1 - 1 := by rw [hW2, if_pos (Or.inl ⟨rfl, rfl⟩)]
  have b1' : W2 n1 c = W c n1 - 1 := by rw [hW2, if_pos (Or.inr ⟨rfl, rfl⟩)]
  have a2 : W1 c n2 = W c n2 := by rw [hW1, if_neg (fun h : c = c ∧ n2 = c => h2 h.2)]
  have a2' : W1 n2 c = W n2 c := by rw [hW1, if_neg (fun h : n2 = c ∧ c = c => h2 h.1)]
  have b2 : W2 c n2 = W c n2 := by
    rw [hW2, if_neg (fun h : (c = c ∧ n2 = n1) ∨ (c = n1 ∧ n2 = c) =>
      h.elim (fun hh => h12' hh.2) (fun hh => h2 hh.2)), a2]
  have b2' : W2 n2 c = W n2 c := by
    rw [hW2, if_neg (fun h : (n2 = c ∧ c = n1) ∨ (n2 = n1 ∧ c = c) =>
      h.elim (fun hh => h2 hh.1) (fun hh => h12' hh.1)), a2']
  have c2 : W3 c n2 = W c n2 - 1 := by rw [hW3, if_pos (Or.inl ⟨rfl, rfl⟩)]
  have c2' : W3 n2 c = W c n2 - 1 := by rw [hW3, if_pos (Or.inr ⟨rfl, rfl⟩)]
  have a3 : W1 n1 n2 = W n1 n2 := by rw [hW1, if_neg (fun h : n1 = c ∧ n2 = c => h1 h.1)]
  have a3' : W1 n2 n1 = W n2 n1 := by rw [hW1, if_neg (fun h : n2 = c ∧ n1 = c => h2 h.1)]
  have b3 : W2 n1 n2 = W n1 n2 := by
    rw [hW2, if_neg (fun h : (n1 = c ∧ n2 = n1) ∨ (n1 = n1 ∧ n2 = c) =>
      h.elim (fun hh => h1 hh.1) (fun hh => h2 hh.2)), a3]
  have b3' : W2 n2 n1 = W n2 n1 := by
    rw [hW2, if_neg (fun h : (n2 = c ∧ n1 = n1) ∨ (n2 = n1 ∧ n1 = c) =>
      h.elim (fun hh => h2 hh.1) (fun hh => h1 hh.2)), a3']
  have c3 : W3 n1 n2 = W n1 n2 := by
    rw [hW3, if_neg (fun h : (n1 = c ∧ n2 = n2) ∨ (n1 = n2 ∧ n2 = c) =>
      h.elim (fun hh => h1 hh.1) (fun hh => h2 hh.2)), b3]
  have c3' : W3 n2 n1 = W n2 n1 := by
    rw [hW3, if_neg (fun h : (n2 = c ∧ n1 = n2) ∨ (n2 = n2 ∧ n1 = c) =>
      h.elim (fun hh => h2 hh.1) (fun hh => h1 hh.2)), b3']
  have d3 : Wr W c n1 n2 n1 n2 = W n1 n2 + 1 := Wr_pq W h1 h2 h12
  have d3' : Wr W c n1 n2 n2 n1 = W n2 n1 + 1 := Wr_qp W h1 h2 h12
  have E1 := Psi_diag k W W1 c (fun p q hpq => by rw [hW1, if_neg hpq])
  rw [hW1 c c, if_pos ⟨rfl, rfl⟩] at E1
  have E2 := Psi_pair k W1 W2 c n1 h1'
    (fun p q hp hq => by rw [hW2, if_neg (fun h => h.elim hp hq)])
    (a1.trans ((hsym c n1).trans a1'.symm)) (b1.trans b1'.symm)
  rw [a1, b1] at E2
  have E3 := Psi_pair k W2 W3 c n2 h2'
    (fun p q hp hq => by rw [hW3, if_neg (fun h => h.elim hp hq)])
    (b2.trans ((hsym c n2).trans b2'.symm)) (c2.trans c2'.symm)
  rw [b2, c2] at E3
  have E4 := Psi_pair k W3 (Wr W c n1 n2) n1 n2 h12
    (fun p q hp hq => by rw [hW4, if_neg (fun h => h.elim hp hq)])
    (c3.trans ((hsym n1 n2).trans c3'.symm)) (by rw [d3, d3', hsym n1 n2])
  rw [c3, d3] at E4
  linear_combination
    (dg (k c) (W c c) * ec (k c) (k n1) (W c n1) * ec (k c) (k n2) (W c n2)) * E4
    + (ec (k n1) (k n2) (W n1 n2 + 1) * dg (k c) (W c c) * ec (k c) (k n1) (W c n1)) * E3
    + (ec (k n1) (k n2) (W n1 n2 + 1) * ec (k c) (k n2) (W c n2 - 1) * dg (k c) (W c c)) * E2
    + (ec (k n1) (k n2) (W n1 n2 + 1) * ec (k c) (k n2) (W c n2 - 1)
        * ec (k c) (k n1) (W c n1 - 1)) * E1

theorem Psi_Wr_eq [Fintype V] [LinearOrder V] (k : V → ℕ) (W : V → V → ℕ)
    (hsym : ∀ a b, W a b = W b a) (c n : V) (hn : n ≠ c) :
    Psi k (Wr W c n n) * (dg (k c) (W c c) * ec (k c) (k n) (W c n) * dg (k n) (W n n))
      = Psi k W * (dg (k c) (W c c + 2) * ec (k c) (k n) (W c n - 2)
        * dg (k n) (W n n + 2)) := by
  have hn' : c ≠ n := Ne.symm hn
  obtain ⟨W1, hW1⟩ : ∃ W1 : V → V → ℕ, ∀ p q, W1 p q =
      if p = c ∧ q = c then W c c + 2 else W p q := ⟨_, fun _ _ => rfl⟩
  obtain ⟨W2, hW2⟩ : ∃ W2 : V → V → ℕ, ∀ p q, W2 p q =
      if (p = c ∧ q = n) ∨ (p = n ∧ q = c) then W c n - 2 else W1 p q := ⟨_, fun _ _ => rfl⟩
  have hW3 : ∀ p q, Wr W c n n p q = if p = n ∧ q = n then W n n + 2 else W2 p q := by
    intro p q
    by_cases A : p = n ∧ q = n
    · rw [if_pos A, A.1, A.2]; exact Wr2_nn W hn
    rw [if_neg A, hW2]
    by_cases B : (p = c ∧ q = n) ∨ (p = n ∧ q = c)
    · rw [if_pos B]
      rcases B with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]; exact Wr2_cn W hn
      · rw [e1, e2, Wr2_nc W hn, hsym]
    rw [if_neg B, hW1]
    by_cases D : p = c ∧ q = c
    · rw [if_pos D, D.1, D.2]; exact Wr2_cc W hn
    · rw [if_neg D]
      exact Wr2_other W D (fun h => B (Or.inl h)) (fun h => B (Or.inr h)) A
  have a1 : W1 c n = W c n := by rw [hW1, if_neg (fun h : c = c ∧ n = c => hn h.2)]
  have a1' : W1 n c = W n c := by rw [hW1, if_neg (fun h : n = c ∧ c = c => hn h.1)]
  have b1 : W2 c n = W c n - 2 := by rw [hW2, if_pos (Or.inl ⟨rfl, rfl⟩)]
  have b1' : W2 n c = W c n - 2 := by rw [hW2, if_pos (Or.inr ⟨rfl, rfl⟩)]
  have a2 : W1 n n = W n n := by rw [hW1, if_neg (fun h : n = c ∧ n = c => hn h.1)]
  have b2 : W2 n n = W n n := by
    rw [hW2, if_neg (fun h : (n = c ∧ n = n) ∨ (n = n ∧ n = c) =>
      h.elim (fun hh => hn hh.1) (fun hh => hn hh.2)), a2]
  have E1 := Psi_diag k W W1 c (fun p q hpq => by rw [hW1, if_neg hpq])
  rw [hW1 c c, if_pos ⟨rfl, rfl⟩] at E1
  have E2 := Psi_pair k W1 W2 c n hn'
    (fun p q hp hq => by rw [hW2, if_neg (fun h => h.elim hp hq)])
    (a1.trans ((hsym c n).trans a1'.symm)) (b1.trans b1'.symm)
  rw [a1, b1] at E2
  have E3 := Psi_diag k W2 (Wr W c n n) n (fun p q hpq => by rw [hW3, if_neg hpq])
  rw [b2, Wr2_nn W hn] at E3
  linear_combination
    (dg (k c) (W c c) * ec (k c) (k n) (W c n)) * E3
    + (dg (k n) (W n n + 2) * dg (k c) (W c c)) * E2
    + (dg (k n) (W n n + 2) * ec (k c) (k n) (W c n - 2)) * E1

end OMAEO

namespace OMAEO

open Finset

variable {V H : Type}

/-! ### values of the weights -/

theorem dg_40 : dg 4 0 = cs ^ 2 := by simp [dg]

theorem dg_42 : dg 4 2 = 2 * cs := by simp [dg]

theorem dg_44 : dg 4 4 = 4 := by simp [dg]

theorem dg_20 : dg 2 0 = cr ^ 2 := by simp [dg]

theorem dg_22 : dg 2 2 = 2 := by simp [dg]

theorem ec_0 (k1 k2 : ℕ) : ec k1 k2 0 = 1 := by simp [ec]

theorem ec_1 (k1 k2 : ℕ) : ec k1 k2 1 = 1 := by simp [ec]

theorem ec_2 : ec 4 4 2 = 8 / 7 := by simp [ec]

theorem ec_3 : ec 4 4 3 = 11 / 8 := by simp [ec]

theorem ec_4 : ec 4 4 4 = 17 / 10 := by simp [ec]

theorem cr_sq_lo : (5 / 4 : ℝ) < cr ^ 2 := by nlinarith [cr_lo]

theorem cs_sq_lo : (188 / 100 : ℝ) < cs ^ 2 := by nlinarith [cs_lo]

theorem ec44_val (w : ℕ) : ec 4 4 w =
    if w ≤ 1 then 1 else if w = 2 then 8 / 7 else if w = 3 then 11 / 8 else 17 / 10 := by
  simp [ec]

theorem ecn_val {k1 k2 : ℕ} (h : ¬ (k1 = 4 ∧ k2 = 4)) (w : ℕ) :
    ec k1 k2 w = if w ≤ 1 then 1 else cr ^ 2 := by
  simp [ec, h]

theorem ec_step (k1 k2 w : ℕ) : ec k1 k2 (w + 1) ≤ cr ^ 2 * ec k1 k2 w := by
  have h := cr_sq_lo
  by_cases h44 : k1 = 4 ∧ k2 = 4
  · rw [h44.1, h44.2, ec44_val, ec44_val]
    split_ifs <;> first | linarith | (exfalso; omega)
  · rw [ecn_val h44, ecn_val h44]
    split_ifs <;> first | linarith | nlinarith

theorem ec_pred (k1 k2 w : ℕ) : ec k1 k2 (w - 1) ≤ ec k1 k2 w := by
  have h := cr_sq_lo
  by_cases h44 : k1 = 4 ∧ k2 = 4
  · rw [h44.1, h44.2, ec44_val, ec44_val]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · rw [ecn_val h44, ecn_val h44]
    split_ifs <;> first | linarith | (exfalso; omega)

/-! ### rows of the multiplicity matrix -/

theorem row2 [Fintype V] [DecidableEq V] [Fintype H] (cell : H → V) (m : Mat H) {x y z : V}
    (hyz : y ≠ z) : Wof cell m x y + Wof cell m x z ≤ sz cell x := by
  have := Finset.sum_le_sum_of_subset (f := fun b => Wof cell m x b) (Finset.subset_univ {y, z})
  rw [Finset.sum_pair hyz, Wof_row] at this
  exact this

theorem live4 [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] (cell : H → V) (m : Mat H)
    (hsz : ∀ v, sz cell v = 0 ∨ sz cell v = 2 ∨ sz cell v = 4)
    (hC2 : ∀ c, sz cell c = 2 → Wof cell m c c ≠ 0)
    (hC4 : ∀ c, sz cell c = 4 → Wof cell m c c ≠ 2)
    {x y : V} (hxy : x ≠ y) (hw : 1 ≤ Wof cell m x y) :
    sz cell x = 4 ∧ Wof cell m x x = 0 := by
  have hr := row2 cell m (x := x) hxy
  obtain ⟨j, hj⟩ := Wof_self_even cell m x
  rcases hsz x with h0 | h2 | h4
  · omega
  · have := hC2 x h2
    omega
  · have := hC4 x h4
    exact ⟨h4, by omega⟩

/-! ### more values of `Wr` -/

theorem Wr_row [DecidableEq V] (W : V → V → ℕ) {c p q y : V} (hy : y ≠ c) (hyp : y ≠ p)
    (hyq : y ≠ q) : Wr W c p q c y = W c y := by
  have hy' := hy.symm
  have hyp' := hyp.symm
  have hyq' := hyq.symm
  simp [Wr, dl, *]

theorem Wr_far [DecidableEq V] (W : V → V → ℕ) {c p q x y : V} (hx : x ≠ c) (hy : y ≠ c)
    (hxp : x ≠ p) (hxq : x ≠ q) : Wr W c p q x y = W x y := by
  have hx' := hx.symm
  have hy' := hy.symm
  have hxp' := hxp.symm
  have hxq' := hxq.symm
  simp [Wr, dl, *]

theorem Wr_px [DecidableEq V] (W : V → V → ℕ) {c p q y : V} (hp : p ≠ c) (hy : y ≠ c)
    (hyq : y ≠ q) (hpq : p ≠ q) : Wr W c p q p y = W p y := by
  have hp' := hp.symm
  have hy' := hy.symm
  have hyq' := hyq.symm
  have hpq' := hpq.symm
  simp [Wr, dl, *]

theorem Wr_pp [DecidableEq V] (W : V → V → ℕ) {c p q : V} (hp : p ≠ c) (hpq : p ≠ q) :
    Wr W c p q p p = W p p := by
  have hp' := hp.symm
  have hpq' := hpq.symm
  simp [Wr, dl, *]

theorem Wr2_ny [DecidableEq V] (W : V → V → ℕ) {c n y : V} (hn : n ≠ c) (hy : y ≠ c)
    (hyn : y ≠ n) : Wr W c n n n y = W n y := by
  have hn' := hn.symm
  have hy' := hy.symm
  have hyn' := hyn.symm
  simp [Wr, dl, *]

theorem Wr_off [DecidableEq V] (W : V → V → ℕ) {c p q x y : V} (hx : x ≠ c) (hy : y ≠ c) :
    Wr W c p q x y = W x y + dl p q x y + dl q p x y := by
  unfold Wr
  rw [dl_neg (p := c) (q := c) (fun h => hx h.1), dl_neg (p := c) (q := p) (fun h => hx h.1),
    dl_neg (p := c) (q := q) (fun h => hx h.1), dl_neg (p := p) (q := c) (fun h => hy h.2),
    dl_neg (p := q) (q := c) (fun h => hy h.2)]
  omega

/-! ### one re-matching step at a cell of size four or two -/

theorem step4_ne [Fintype V] [LinearOrder V] (k : V → ℕ) (W : V → V → ℕ)
    (hsym : ∀ a b, W a b = W b a) {c p q : V} (hp : p ≠ c) (hq : q ≠ c) (hpq : p ≠ q)
    (kc : k c = 4) (hcc : W c c = 0 ∨ W c c = 2) :
    Psi k (Wr W c p q) * (cs * (ec 4 (k p) (W c p) * ec 4 (k q) (W c q)
        * ec (k p) (k q) (W p q)))
      = Psi k W * (2 * (ec 4 (k p) (W c p - 1) * ec 4 (k q) (W c q - 1)
        * ec (k p) (k q) (W p q + 1))) := by
  have E := Psi_Wr_ne k W hsym c p q hp hq hpq
  rw [kc] at E
  rcases hcc with h | h
  · rw [h, show (0 + 2 : ℕ) = 2 from rfl, dg_40, dg_42] at E
    apply mul_left_cancel₀ (ne_of_gt cs_pos)
    linear_combination E
  · rw [h, show (2 + 2 : ℕ) = 4 from rfl, dg_42, dg_44] at E
    apply mul_left_cancel₀ (two_ne_zero' ℝ)
    linear_combination E

theorem step4_eq [Fintype V] [LinearOrder V] (k : V → ℕ) (W : V → V → ℕ)
    (hsym : ∀ a b, W a b = W b a) {c n : V} (hn : n ≠ c)
    (kc : k c = 4) (hcc : W c c = 0 ∨ W c c = 2) :
    Psi k (Wr W c n n) * (cs * (ec 4 (k n) (W c n) * dg (k n) (W n n)))
      = Psi k W * (2 * (ec 4 (k n) (W c n - 2) * dg (k n) (W n n + 2))) := by
  have E := Psi_Wr_eq k W hsym c n hn
  rw [kc] at E
  rcases hcc with h | h
  · rw [h, show (0 + 2 : ℕ) = 2 from rfl, dg_40, dg_42] at E
    apply mul_left_cancel₀ (ne_of_gt cs_pos)
    linear_combination E
  · rw [h, show (2 + 2 : ℕ) = 4 from rfl, dg_42, dg_44] at E
    apply mul_left_cancel₀ (two_ne_zero' ℝ)
    linear_combination E

theorem step2_ne [Fintype V] [LinearOrder V] (k : V → ℕ) (W : V → V → ℕ)
    (hsym : ∀ a b, W a b = W b a) {c p q : V} (hp : p ≠ c) (hq : q ≠ c) (hpq : p ≠ q)
    (kc : k c = 2) (hcc : W c c = 0) :
    Psi k (Wr W c p q) * (cr ^ 2 * (ec 2 (k p) (W c p) * ec 2 (k q) (W c q)
        * ec (k p) (k q) (W p q)))
      = Psi k W * (2 * (ec 2 (k p) (W c p - 1) * ec 2 (k q) (W c q - 1)
        * ec (k p) (k q) (W p q + 1))) := by
  have E := Psi_Wr_ne k W hsym c p q hp hq hpq
  rw [kc, hcc, show (0 + 2 : ℕ) = 2 from rfl, dg_20, dg_22] at E
  linear_combination E

theorem step2_eq [Fintype V] [LinearOrder V] (k : V → ℕ) (W : V → V → ℕ)
    (hsym : ∀ a b, W a b = W b a) {c n : V} (hn : n ≠ c)
    (kc : k c = 2) (hcc : W c c = 0) :
    Psi k (Wr W c n n) * (cr ^ 2 * (ec 2 (k n) (W c n) * dg (k n) (W n n)))
      = Psi k W * (2 * (ec 2 (k n) (W c n - 2) * dg (k n) (W n n + 2))) := by
  have E := Psi_Wr_eq k W hsym c n hn
  rw [kc, hcc, show (0 + 2 : ℕ) = 2 from rfl, dg_20, dg_22] at E
  linear_combination E

/-! ### potential of the children of a split -/

/-- children `(p q | r t)` at a cell with four distinct single neighbours -/
theorem ch_simple [Fintype V] [LinearOrder V] (k : V → ℕ) (W : V → V → ℕ)
    (hsym : ∀ a b, W a b = W b a) {v p q r t : V}
    (hp : p ≠ v) (hq : q ≠ v) (hr : r ≠ v) (ht : t ≠ v) (hpq : p ≠ q) (hpr : p ≠ r)
    (hpt : p ≠ t) (hqr : q ≠ r) (hqt : q ≠ t) (hrt : r ≠ t)
    (kv : k v = 4) (kp : k p = 4) (kq : k q = 4) (kr : k r = 4) (kt : k t = 4)
    (hvv : W v v = 0) (hvp : W v p = 1) (hvq : W v q = 1) (hvr : W v r = 1) (hvt : W v t = 1) :
    Psi k (Wr (Wr W v p q) v r t) * (cs ^ 2 * (ec 4 4 (W p q) * ec 4 4 (W r t)))
      = Psi k W * (4 * (ec 4 4 (W p q + 1) * ec 4 4 (W r t + 1))) := by
  have E1 := step4_ne k W hsym hp hq hpq kv (Or.inl hvv)
  rw [kp, kq, hvp, hvq, show (1 - 1 : ℕ) = 0 from rfl, ec_1, ec_0] at E1
  have E2 := step4_ne k (Wr W v p q) (Wr_symm W hsym v p q) hr ht hrt kv
    (Or.inr (by rw [Wr_cc W hp hq, hvv]))
  rw [kr, kt, Wr_row W hr (Ne.symm hpr) (Ne.symm hqr), Wr_row W ht (Ne.symm hpt) (Ne.symm hqt),
    Wr_far W hr ht (Ne.symm hpr) (Ne.symm hqr), hvr, hvt, show (1 - 1 : ℕ) = 0 from rfl,
    ec_1, ec_0] at E2
  linear_combination (cs * ec 4 4 (W p q)) * E2 + (2 * ec 4 4 (W r t + 1)) * E1

/-- child `(v v | a b)` at a cell `u` with a double edge to `v` and single edges to `a`, `b` -/
theorem ch_vv_ab [Fintype V] [LinearOrder V] (k : V → ℕ) (W : V → V → ℕ)
    (hsym : ∀ a b, W a b = W b a) {u v a b : V}
    (hv : v ≠ u) (ha : a ≠ u) (hb : b ≠ u) (hav : a ≠ v) (hbv : b ≠ v) (hab : a ≠ b)
    (ku : k u = 4) (kv : k v = 4) (ka : k a = 4) (kb : k b = 4)
    (huu : W u u = 0) (huv : W u v = 2) (hua : W u a = 1) (hub : W u b = 1) (hvv : W v v = 0) :
    Psi k (Wr (Wr W u v v) u a b) * (cs ^ 3 * (8 / 7 * ec 4 4 (W a b)))
      = Psi k W * (8 * ec 4 4 (W a b + 1)) := by
  have E1 := step4_eq k W hsym hv ku (Or.inl huu)
  rw [kv, huv, hvv, show (2 - 2 : ℕ) = 0 from rfl, show (0 + 2 : ℕ) = 2 from rfl, ec_2, ec_0,
    dg_40, dg_42] at E1
  have E2 := step4_ne k (Wr W u v v) (Wr_symm W hsym u v v) ha hb hab ku
    (Or.inr (by rw [Wr2_cc W hv, huu]))
  rw [ka, kb, Wr_row W ha hav hav, Wr_row W hb hbv hbv, Wr_far W ha hb hav hav, hua, hub,
    show (1 - 1 : ℕ) = 0 from rfl, ec_1, ec_0] at E2
  apply mul_left_cancel₀ (ne_of_gt cs_pos)
  linear_combination (cs * (8 / 7 * cs ^ 2)) * E2 + (2 * ec 4 4 (W a b + 1)) * E1

/-- child `(v a | v b)` at a cell `u` with a double edge to `v` and single edges to `a`, `b` -/
theorem ch_va_vb [Fintype V] [LinearOrder V] (k : V → ℕ) (W : V → V → ℕ)
    (hsym : ∀ a b, W a b = W b a) {u v a b : V}
    (hv : v ≠ u) (ha : a ≠ u) (hb : b ≠ u) (hav : a ≠ v) (hbv : b ≠ v) (hab : a ≠ b)
    (ku : k u = 4) (kv : k v = 4) (ka : k a = 4) (kb : k b = 4)
    (huu : W u u = 0) (huv : W u v = 2) (hua : W u a = 1) (hub : W u b = 1) :
    Psi k (Wr (Wr W u v a) u v b) * (cs ^ 2 * (8 / 7 * (ec 4 4 (W v a) * ec 4 4 (W v b))))
      = Psi k W * (4 * (ec 4 4 (W v a + 1) * ec 4 4 (W v b + 1))) := by
  have E1 := step4_ne k W hsym hv ha (Ne.symm hav) ku (Or.inl huu)
  rw [kv, ka, huv, hua, show (2 - 1 : ℕ) = 1 from rfl, show (1 - 1 : ℕ) = 0 from rfl, ec_2,
    ec_1, ec_0] at E1
  have E2 := step4_ne k (Wr W u v a) (Wr_symm W hsym u v a) hv hb (Ne.symm hbv) ku
    (Or.inr (by rw [Wr_cc W hv ha, huu]))
  rw [kv, kb, Wr_cp W hv ha (Ne.symm hav), Wr_row W hb hbv (Ne.symm hab),
    Wr_px W hv hb (Ne.symm hab) (Ne.symm hav), huv, hub, show (2 - 1 : ℕ) = 1 from rfl,
    show (1 - 1 : ℕ) = 0 from rfl, ec_1, ec_0] at E2
  linear_combination (cs * (8 / 7 * ec 4 4 (W v a))) * E2 + (2 * ec 4 4 (W v b + 1)) * E1

/-- child `(v v | a a)` at a cell `u` with double edges to `v` and to `a` -/
theorem ch_vv_aa [Fintype V] [LinearOrder V] (k : V → ℕ) (W : V → V → ℕ)
    (hsym : ∀ a b, W a b = W b a) {u v a : V}
    (hv : v ≠ u) (ha : a ≠ u) (hav : a ≠ v)
    (ku : k u = 4) (kv : k v = 4) (ka : k a = 4)
    (huu : W u u = 0) (huv : W u v = 2) (hua : W u a = 2) (hvv : W v v = 0) (haa : W a a = 0) :
    Psi k (Wr (Wr W u v v) u a a) * (cs ^ 4 * (64 / 49)) = Psi k W * 16 := by
  have E1 := step4_eq k W hsym hv ku (Or.inl huu)
  rw [kv, huv, hvv, show (2 - 2 : ℕ) = 0 from rfl, show (0 + 2 : ℕ) = 2 from rfl, ec_2, ec_0,
    dg_40, dg_42] at E1
  have E2 := step4_eq k (Wr W u v v) (Wr_symm W hsym u v v) ha ku
    (Or.inr (by rw [Wr2_cc W hv, huu]))
  rw [ka, Wr_row W ha hav hav, Wr_far W ha ha hav hav, hua, haa, show (2 - 2 : ℕ) = 0 from rfl,
    show (0 + 2 : ℕ) = 2 from rfl, ec_2, ec_0, dg_40, dg_42] at E2
  apply mul_left_cancel₀ (ne_of_gt (pow_pos cs_pos 2))
  linear_combination (cs * (8 / 7 * cs ^ 2)) * E2 + (2 * (1 * (2 * cs))) * E1

/-- child `(v a | v a)` at a cell `u` with double edges to `v` and to `a` -/
theorem ch_va_va [Fintype V] [LinearOrder V] (k : V → ℕ) (W : V → V → ℕ)
    (hsym : ∀ a b, W a b = W b a) {u v a : V}
    (hv : v ≠ u) (ha : a ≠ u) (hav : a ≠ v)
    (ku : k u = 4) (kv : k v = 4) (ka : k a = 4)
    (huu : W u u = 0) (huv : W u v = 2) (hua : W u a = 2) :
    Psi k (Wr (Wr W u v a) u v a) * (cs ^ 2 * (64 / 49 * ec 4 4 (W v a)))
      = Psi k W * (4 * ec 4 4 (W v a + 2)) := by
  have E1 := step4_ne k W hsym hv ha (Ne.symm hav) ku (Or.inl huu)
  rw [kv, ka, huv, hua, show (2 - 1 : ℕ) = 1 from rfl, ec_2, ec_1] at E1
  have E2 := step4_ne k (Wr W u v a) (Wr_symm W hsym u v a) hv ha (Ne.symm hav) ku
    (Or.inr (by rw [Wr_cc W hv ha, huu]))
  rw [kv, ka, Wr_cp W hv ha (Ne.symm hav), Wr_cq W hv ha (Ne.symm hav),
    Wr_pq W hv ha (Ne.symm hav), huv, hua, show (2 - 1 : ℕ) = 1 from rfl,
    show (1 - 1 : ℕ) = 0 from rfl, ec_1, ec_0] at E2
  apply mul_left_cancel₀ (ne_of_gt (ec_pos 4 4 (W v a + 1)))
  linear_combination (cs * (8 / 7 * (8 / 7) * ec 4 4 (W v a))) * E2
    + (2 * ec 4 4 (W v a + 1 + 1)) * E1

/-- child `(b b | b c)` at a cell `a` with a triple edge to `b` and a single edge to `c` -/
theorem ch_bb_bc [Fintype V] [LinearOrder V] (k : V → ℕ) (W : V → V → ℕ)
    (hsym : ∀ a b, W a b = W b a) {a b c : V}
    (hb : b ≠ a) (hc : c ≠ a) (hcb : c ≠ b)
    (ka : k a = 4) (kb : k b = 4) (kc : k c = 4)
    (haa : W a a = 0) (hab : W a b = 3) (hac : W a c = 1) (hbb : W b b = 0) :
    Psi k (Wr (Wr W a b b) a b c) * (cs ^ 3 * (11 / 8 * ec 4 4 (W b c)))
      = Psi k W * (8 * ec 4 4 (W b c + 1)) := by
  have E1 := step4_eq k W hsym hb ka (Or.inl haa)
  rw [kb, hab, hbb, show (3 - 2 : ℕ) = 1 from rfl, show (0 + 2 : ℕ) = 2 from rfl, ec_3, ec_1,
    dg_40, dg_42] at E1
  have E2 := step4_ne k (Wr W a b b) (Wr_symm W hsym a b b) hb hc (Ne.symm hcb) ka
    (Or.inr (by rw [Wr2_cc W hb, haa]))
  rw [kb, kc, Wr2_cn W hb, Wr_row W hc hcb hcb, Wr2_ny W hb hc hcb, hab, hac,
    show (3 - 2 : ℕ) = 1 from rfl, show (1 - 1 : ℕ) = 0 from rfl, ec_1, ec_0] at E2
  apply mul_left_cancel₀ (ne_of_gt cs_pos)
  linear_combination (cs * (11 / 8 * cs ^ 2)) * E2 + (2 * ec 4 4 (W b c + 1)) * E1

/-- child `(b c | b b)` at a cell `a` with a triple edge to `b` and a single edge to `c` -/
theorem ch_bc_bb [Fintype V] [LinearOrder V] (k : V → ℕ) (W : V → V → ℕ)
    (hsym : ∀ a b, W a b = W b a) {a b c : V}
    (hb : b ≠ a) (hc : c ≠ a) (hcb : c ≠ b)
    (ka : k a = 4) (kb : k b = 4) (kc : k c = 4)
    (haa : W a a = 0) (hab : W a b = 3) (hac : W a c = 1) (hbb : W b b = 0) :
    Psi k (Wr (Wr W a b c) a b b) * (cs ^ 3 * (11 / 8 * ec 4 4 (W b c)))
      = Psi k W * (8 * ec 4 4 (W b c + 1)) := by
  have E1 := step4_ne k W hsym hb hc (Ne.symm hcb) ka (Or.inl haa)
  rw [kb, kc, hab, hac, show (3 - 1 : ℕ) = 2 from rfl, show (1 - 1 : ℕ) = 0 from rfl, ec_3,
    ec_2, ec_1, ec_0] at E1
  have E2 := step4_eq k (Wr W a b c) (Wr_symm W hsym a b c) hb ka
    (Or.inr (by rw [Wr_cc W hb hc, haa]))
  rw [kb, Wr_cp W hb hc (Ne.symm hcb), Wr_pp W hb (Ne.symm hcb), hab, hbb,
    show (3 - 1 - 2 : ℕ) = 0 from rfl, show (3 - 1 : ℕ) = 2 from rfl,
    show (0 + 2 : ℕ) = 2 from rfl, ec_2, ec_0, dg_40, dg_42] at E2
  apply mul_left_cancel₀ (show (8 / 7 : ℝ) ≠ 0 by norm_num)
  linear_combination (11 / 8 * ec 4 4 (W b c)) * E2 + 4 * E1

/-- child `(b b | b b)` at a cell `a` with a quadruple edge to `b` -/
theorem ch_bb_bb [Fintype V] [LinearOrder V] (k : V → ℕ) (W : V → V → ℕ)
    (hsym : ∀ a b, W a b = W b a) {a b : V} (hb : b ≠ a)
    (ka : k a = 4) (kb : k b = 4)
    (haa : W a a = 0) (hab : W a b = 4) (hbb : W b b = 0) :
    Psi k (Wr (Wr W a b b) a b b) * (cs ^ 4 * (17 / 10)) = Psi k W * 16 := by
  have E1 := step4_eq k W hsym hb ka (Or.inl haa)
  rw [kb, hab, hbb, show (4 - 2 : ℕ) = 2 from rfl, show (0 + 2 : ℕ) = 2 from rfl, ec_4, ec_2,
    dg_40, dg_42] at E1
  have E2 := step4_eq k (Wr W a b b) (Wr_symm W hsym a b b) hb ka
    (Or.inr (by rw [Wr2_cc W hb, haa]))
  rw [kb, Wr2_cn W hb, Wr2_nn W hb, hab, hbb, show (4 - 2 - 2 : ℕ) = 0 from rfl,
    show (4 - 2 : ℕ) = 2 from rfl, show (0 + 2 + 2 : ℕ) = 4 from rfl,
    show (0 + 2 : ℕ) = 2 from rfl, ec_2, ec_0, dg_42, dg_44] at E2
  apply mul_left_cancel₀ (show (2 / 7 * cs : ℝ) ≠ 0 from
    mul_ne_zero (by norm_num) (ne_of_gt cs_pos))
  linear_combination (17 / 80 * cs ^ 3) * E2 + E1

end OMAEO

namespace OMAEO

open Finset

variable {V H : Type}

/-! ### real arithmetic helpers -/

theorem fin_strand {e e' P P' A B : ℝ} (h2 : e' = 2 * e) (hle : e' ≤ P') (hE : P' * A = P * B)
    (hA : 0 < A) (hP : 0 < P) (hBA : B ≤ 2 * A) : e ≤ P := by
  have h1 : e' * A ≤ P * B := by
    rw [← hE]
    exact mul_le_mul_of_nonneg_right hle hA.le
  have h3 : P * B ≤ P * (2 * A) := mul_le_mul_of_nonneg_left hBA hP.le
  have h4 : e * (2 * A) ≤ P * (2 * A) := by
    rw [h2] at h1
    linarith
  exact le_of_mul_le_mul_right h4 (by positivity)

theorem chain {e P2 P A B C D : ℝ} (h : e * C ≤ P2 * D) (hE : P2 * A = P * B) (hA : 0 ≤ A) :
    e * (C * A) ≤ P * (B * D) := by
  calc e * (C * A) = (e * C) * A := by ring
    _ ≤ (P2 * D) * A := mul_le_mul_of_nonneg_right h hA
    _ = (P2 * A) * D := by ring
    _ = P * (B * D) := by rw [hE]; ring

theorem num1 : 2 ≤ cr ^ 2 * cr ^ 2 * cs := by
  have h1 := cr_sq_lo
  have h2 := cs_lo
  have a : (25 / 16 : ℝ) ≤ cr ^ 2 * cr ^ 2 := by nlinarith
  nlinarith

theorem num3 : cr ^ 2 ≤ cs := by
  have h1 := cr_hi
  have h2 := cs_lo
  have h3 := cr_pos
  nlinarith

/-! ### more values of the pair weight -/

theorem ec_n2 {k1 k2 : ℕ} (h : ¬ (k1 = 4 ∧ k2 = 4)) : ec k1 k2 2 = cr ^ 2 := by
  simp [ec, h]

theorem ec44_le1 {w : ℕ} (h : w ≤ 1) : ec 4 4 w = 1 := by
  rw [ec44_val, if_pos h]

theorem ec44_succ_le {w : ℕ} (h : w ≤ 1) : ec 4 4 (w + 1) ≤ 8 / 7 := by
  obtain rfl | rfl : w = 0 ∨ w = 1 := by omega
  · norm_num [ec44_val]
  · norm_num [ec44_val]

theorem ec44_succ2_le {w : ℕ} (h : w ≤ 1) : ec 4 4 (w + 2) ≤ 11 / 8 := by
  obtain rfl | rfl : w = 0 ∨ w = 1 := by omega
  · norm_num [ec44_val]
  · norm_num [ec44_val]

theorem ec44_ratio2 {w : ℕ} (h : w ≤ 2) : ec 4 4 (w + 1) ≤ 77 / 64 * ec 4 4 w := by
  obtain rfl | rfl | rfl : w = 0 ∨ w = 1 ∨ w = 2 := by omega
  · norm_num [ec44_val]
  · norm_num [ec44_val]
  · norm_num [ec44_val]

theorem ec44_ratio1 {w : ℕ} (h : w ≤ 1) : ec 4 4 (w + 1) ≤ 8 / 7 * ec 4 4 w := by
  obtain rfl | rfl : w = 0 ∨ w = 1 := by omega
  · norm_num [ec44_val]
  · norm_num [ec44_val]

/-! ### rows -/

theorem exists_more [Fintype V] [DecidableEq V] [Fintype H] (cell : H → V) (m : Mat H) (x : V)
    (S : Finset V) (h : ∑ b ∈ S, Wof cell m x b < sz cell x) :
    ∃ c, c ∉ S ∧ 1 ≤ Wof cell m x c := by
  by_contra hne
  have h0 : ∀ c ∈ (univ : Finset V), c ∉ S → Wof cell m x c = 0 := by
    intro c _ hc
    by_contra hc0
    exact hne ⟨c, hc, Nat.one_le_iff_ne_zero.mpr hc0⟩
  have := Finset.sum_subset (Finset.subset_univ S) h0
  rw [Wof_row] at this
  omega

theorem enum4 [Fintype V] [DecidableEq V] [Fintype H] (cell : H → V) (m : Mat H) (u : V)
    (hsz4 : sz cell u = 4) (n1 n2 n3 n4 : V)
    (hle : ∀ c, (if n1 = c then 1 else 0) + (if n2 = c then 1 else 0)
      + (if n3 = c then 1 else 0) + (if n4 = c then 1 else 0) ≤ Wof cell m u c) :
    ∀ c, Wof cell m u c = (if n1 = c then 1 else 0) + (if n2 = c then 1 else 0)
      + (if n3 = c then 1 else 0) + (if n4 = c then 1 else 0) := by
  have hsum : ∑ c : V, ((if n1 = c then 1 else 0) + (if n2 = c then 1 else 0)
      + (if n3 = c then 1 else 0) + (if n4 = c then 1 else 0)) = 4 := by
    simp [Finset.sum_add_distrib]
  have key := (Finset.sum_eq_sum_iff_of_le (fun c _ => hle c)).mp (by
    rw [hsum, Wof_row, hsz4])
  intro c
  exact (key c (Finset.mem_univ c)).symm

theorem two_nbrs [Fintype V] [DecidableEq V] (f : V → ℕ) (hf : ∑ b, f b = 2) :
    ∃ n1 n2, (n1 ≠ n2 ∧ f n1 = 1 ∧ f n2 = 1) ∨ (n1 = n2 ∧ f n1 = 2) := by
  obtain ⟨n1, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := univ) (f := f)
    (by rw [hf]; norm_num)
  have hs := Finset.add_sum_erase univ f (Finset.mem_univ n1)
  rw [hf] at hs
  by_cases h2 : f n1 = 2
  · exact ⟨n1, n1, Or.inr ⟨rfl, h2⟩⟩
  · have hrest : ∑ b ∈ univ.erase n1, f b ≠ 0 := by omega
    obtain ⟨n2, hn2, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrest
    have hle := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hn2
    exact ⟨n1, n2, Or.inl ⟨(Finset.ne_of_mem_erase hn2).symm, by omega, by omega⟩⟩

/-! ### rule: removing a strand -/

theorem rule_strand [Fintype V] [LinearOrder V] [Fintype H] [DecidableEq H] (cell : H → V)
    (hsz : ∀ v, sz cell v = 0 ∨ sz cell v = 2 ∨ sz cell v = 4) (N : ℕ)
    (IH : ∀ m' : Mat H, nsm cell m' < N → (eo cell m' : ℝ) ≤ Psi (sz cell) (Wof cell m'))
    (m : Mat H) (hN : nsm cell m ≤ N) (c : V)
    (hc : (sz cell c = 2 ∧ Wof cell m c c = 0) ∨ (sz cell c = 4 ∧ Wof cell m c c = 2)) :
    (eo cell m : ℝ) ≤ Psi (sz cell) (Wof cell m) := by
  have hrow := Wof_row cell m c
  have hsplit := Finset.add_sum_erase univ (fun b => Wof cell m c b) (Finset.mem_univ c)
  have hf : ∑ b, (if b = c then 0 else Wof cell m c b) = 2 := by
    have h1 : ∑ b, (if b = c then 0 else Wof cell m c b)
        = ∑ b ∈ univ.erase c, Wof cell m c b := by
      rw [← Finset.sum_erase univ (a := c) (f := fun b => if b = c then 0 else Wof cell m c b)
        (by simp)]
      apply Finset.sum_congr rfl
      intro b hb
      rw [if_neg (Finset.ne_of_mem_erase hb)]
    rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
  have key : ∀ n, (if n = c then 0 else Wof cell m c n) ≠ 0 →
      n ≠ c ∧ (if n = c then 0 else Wof cell m c n) = Wof cell m c n := by
    intro n h
    by_cases e : n = c
    · rw [if_pos e] at h
      exact absurd rfl h
    · exact ⟨e, by rw [if_neg e]⟩
  have hP := Psi_pos (sz cell) (Wof cell m)
  have hcs := cs_pos
  have hcr := cr_pos
  obtain ⟨n1, n2, ⟨h12, f1, f2⟩ | ⟨h12, f1⟩⟩ := two_nbrs _ hf
  · obtain ⟨hn1, e1⟩ := key n1 (by omega)
    obtain ⟨hn2, e2⟩ := key n2 (by omega)
    have w1 : Wof cell m c n1 = 1 := by omega
    have w2 : Wof cell m c n2 = 1 := by omega
    obtain ⟨m', he, hn, hw⟩ := strand cell m c n1 n2 hc hn1 hn2 (by omega) (by omega)
      (fun e => absurd e h12)
    have hW' : Wof cell m' = Wr (Wof cell m) c n1 n2 := funext fun a => funext fun b => hw a b
    have hIH := IH m' (lt_of_lt_of_le hn hN)
    rw [hW'] at hIH
    have heR : (eo cell m' : ℝ) = 2 * eo cell m := by exact_mod_cast he
    have hst := ec_step (sz cell n1) (sz cell n2) (Wof cell m n1 n2)
    have hep := ec_pos (sz cell n1) (sz cell n2) (Wof cell m n1 n2)
    rcases hc with ⟨hk, hcc⟩ | ⟨hk, hcc⟩
    · have E := step2_ne (sz cell) (Wof cell m) (Wof_symm cell m) hn1 hn2 h12 hk hcc
      simp only [w1, w2, ec_1, ec_0, Nat.sub_self, one_mul] at E
      exact fin_strand heR hIH E (by positivity) hP (by linarith)
    · have E := step4_ne (sz cell) (Wof cell m) (Wof_symm cell m) hn1 hn2 h12 hk (Or.inr hcc)
      simp only [w1, w2, ec_1, ec_0, Nat.sub_self, one_mul] at E
      have h3 := num3
      exact fin_strand heR hIH E (by positivity) hP (by nlinarith)
  · obtain ⟨hn1, e1⟩ := key n1 (by omega)
    rw [← h12] at *
    have w1 : Wof cell m c n1 = 2 := by omega
    obtain ⟨m', he, hn, hw⟩ := strand cell m c n1 n1 hc hn1 hn1 (by omega) (by omega)
      (fun _ => by omega)
    have hW' : Wof cell m' = Wr (Wof cell m) c n1 n1 := funext fun a => funext fun b => hw a b
    have hIH := IH m' (lt_of_lt_of_le hn hN)
    rw [hW'] at hIH
    have heR : (eo cell m' : ℝ) = 2 * eo cell m := by exact_mod_cast he
    have hsym := Wof_symm cell m n1 c
    have hr2 := row2 cell m (x := n1) (y := n1) (z := c) hn1
    obtain ⟨j, hj⟩ := Wof_self_even cell m n1
    have h1 := num1
    have h6 := cr_pow
    have hs2 := cs_sq_lo
    have hnk : (sz cell n1 = 2 ∧ Wof cell m n1 n1 = 0) ∨ (sz cell n1 = 4 ∧ Wof cell m n1 n1 = 0)
        ∨ (sz cell n1 = 4 ∧ Wof cell m n1 n1 = 2) := by
      rcases hsz n1 with h0 | h0 | h0 <;> omega
    rcases hc with ⟨hk, hcc⟩ | ⟨hk, hcc⟩
    · have E := step2_eq (sz cell) (Wof cell m) (Wof_symm cell m) hn1 hk hcc
      rcases hnk with ⟨k1, d1⟩ | ⟨k1, d1⟩ | ⟨k1, d1⟩
      · rw [k1, w1, d1, show (2 - 2 : ℕ) = 0 from rfl, show (0 + 2 : ℕ) = 2 from rfl,
          ec_n2 (by omega), ec_0, dg_20, dg_22] at E
        exact fin_strand heR hIH E (by positivity) hP (by nlinarith)
      · rw [k1, w1, d1, show (2 - 2 : ℕ) = 0 from rfl, show (0 + 2 : ℕ) = 2 from rfl,
          ec_n2 (by omega), ec_0, dg_40, dg_42] at E
        exact fin_strand heR hIH E (by positivity) hP (by nlinarith)
      · rw [k1, w1, d1, show (2 - 2 : ℕ) = 0 from rfl, show (2 + 2 : ℕ) = 4 from rfl,
          ec_n2 (by omega), ec_0, dg_42, dg_44] at E
        exact fin_strand heR hIH E (by positivity) hP (by nlinarith)
    · have E := step4_eq (sz cell) (Wof cell m) (Wof_symm cell m) hn1 hk (Or.inr hcc)
      rcases hnk with ⟨k1, d1⟩ | ⟨k1, d1⟩ | ⟨k1, d1⟩
      · rw [k1, w1, d1, show (2 - 2 : ℕ) = 0 from rfl, show (0 + 2 : ℕ) = 2 from rfl,
          ec_n2 (by omega), ec_0, dg_20, dg_22] at E
        exact fin_strand heR hIH E (by positivity) hP (by nlinarith)
      · rw [k1, w1, d1, show (2 - 2 : ℕ) = 0 from rfl, show (0 + 2 : ℕ) = 2 from rfl,
          ec_2, ec_0, dg_40, dg_42] at E
        exact fin_strand heR hIH E (by positivity) hP (by nlinarith)
      · rw [k1, w1, d1, show (2 - 2 : ℕ) = 0 from rfl, show (2 + 2 : ℕ) = 4 from rfl,
          ec_2, ec_0, dg_42, dg_44] at E
        exact fin_strand heR hIH E (by positivity) hP (by nlinarith)

end OMAEO

namespace OMAEO

open Finset

variable {V H : Type}

theorem chain1 {e P2 P A B : ℝ} (h : e ≤ P2) (hE : P2 * A = P * B) (hA : 0 ≤ A) :
    e * A ≤ P * B := by
  rw [← hE]
  exact mul_le_mul_of_nonneg_right h hA

theorem cs_cu_lo : (2594 / 1000 : ℝ) < cs ^ 3 := by
  have h := pow_lt_pow_left₀ cs_lo (by norm_num) (show (3 : ℕ) ≠ 0 by norm_num)
  have h2 : (2594 / 1000 : ℝ) < (13741 / 10000 : ℝ) ^ 3 := by norm_num
  linarith

/-! ### enumerating the row of a cell of size four -/

theorem hen_bbbb [Fintype V] [DecidableEq V] [Fintype H] (cell : H → V) (m : Mat H) (a b : V)
    (hsz4 : sz cell a = 4) (hab : 4 ≤ Wof cell m a b) :
    ∀ c, Wof cell m a c = (if b = c then 1 else 0) + (if b = c then 1 else 0)
      + (if b = c then 1 else 0) + (if b = c then 1 else 0) := by
  apply enum4 cell m a hsz4
  intro c
  by_cases h : b = c
  · subst h
    rw [if_pos rfl]
    omega
  · rw [if_neg h]
    omega

theorem hen_bbbc [Fintype V] [DecidableEq V] [Fintype H] (cell : H → V) (m : Mat H) (a b c : V)
    (hsz4 : sz cell a = 4) (hcb : c ≠ b) (hab : 3 ≤ Wof cell m a b) (hac : 1 ≤ Wof cell m a c) :
    ∀ x, Wof cell m a x = (if b = x then 1 else 0) + (if b = x then 1 else 0)
      + (if b = x then 1 else 0) + (if c = x then 1 else 0) := by
  apply enum4 cell m a hsz4
  intro x
  by_cases h1 : b = x
  · subst h1
    rw [if_pos rfl, if_neg hcb]
    omega
  · rw [if_neg h1]
    by_cases h2 : c = x
    · subst h2
      rw [if_pos rfl]
      omega
    · rw [if_neg h2]
      omega

theorem hen_vvaa [Fintype V] [DecidableEq V] [Fintype H] (cell : H → V) (m : Mat H) (u v a : V)
    (hsz4 : sz cell u = 4) (hav : a ≠ v) (huv : 2 ≤ Wof cell m u v) (hua : 2 ≤ Wof cell m u a) :
    ∀ x, Wof cell m u x = (if v = x then 1 else 0) + (if v = x then 1 else 0)
      + (if a = x then 1 else 0) + (if a = x then 1 else 0) := by
  apply enum4 cell m u hsz4
  intro x
  by_cases h1 : v = x
  · subst h1
    rw [if_pos rfl, if_neg hav]
    omega
  · rw [if_neg h1]
    by_cases h2 : a = x
    · subst h2
      rw [if_pos rfl]
      omega
    · rw [if_neg h2]
      omega

theorem hen_vvab [Fintype V] [DecidableEq V] [Fintype H] (cell : H → V) (m : Mat H)
    (u v a b : V) (hsz4 : sz cell u = 4) (hav : a ≠ v) (hbv : b ≠ v) (hab : a ≠ b)
    (huv : 2 ≤ Wof cell m u v) (hua : 1 ≤ Wof cell m u a) (hub : 1 ≤ Wof cell m u b) :
    ∀ x, Wof cell m u x = (if v = x then 1 else 0) + (if v = x then 1 else 0)
      + (if a = x then 1 else 0) + (if b = x then 1 else 0) := by
  apply enum4 cell m u hsz4
  intro x
  by_cases h1 : v = x
  · subst h1
    rw [if_pos rfl, if_neg hav, if_neg hbv]
    omega
  · rw [if_neg h1]
    by_cases h2 : a = x
    · subst h2
      rw [if_pos rfl, if_neg (Ne.symm hab)]
      omega
    · rw [if_neg h2]
      by_cases h3 : b = x
      · subst h3
        rw [if_pos rfl]
        omega
      · rw [if_neg h3]
        omega

theorem hen_abcd [Fintype V] [DecidableEq V] [Fintype H] (cell : H → V) (m : Mat H)
    (v a b c d : V) (hsz4 : sz cell v = 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hva : 1 ≤ Wof cell m v a) (hvb : 1 ≤ Wof cell m v b) (hvc : 1 ≤ Wof cell m v c)
    (hvd : 1 ≤ Wof cell m v d) :
    ∀ x, Wof cell m v x = (if a = x then 1 else 0) + (if b = x then 1 else 0)
      + (if c = x then 1 else 0) + (if d = x then 1 else 0) := by
  apply enum4 cell m v hsz4
  intro x
  by_cases h1 : a = x
  · subst h1
    rw [if_pos rfl, if_neg (Ne.symm hab), if_neg (Ne.symm hac), if_neg (Ne.symm had)]
    omega
  · rw [if_neg h1]
    by_cases h2 : b = x
    · subst h2
      rw [if_pos rfl, if_neg (Ne.symm hbc), if_neg (Ne.symm hbd)]
      omega
    · rw [if_neg h2]
      by_cases h3 : c = x
      · subst h3
        rw [if_pos rfl, if_neg (Ne.symm hcd)]
        omega
      · rw [if_neg h3]
        by_cases h4 : d = x
        · subst h4
          rw [if_pos rfl]
          omega
        · rw [if_neg h4]
          omega

/-! ### rule: quadruple edge (exact form) -/

theorem rule_quad [Fintype V] [LinearOrder V] [Fintype H] [DecidableEq H] (cell : H → V)
    (N : ℕ)
    (IH : ∀ m' : Mat H, nsm cell m' < N → (eo cell m' : ℝ) ≤ Psi (sz cell) (Wof cell m'))
    (m : Mat H) (hN : nsm cell m ≤ N) {a b : V} (hb : b ≠ a)
    (ka : sz cell a = 4) (kb : sz cell b = 4)
    (haa : Wof cell m a a = 0) (hbb : Wof cell m b b = 0) (hab : Wof cell m a b = 4) :
    (eo cell m : ℝ) * (17 * cs ^ 4) ≤ Psi (sz cell) (Wof cell m) * 60 := by
  have hen := hen_bbbb cell m a b ka (by omega)
  obtain ⟨ma, mb, mc, hsum, na, nb, nc, wa, wb, wc⟩ := split4 cell m a b b b b ka haa hen
  have Wa : Wof cell ma = Wr (Wr (Wof cell m) a b b) a b b :=
    funext fun x => funext fun y => wa x y
  have Wb : Wof cell mb = Wr (Wr (Wof cell m) a b b) a b b :=
    funext fun x => funext fun y => wb x y
  have Wc : Wof cell mc = Wr (Wr (Wof cell m) a b b) a b b :=
    funext fun x => funext fun y => wc x y
  have ia := IH ma (lt_of_lt_of_le na hN)
  have ib := IH mb (lt_of_lt_of_le nb hN)
  have ic := IH mc (lt_of_lt_of_le nc hN)
  rw [Wa] at ia
  rw [Wb] at ib
  rw [Wc] at ic
  have E := ch_bb_bb (sz cell) (Wof cell m) (Wof_symm cell m) hb ka kb haa hab hbb
  have hsumR : (eo cell ma : ℝ) + eo cell mb + eo cell mc = 8 * eo cell m := by
    exact_mod_cast hsum
  have hcs := cs_pos
  have ta := chain1 ia E (by positivity)
  have tb := chain1 ib E (by positivity)
  have tc := chain1 ic E (by positivity)
  have hs4 : ((eo cell ma : ℝ) + eo cell mb + eo cell mc) * cs ^ 4 = 8 * eo cell m * cs ^ 4 := by
    rw [hsumR]
  linarith

/-! ### rule: triple edge -/

theorem rule_tri [Fintype V] [LinearOrder V] [Fintype H] [DecidableEq H] (cell : H → V)
    (N : ℕ)
    (IH : ∀ m' : Mat H, nsm cell m' < N → (eo cell m' : ℝ) ≤ Psi (sz cell) (Wof cell m'))
    (m : Mat H) (hN : nsm cell m ≤ N) {a b c : V} (hb : b ≠ a) (hc : c ≠ a) (hcb : c ≠ b)
    (ka : sz cell a = 4) (kb : sz cell b = 4) (kc : sz cell c = 4)
    (haa : Wof cell m a a = 0) (hbb : Wof cell m b b = 0) (hab : Wof cell m a b = 3)
    (hac : Wof cell m a c = 1) (hbc : Wof cell m b c ≤ 1) :
    (eo cell m : ℝ) ≤ Psi (sz cell) (Wof cell m) := by
  have hen := hen_bbbc cell m a b c ka hcb (by omega) (by omega)
  obtain ⟨ma, mb, mc, hsum, na, nb, nc, wa, wb, wc⟩ := split4 cell m a b b b c ka haa hen
  have Wa : Wof cell ma = Wr (Wr (Wof cell m) a b b) a b c :=
    funext fun x => funext fun y => wa x y
  have Wb : Wof cell mb = Wr (Wr (Wof cell m) a b b) a b c :=
    funext fun x => funext fun y => wb x y
  have Wc : Wof cell mc = Wr (Wr (Wof cell m) a b c) a b b :=
    funext fun x => funext fun y => wc x y
  have ia := IH ma (lt_of_lt_of_le na hN)
  have ib := IH mb (lt_of_lt_of_le nb hN)
  have ic := IH mc (lt_of_lt_of_le nc hN)
  rw [Wa] at ia
  rw [Wb] at ib
  rw [Wc] at ic
  have Ea := ch_bb_bc (sz cell) (Wof cell m) (Wof_symm cell m) hb hc hcb ka kb kc haa hab hac hbb
  have Ec := ch_bc_bb (sz cell) (Wof cell m) (Wof_symm cell m) hb hc hcb ka kb kc haa hab hac hbb
  rw [ec44_le1 hbc] at Ea Ec
  have hsu := ec44_succ_le hbc
  have hsumR : (eo cell ma : ℝ) + eo cell mb + eo cell mc = 8 * eo cell m := by
    exact_mod_cast hsum
  have hcs := cs_pos
  have hP := Psi_pos (sz cell) (Wof cell m)
  have hB : Psi (sz cell) (Wof cell m) * (8 * ec 4 4 (Wof cell m b c + 1))
      ≤ Psi (sz cell) (Wof cell m) * (64 / 7) :=
    mul_le_mul_of_nonneg_left (by linarith) hP.le
  have ta := (chain1 ia Ea (by positivity)).trans hB
  have tb := (chain1 ib Ea (by positivity)).trans hB
  have tc := (chain1 ic Ec (by positivity)).trans hB
  have hs3 : ((eo cell ma : ℝ) + eo cell mb + eo cell mc) * cs ^ 3 = 8 * eo cell m * cs ^ 3 := by
    rw [hsumR]
  have h1 : (eo cell m : ℝ) * (11 * cs ^ 3) ≤ Psi (sz cell) (Wof cell m) * (192 / 7) := by
    linarith
  have hc3 := cs_cu_lo
  have h2 : Psi (sz cell) (Wof cell m) * (192 / 7) ≤ Psi (sz cell) (Wof cell m) * (11 * cs ^ 3) :=
    mul_le_mul_of_nonneg_left (by linarith) hP.le
  exact le_of_mul_le_mul_right (h1.trans h2) (by positivity)

/-! ### rule: two double edges at a cell -/

theorem rule_dbl2 [Fintype V] [LinearOrder V] [Fintype H] [DecidableEq H] (cell : H → V)
    (N : ℕ)
    (IH : ∀ m' : Mat H, nsm cell m' < N → (eo cell m' : ℝ) ≤ Psi (sz cell) (Wof cell m'))
    (m : Mat H) (hN : nsm cell m ≤ N) {u v a : V} (hv : v ≠ u) (ha : a ≠ u) (hav : a ≠ v)
    (ku : sz cell u = 4) (kv : sz cell v = 4) (ka : sz cell a = 4)
    (huu : Wof cell m u u = 0) (hvv : Wof cell m v v = 0) (haa : Wof cell m a a = 0)
    (huv : Wof cell m u v = 2) (hua : Wof cell m u a = 2) (hva : Wof cell m v a ≤ 1) :
    (eo cell m : ℝ) ≤ Psi (sz cell) (Wof cell m) := by
  have hen := hen_vvaa cell m u v a ku hav (by omega) (by omega)
  obtain ⟨ma, mb, mc, hsum, na, nb, nc, wa, wb, wc⟩ := split4 cell m u v v a a ku huu hen
  have Wa : Wof cell ma = Wr (Wr (Wof cell m) u v v) u a a :=
    funext fun x => funext fun y => wa x y
  have Wb : Wof cell mb = Wr (Wr (Wof cell m) u v a) u v a :=
    funext fun x => funext fun y => wb x y
  have Wc : Wof cell mc = Wr (Wr (Wof cell m) u v a) u v a :=
    funext fun x => funext fun y => wc x y
  have ia := IH ma (lt_of_lt_of_le na hN)
  have ib := IH mb (lt_of_lt_of_le nb hN)
  have ic := IH mc (lt_of_lt_of_le nc hN)
  rw [Wa] at ia
  rw [Wb] at ib
  rw [Wc] at ic
  have Ea := ch_vv_aa (sz cell) (Wof cell m) (Wof_symm cell m) hv ha hav ku kv ka huu huv hua
    hvv haa
  have Eb := ch_va_va (sz cell) (Wof cell m) (Wof_symm cell m) hv ha hav ku kv ka huu huv hua
  rw [ec44_le1 hva] at Eb
  have hsu := ec44_succ2_le hva
  have hsumR : (eo cell ma : ℝ) + eo cell mb + eo cell mc = 8 * eo cell m := by
    exact_mod_cast hsum
  have hcs := cs_pos
  have hP := Psi_pos (sz cell) (Wof cell m)
  have hB : Psi (sz cell) (Wof cell m) * (4 * ec 4 4 (Wof cell m v a + 2))
      ≤ Psi (sz cell) (Wof cell m) * (11 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hP.le
  have ta := chain1 ia Ea (by positivity)
  have tb := mul_le_mul_of_nonneg_right ((chain1 ib Eb (by positivity)).trans hB)
    (sq_nonneg cs)
  have tc := mul_le_mul_of_nonneg_right ((chain1 ic Eb (by positivity)).trans hB)
    (sq_nonneg cs)
  have hs4 : ((eo cell ma : ℝ) + eo cell mb + eo cell mc) * cs ^ 4 = 8 * eo cell m * cs ^ 4 := by
    rw [hsumR]
  have h1 : (eo cell m : ℝ) * (8 * (cs ^ 4 * (64 / 49)))
      ≤ Psi (sz cell) (Wof cell m) * (16 + 11 * cs ^ 2) := by
    linarith
  have hq := cs_sq_lo
  have h2 : Psi (sz cell) (Wof cell m) * (16 + 11 * cs ^ 2)
      ≤ Psi (sz cell) (Wof cell m) * (8 * (cs ^ 4 * (64 / 49))) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (cs ^ 2 - 188 / 100)]) hP.le
  exact le_of_mul_le_mul_right (h1.trans h2) (by positivity)

/-! ### rule: one double edge at a cell -/

theorem rule_dbl1 [Fintype V] [LinearOrder V] [Fintype H] [DecidableEq H] (cell : H → V)
    (N : ℕ)
    (IH : ∀ m' : Mat H, nsm cell m' < N → (eo cell m' : ℝ) ≤ Psi (sz cell) (Wof cell m'))
    (m : Mat H) (hN : nsm cell m ≤ N) {u v a b : V}
    (hv : v ≠ u) (ha : a ≠ u) (hb : b ≠ u) (hav : a ≠ v) (hbv : b ≠ v) (hab : a ≠ b)
    (ku : sz cell u = 4) (kv : sz cell v = 4) (ka : sz cell a = 4) (kb : sz cell b = 4)
    (huu : Wof cell m u u = 0) (hvv : Wof cell m v v = 0)
    (huv : Wof cell m u v = 2) (hua : Wof cell m u a = 1) (hub : Wof cell m u b = 1)
    (rab rv : ℝ)
    (h1 : ec 4 4 (Wof cell m a b + 1) ≤ rab * ec 4 4 (Wof cell m a b))
    (h2 : ec 4 4 (Wof cell m v a + 1) * ec 4 4 (Wof cell m v b + 1)
      ≤ rv * (ec 4 4 (Wof cell m v a) * ec 4 4 (Wof cell m v b)))
    (h3 : 7 * rab + 7 * cs * rv ≤ 8 * cs ^ 3) :
    (eo cell m : ℝ) ≤ Psi (sz cell) (Wof cell m) := by
  have hen := hen_vvab cell m u v a b ku hav hbv hab (by omega) (by omega) (by omega)
  obtain ⟨ma, mb, mc, hsum, na, nb, nc, wa, wb, wc⟩ := split4 cell m u v v a b ku huu hen
  have Wa : Wof cell ma = Wr (Wr (Wof cell m) u v v) u a b :=
    funext fun x => funext fun y => wa x y
  have Wb : Wof cell mb = Wr (Wr (Wof cell m) u v a) u v b :=
    funext fun x => funext fun y => wb x y
  have Wc : Wof cell mc = Wr (Wr (Wof cell m) u v b) u v a :=
    funext fun x => funext fun y => wc x y
  have ia := IH ma (lt_of_lt_of_le na hN)
  have ib := IH mb (lt_of_lt_of_le nb hN)
  have ic := IH mc (lt_of_lt_of_le nc hN)
  rw [Wa] at ia
  rw [Wb] at ib
  rw [Wc] at ic
  have Ea := ch_vv_ab (sz cell) (Wof cell m) (Wof_symm cell m) hv ha hb hav hbv hab ku kv ka kb
    huu huv hua hub hvv
  have Eb := ch_va_vb (sz cell) (Wof cell m) (Wof_symm cell m) hv ha hb hav hbv hab ku kv ka kb
    huu huv hua hub
  have Ec := ch_va_vb (sz cell) (Wof cell m) (Wof_symm cell m) hv hb ha hbv hav (Ne.symm hab)
    ku kv kb ka huu huv hub hua
  have hsumR : (eo cell ma : ℝ) + eo cell mb + eo cell mc = 8 * eo cell m := by
    exact_mod_cast hsum
  have hcs := cs_pos
  have hP := Psi_pos (sz cell) (Wof cell m)
  have hA := ec_pos 4 4 (Wof cell m a b)
  have hX := ec_pos 4 4 (Wof cell m v a)
  have hY := ec_pos 4 4 (Wof cell m v b)
  have ta1 : (eo cell ma : ℝ) * (cs ^ 3 * (8 / 7)) ≤ Psi (sz cell) (Wof cell m) * (8 * rab) := by
    have t := chain1 ia Ea (by positivity)
    have t2 : Psi (sz cell) (Wof cell m) * (8 * ec 4 4 (Wof cell m a b + 1))
        ≤ Psi (sz cell) (Wof cell m) * (8 * (rab * ec 4 4 (Wof cell m a b))) :=
      mul_le_mul_of_nonneg_left (by linarith) hP.le
    have t3 : ((eo cell ma : ℝ) * (cs ^ 3 * (8 / 7))) * ec 4 4 (Wof cell m a b)
        ≤ (Psi (sz cell) (Wof cell m) * (8 * rab)) * ec 4 4 (Wof cell m a b) := by
      linarith
    exact le_of_mul_le_mul_right t3 hA
  have tb1 : (eo cell mb : ℝ) * (cs ^ 2 * (8 / 7)) ≤ Psi (sz cell) (Wof cell m) * (4 * rv) := by
    have t := chain1 ib Eb (by positivity)
    have t2 : Psi (sz cell) (Wof cell m)
          * (4 * (ec 4 4 (Wof cell m v a + 1) * ec 4 4 (Wof cell m v b + 1)))
        ≤ Psi (sz cell) (Wof cell m)
          * (4 * (rv * (ec 4 4 (Wof cell m v a) * ec 4 4 (Wof cell m v b)))) :=
      mul_le_mul_of_nonneg_left (by linarith) hP.le
    have t3 : ((eo cell mb : ℝ) * (cs ^ 2 * (8 / 7)))
          * (ec 4 4 (Wof cell m v a) * ec 4 4 (Wof cell m v b))
        ≤ (Psi (sz cell) (Wof cell m) * (4 * rv))
          * (ec 4 4 (Wof cell m v a) * ec 4 4 (Wof cell m v b)) := by
      linarith
    exact le_of_mul_le_mul_right t3 (mul_pos hX hY)
  have tc1 : (eo cell mc : ℝ) * (cs ^ 2 * (8 / 7)) ≤ Psi (sz cell) (Wof cell m) * (4 * rv) := by
    have t := chain1 ic Ec (by positivity)
    have t2 : Psi (sz cell) (Wof cell m)
          * (4 * (ec 4 4 (Wof cell m v b + 1) * ec 4 4 (Wof cell m v a + 1)))
        ≤ Psi (sz cell) (Wof cell m)
          * (4 * (rv * (ec 4 4 (Wof cell m v a) * ec 4 4 (Wof cell m v b)))) :=
      mul_le_mul_of_nonneg_left (by linarith) hP.le
    have t3 : ((eo cell mc : ℝ) * (cs ^ 2 * (8 / 7)))
          * (ec 4 4 (Wof cell m v a) * ec 4 4 (Wof cell m v b))
        ≤ (Psi (sz cell) (Wof cell m) * (4 * rv))
          * (ec 4 4 (Wof cell m v a) * ec 4 4 (Wof cell m v b)) := by
      linarith
    exact le_of_mul_le_mul_right t3 (mul_pos hX hY)
  have tb2 := mul_le_mul_of_nonneg_right tb1 hcs.le
  have tc2 := mul_le_mul_of_nonneg_right tc1 hcs.le
  have hs3 : ((eo cell ma : ℝ) + eo cell mb + eo cell mc) * cs ^ 3 = 8 * eo cell m * cs ^ 3 := by
    rw [hsumR]
  have h8 : (eo cell m : ℝ) * (8 * cs ^ 3)
      ≤ Psi (sz cell) (Wof cell m) * (7 * rab + 7 * cs * rv) := by
    linarith
  have h9 : Psi (sz cell) (Wof cell m) * (7 * rab + 7 * cs * rv)
      ≤ Psi (sz cell) (Wof cell m) * (8 * cs ^ 3) :=
    mul_le_mul_of_nonneg_left h3 hP.le
  exact le_of_mul_le_mul_right (h8.trans h9) (by positivity)

/-! ### rule: a cell with four distinct single neighbours, two of them non-adjacent -/

theorem rule_simple [Fintype V] [LinearOrder V] [Fintype H] [DecidableEq H] (cell : H → V)
    (N : ℕ)
    (IH : ∀ m' : Mat H, nsm cell m' < N → (eo cell m' : ℝ) ≤ Psi (sz cell) (Wof cell m'))
    (m : Mat H) (hN : nsm cell m ≤ N) {v a b c d : V}
    (ha : a ≠ v) (hb : b ≠ v) (hc : c ≠ v) (hd : d ≠ v)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (kv : sz cell v = 4) (ka : sz cell a = 4) (kb : sz cell b = 4) (kc : sz cell c = 4)
    (kd : sz cell d = 4)
    (hvv : Wof cell m v v = 0) (hva : Wof cell m v a = 1) (hvb : Wof cell m v b = 1)
    (hvc : Wof cell m v c = 1) (hvd : Wof cell m v d = 1)
    (wab : Wof cell m a b = 0) (wcd : Wof cell m c d ≤ 1) (wac : Wof cell m a c ≤ 1)
    (wbd : Wof cell m b d ≤ 1) (wad : Wof cell m a d ≤ 1) (wbc : Wof cell m b c ≤ 1) :
    (eo cell m : ℝ) ≤ Psi (sz cell) (Wof cell m) := by
  have hen := hen_abcd cell m v a b c d kv hab hac had hbc hbd hcd (by omega) (by omega)
    (by omega) (by omega)
  obtain ⟨ma, mb, mc, hsum, na, nb, nc, wa, wb, wc⟩ := split4 cell m v a b c d kv hvv hen
  have Wa : Wof cell ma = Wr (Wr (Wof cell m) v a b) v c d :=
    funext fun x => funext fun y => wa x y
  have Wb : Wof cell mb = Wr (Wr (Wof cell m) v a c) v b d :=
    funext fun x => funext fun y => wb x y
  have Wc : Wof cell mc = Wr (Wr (Wof cell m) v a d) v b c :=
    funext fun x => funext fun y => wc x y
  have ia := IH ma (lt_of_lt_of_le na hN)
  have ib := IH mb (lt_of_lt_of_le nb hN)
  have ic := IH mc (lt_of_lt_of_le nc hN)
  rw [Wa] at ia
  rw [Wb] at ib
  rw [Wc] at ic
  have Ea := ch_simple (sz cell) (Wof cell m) (Wof_symm cell m) ha hb hc hd hab hac had hbc hbd
    hcd kv ka kb kc kd hvv hva hvb hvc hvd
  have Eb := ch_simple (sz cell) (Wof cell m) (Wof_symm cell m) ha hc hb hd hac hab had
    (Ne.symm hbc) hcd hbd kv ka kc kb kd hvv hva hvc hvb hvd
  have Ec := ch_simple (sz cell) (Wof cell m) (Wof_symm cell m) ha hd hb hc had hab hac
    (Ne.symm hbd) (Ne.symm hcd) hbc kv ka kd kb kc hvv hva hvd hvb hvc
  rw [wab, show (0 + 1 : ℕ) = 1 from rfl, ec_0, ec_1, ec44_le1 wcd] at Ea
  rw [ec44_le1 wac, ec44_le1 wbd] at Eb
  rw [ec44_le1 wad, ec44_le1 wbc] at Ec
  have s1 := ec44_succ_le wcd
  have s2 := ec44_succ_le wac
  have s3 := ec44_succ_le wbd
  have s4 := ec44_succ_le wad
  have s5 := ec44_succ_le wbc
  have p1 := ec_pos 4 4 (Wof cell m c d + 1)
  have p2 := ec_pos 4 4 (Wof cell m a c + 1)
  have p3 := ec_pos 4 4 (Wof cell m b d + 1)
  have p4 := ec_pos 4 4 (Wof cell m a d + 1)
  have p5 := ec_pos 4 4 (Wof cell m b c + 1)
  have hsumR : (eo cell ma : ℝ) + eo cell mb + eo cell mc = 8 * eo cell m := by
    exact_mod_cast hsum
  have hcs := cs_pos
  have hP := Psi_pos (sz cell) (Wof cell m)
  have Ba : Psi (sz cell) (Wof cell m) * (4 * (1 * ec 4 4 (Wof cell m c d + 1)))
      ≤ Psi (sz cell) (Wof cell m) * (32 / 7) :=
    mul_le_mul_of_nonneg_left (by linarith) hP.le
  have Bb : Psi (sz cell) (Wof cell m)
        * (4 * (ec 4 4 (Wof cell m a c + 1) * ec 4 4 (Wof cell m b d + 1)))
      ≤ Psi (sz cell) (Wof cell m) * (256 / 49) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hP.le
  have Bc : Psi (sz cell) (Wof cell m)
        * (4 * (ec 4 4 (Wof cell m a d + 1) * ec 4 4 (Wof cell m b c + 1)))
      ≤ Psi (sz cell) (Wof cell m) * (256 / 49) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hP.le
  have ta := (chain1 ia Ea (by positivity)).trans Ba
  have tb := (chain1 ib Eb (by positivity)).trans Bb
  have tc := (chain1 ic Ec (by positivity)).trans Bc
  have hs2 : ((eo cell ma : ℝ) + eo cell mb + eo cell mc) * cs ^ 2 = 8 * eo cell m * cs ^ 2 := by
    rw [hsumR]
  have h1 : (eo cell m : ℝ) * cs ^ 2 ≤ Psi (sz cell) (Wof cell m) * (92 / 49) := by
    linarith
  have hq := cs_sq_lo
  have h2 : Psi (sz cell) (Wof cell m) * (92 / 49) ≤ Psi (sz cell) (Wof cell m) * cs ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) hP.le
  exact le_of_mul_le_mul_right (h1.trans h2) (by positivity)

end OMAEO

namespace OMAEO

open Finset

variable {V H : Type}

/-! ### values of the multiplicity matrix after two re-matchings -/

theorem Wr_qq [DecidableEq V] (W : V → V → ℕ) {c p q : V} (hq : q ≠ c) (hpq : p ≠ q) :
    Wr W c p q q q = W q q := by
  have hq' := hq.symm
  have hpq' := hpq.symm
  simp [Wr, dl, *]

theorem ev_vv_aa [DecidableEq V] (W : V → V → ℕ) {u v a : V} (hv : v ≠ u) (ha : a ≠ u)
    (hav : a ≠ v) :
    Wr (Wr W u v v) u a a v v = W v v + 2 ∧ Wr (Wr W u v v) u a a a a = W a a + 2 ∧
    Wr (Wr W u v v) u a a v a = W v a := by
  have hv' := hv.symm
  have ha' := ha.symm
  have hav' := hav.symm
  refine ⟨?_, ?_, ?_⟩ <;> simp [Wr, dl, *]

theorem ev_va_va [DecidableEq V] (W : V → V → ℕ) {u v a : V} (hv : v ≠ u) (ha : a ≠ u)
    (hav : a ≠ v) :
    Wr (Wr W u v a) u v a v a = W v a + 2 ∧ Wr (Wr W u v a) u v a v v = W v v ∧
    Wr (Wr W u v a) u v a a a = W a a := by
  have hv' := hv.symm
  have ha' := ha.symm
  have hav' := hav.symm
  refine ⟨?_, ?_, ?_⟩ <;> simp [Wr, dl, *]

theorem ev_vv_ab [DecidableEq V] (W : V → V → ℕ) {u v a b : V} (hv : v ≠ u) (ha : a ≠ u)
    (hb : b ≠ u) (hav : a ≠ v) (hbv : b ≠ v) (hab : a ≠ b) :
    Wr (Wr W u v v) u a b v v = W v v + 2 ∧ Wr (Wr W u v v) u a b v a = W v a ∧
    Wr (Wr W u v v) u a b v b = W v b ∧ Wr (Wr W u v v) u a b a b = W a b + 1 ∧
    Wr (Wr W u v v) u a b a a = W a a ∧ Wr (Wr W u v v) u a b b b = W b b := by
  have hv' := hv.symm
  have ha' := ha.symm
  have hb' := hb.symm
  have hav' := hav.symm
  have hbv' := hbv.symm
  have hab' := hab.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Wr, dl, *]

theorem ev_va_vb [DecidableEq V] (W : V → V → ℕ) {u v a b : V} (hv : v ≠ u) (ha : a ≠ u)
    (hb : b ≠ u) (hav : a ≠ v) (hbv : b ≠ v) (hab : a ≠ b) :
    Wr (Wr W u v a) u v b v a = W v a + 1 ∧ Wr (Wr W u v a) u v b v b = W v b + 1 ∧
    Wr (Wr W u v a) u v b a b = W a b ∧ Wr (Wr W u v a) u v b v v = W v v ∧
    Wr (Wr W u v a) u v b a a = W a a ∧ Wr (Wr W u v a) u v b b b = W b b := by
  have hv' := hv.symm
  have ha' := ha.symm
  have hb' := hb.symm
  have hav' := hav.symm
  have hbv' := hbv.symm
  have hab' := hab.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Wr, dl, *]

theorem ev_simple [DecidableEq V] (W : V → V → ℕ) {v p q r t : V}
    (hp : p ≠ v) (hq : q ≠ v) (hr : r ≠ v) (ht : t ≠ v) (hpq : p ≠ q) (hpr : p ≠ r)
    (hpt : p ≠ t) (hqr : q ≠ r) (hqt : q ≠ t) (hrt : r ≠ t) :
    Wr (Wr W v p q) v r t p q = W p q + 1 ∧ Wr (Wr W v p q) v r t r t = W r t + 1 ∧
    Wr (Wr W v p q) v r t p r = W p r ∧ Wr (Wr W v p q) v r t p t = W p t ∧
    Wr (Wr W v p q) v r t q r = W q r ∧ Wr (Wr W v p q) v r t q t = W q t ∧
    Wr (Wr W v p q) v r t p p = W p p ∧ Wr (Wr W v p q) v r t q q = W q q ∧
    Wr (Wr W v p q) v r t r r = W r r ∧ Wr (Wr W v p q) v r t t t = W t t := by
  have hp' := hp.symm
  have hq' := hq.symm
  have hr' := hr.symm
  have ht' := ht.symm
  have hpq' := hpq.symm
  have hpr' := hpr.symm
  have hpt' := hpt.symm
  have hqr' := hqr.symm
  have hqt' := hqt.symm
  have hrt' := hrt.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Wr, dl, *]

/-! ### exact bound for the doubled triangle -/

theorem rule_K3 [Fintype V] [LinearOrder V] [Fintype H] [DecidableEq H] (cell : H → V) (N : ℕ)
    (IH : ∀ m' : Mat H, nsm cell m' < N → (eo cell m' : ℝ) ≤ Psi (sz cell) (Wof cell m'))
    (m : Mat H) (hN : nsm cell m ≤ N) {u v a : V} (hv : v ≠ u) (ha : a ≠ u) (hav : a ≠ v)
    (ku : sz cell u = 4) (kv : sz cell v = 4) (ka : sz cell a = 4)
    (huu : Wof cell m u u = 0) (hvv : Wof cell m v v = 0) (haa : Wof cell m a a = 0)
    (huv : Wof cell m u v = 2) (hua : Wof cell m u a = 2) (hva : Wof cell m v a = 2) :
    (eo cell m : ℝ) * (256 * cs ^ 6) ≤ Psi (sz cell) (Wof cell m) * 1715 := by
  have hen := hen_vvaa cell m u v a ku hav (by omega) (by omega)
  obtain ⟨ma, mb, mc, hsum, na, nb, nc, wa, wb, wc⟩ := split4 cell m u v v a a ku huu hen
  have Wa : Wof cell ma = Wr (Wr (Wof cell m) u v v) u a a :=
    funext fun x => funext fun y => wa x y
  have Wb : Wof cell mb = Wr (Wr (Wof cell m) u v a) u v a :=
    funext fun x => funext fun y => wb x y
  have Wc : Wof cell mc = Wr (Wr (Wof cell m) u v a) u v a :=
    funext fun x => funext fun y => wc x y
  have hsumR : (eo cell ma : ℝ) + eo cell mb + eo cell mc = 8 * eo cell m := by
    exact_mod_cast hsum
  have hcs := cs_pos
  obtain ⟨a1, a2, a3⟩ := ev_vv_aa (Wof cell m) hv ha hav
  obtain ⟨b1, b2, b3⟩ := ev_va_va (Wof cell m) hv ha hav
  have ta : (eo cell ma : ℝ) * (16 * cs ^ 6) ≤ Psi (sz cell) (Wof cell m) * 343 := by
    have Ea := ch_vv_aa (sz cell) (Wof cell m) (Wof_symm cell m) hv ha hav ku kv ka huu huv hua
      hvv haa
    rw [← Wa] at Ea
    have v1 : Wof cell ma v v = 2 := by rw [Wa, a1, hvv]
    have v2 : Wof cell ma v a = 2 := by rw [Wa, a3, hva]
    have v3 : Wof cell ma a a = 2 := by rw [Wa, a2, haa]
    obtain ⟨m', he, hn, hw⟩ := strand cell ma v a a (Or.inr ⟨kv, v1⟩) hav hav (by omega)
      (by omega) (fun _ => by omega)
    have hW' : Wof cell m' = Wr (Wof cell ma) v a a := funext fun x => funext fun y => hw x y
    have i' := IH m' (lt_of_lt_of_le (lt_trans hn na) hN)
    have E' := step4_eq (sz cell) (Wof cell ma) (Wof_symm cell ma) hav kv (Or.inr v1)
    rw [ka, v2, v3, show (2 - 2 : ℕ) = 0 from rfl, show (2 + 2 : ℕ) = 4 from rfl, ec_2, ec_0,
      dg_42, dg_44, ← hW'] at E'
    have heR : (eo cell m' : ℝ) = 2 * eo cell ma := by exact_mod_cast he
    have t1 := chain1 i' E' (by positivity)
    have t2 := chain t1 Ea (by positivity)
    rw [heR] at t2
    linarith
  have tbc : ∀ mx : Mat H, nsm cell mx < nsm cell m →
      Wof cell mx = Wr (Wr (Wof cell m) u v a) u v a →
      (eo cell mx : ℝ) * (64 * cs ^ 6) ≤ Psi (sz cell) (Wof cell m) * 1029 := by
    intro mx nx Wx
    have Eb := ch_va_va (sz cell) (Wof cell m) (Wof_symm cell m) hv ha hav ku kv ka huu huv hua
    rw [hva, show (2 + 2 : ℕ) = 4 from rfl, ec_2, ec_4, ← Wx] at Eb
    have q := rule_quad cell N IH mx (le_of_lt (lt_of_lt_of_le nx hN)) (a := v) (b := a) hav
      kv ka (by rw [Wx, b2, hvv]) (by rw [Wx, b3, haa]) (by rw [Wx, b1, hva])
    have t := chain q Eb (by positivity)
    linarith
  have tb := tbc mb nb Wb
  have tc := tbc mc nc Wc
  have hs6 : ((eo cell ma : ℝ) + eo cell mb + eo cell mc) * cs ^ 6 = 8 * eo cell m * cs ^ 6 := by
    rw [hsumR]
  linarith

/-! ### exact bound for `K₄` with a doubled perfect matching -/

theorem rule_K4 [Fintype V] [LinearOrder V] [Fintype H] [DecidableEq H] (cell : H → V) (N : ℕ)
    (IH : ∀ m' : Mat H, nsm cell m' < N → (eo cell m' : ℝ) ≤ Psi (sz cell) (Wof cell m'))
    (m : Mat H) (hN : nsm cell m ≤ N) {u v a b : V}
    (hv : v ≠ u) (ha : a ≠ u) (hb : b ≠ u) (hav : a ≠ v) (hbv : b ≠ v) (hab : a ≠ b)
    (ku : sz cell u = 4) (kv : sz cell v = 4) (ka : sz cell a = 4) (kb : sz cell b = 4)
    (huu : Wof cell m u u = 0) (hvv : Wof cell m v v = 0) (haa : Wof cell m a a = 0)
    (hbb : Wof cell m b b = 0)
    (huv : Wof cell m u v = 2) (hua : Wof cell m u a = 1) (hub : Wof cell m u b = 1)
    (hva : Wof cell m v a = 1) (hvb : Wof cell m v b = 1) (wab : Wof cell m a b = 2) :
    (eo cell m : ℝ) * (4 * cs ^ 8) ≤ Psi (sz cell) (Wof cell m) * 49 := by
  have hen := hen_vvab cell m u v a b ku hav hbv hab (by omega) (by omega) (by omega)
  obtain ⟨ma, mb, mc, hsum, na, nb, nc, wa, wb, wc⟩ := split4 cell m u v v a b ku huu hen
  have Wa : Wof cell ma = Wr (Wr (Wof cell m) u v v) u a b :=
    funext fun x => funext fun y => wa x y
  have Wb : Wof cell mb = Wr (Wr (Wof cell m) u v a) u v b :=
    funext fun x => funext fun y => wb x y
  have Wc : Wof cell mc = Wr (Wr (Wof cell m) u v b) u v a :=
    funext fun x => funext fun y => wc x y
  have hsumR : (eo cell ma : ℝ) + eo cell mb + eo cell mc = 8 * eo cell m := by
    exact_mod_cast hsum
  have hcs := cs_pos
  have wba : Wof cell m b a = 2 := by rw [Wof_symm, wab]
  have ta : (eo cell ma : ℝ) * (4 * cs ^ 8) ≤ Psi (sz cell) (Wof cell m) * 147 := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ev_vv_ab (Wof cell m) hv ha hb hav hbv hab
    have Ea := ch_vv_ab (sz cell) (Wof cell m) (Wof_symm cell m) hv ha hb hav hbv hab ku kv ka
      kb huu huv hua hub hvv
    rw [wab, show (2 + 1 : ℕ) = 3 from rfl, ec_2, ec_3, ← Wa] at Ea
    have v1 : Wof cell ma v v = 2 := by rw [Wa, a1, hvv]
    have v2 : Wof cell ma v a = 1 := by rw [Wa, a2, hva]
    have v3 : Wof cell ma v b = 1 := by rw [Wa, a3, hvb]
    have v4 : Wof cell ma a b = 3 := by rw [Wa, a4, wab]
    have v5 : Wof cell ma a a = 0 := by rw [Wa, a5, haa]
    have v6 : Wof cell ma b b = 0 := by rw [Wa, a6, hbb]
    obtain ⟨m', he, hn, hw⟩ := strand cell ma v a b (Or.inr ⟨kv, v1⟩) hav hbv (by omega)
      (by omega) (fun e => absurd e hab)
    have hW' : Wof cell m' = Wr (Wof cell ma) v a b := funext fun x => funext fun y => hw x y
    have E' := step4_ne (sz cell) (Wof cell ma) (Wof_symm cell ma) hav hbv hab kv (Or.inr v1)
    rw [ka, kb, v2, v3, v4, show (1 - 1 : ℕ) = 0 from rfl, show (3 + 1 : ℕ) = 4 from rfl,
      ec_1, ec_0, ec_3, ec_4, ← hW'] at E'
    have q := rule_quad cell N IH m' (le_of_lt (lt_of_lt_of_le (lt_trans hn na) hN))
      (a := a) (b := b) (Ne.symm hab) ka kb
      (by rw [hW', Wr_pp _ hav hab, v5]) (by rw [hW', Wr_qq _ hbv hab, v6])
      (by rw [hW', Wr_pq _ hav hbv hab, v4])
    have t1 := chain q E' (by positivity)
    have t2 := chain t1 Ea (by positivity)
    have heR : (eo cell m' : ℝ) = 2 * eo cell ma := by exact_mod_cast he
    rw [heR] at t2
    linarith
  have tb : (eo cell mb : ℝ) * (8 * cs ^ 8) ≤ Psi (sz cell) (Wof cell m) * 245 := by
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ev_va_vb (Wof cell m) hv ha hb hav hbv hab
    have Eb := ch_va_vb (sz cell) (Wof cell m) (Wof_symm cell m) hv ha hb hav hbv hab ku kv ka
      kb huu huv hua hub
    rw [hva, hvb, show (1 + 1 : ℕ) = 2 from rfl, ec_1, ec_2, ← Wb] at Eb
    have q := rule_K3 cell N IH mb (le_of_lt (lt_of_lt_of_le nb hN)) (u := v) (v := a) (a := b)
      hav hbv (Ne.symm hab) kv ka kb
      (by rw [Wb, b4, hvv]) (by rw [Wb, b5, haa]) (by rw [Wb, b6, hbb])
      (by rw [Wb, b1, hva]) (by rw [Wb, b2, hvb]) (by rw [Wb, b3, wab])
    have t := chain q Eb (by positivity)
    linarith
  have tc : (eo cell mc : ℝ) * (8 * cs ^ 8) ≤ Psi (sz cell) (Wof cell m) * 245 := by
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ev_va_vb (Wof cell m) hv hb ha hbv hav (Ne.symm hab)
    have Ec := ch_va_vb (sz cell) (Wof cell m) (Wof_symm cell m) hv hb ha hbv hav (Ne.symm hab)
      ku kv kb ka huu huv hub hua
    rw [hva, hvb, show (1 + 1 : ℕ) = 2 from rfl, ec_1, ec_2, ← Wc] at Ec
    have q := rule_K3 cell N IH mc (le_of_lt (lt_of_lt_of_le nc hN)) (u := v) (v := b) (a := a)
      hbv hav hab kv kb ka
      (by rw [Wc, b4, hvv]) (by rw [Wc, b5, hbb]) (by rw [Wc, b6, haa])
      (by rw [Wc, b1, hvb]) (by rw [Wc, b2, hva]) (by rw [Wc, b3, wba])
    have t := chain q Ec (by positivity)
    linarith
  have hs8 : ((eo cell ma : ℝ) + eo cell mb + eo cell mc) * cs ^ 8 = 8 * eo cell m * cs ^ 8 := by
    rw [hsumR]
  linarith

/-! ### the complete graph on five cells -/

theorem K5_branch [Fintype V] [LinearOrder V] [Fintype H] [DecidableEq H] (cell : H → V)
    (N : ℕ)
    (IH : ∀ m' : Mat H, nsm cell m' < N → (eo cell m' : ℝ) ≤ Psi (sz cell) (Wof cell m'))
    (m : Mat H) (hN : nsm cell m ≤ N) {v p q r t : V}
    (hp : p ≠ v) (hq : q ≠ v) (hr : r ≠ v) (ht : t ≠ v) (hpq : p ≠ q) (hpr : p ≠ r)
    (hpt : p ≠ t) (hqr : q ≠ r) (hqt : q ≠ t) (hrt : r ≠ t)
    (kv : sz cell v = 4) (kp : sz cell p = 4) (kq : sz cell q = 4) (kr : sz cell r = 4)
    (kt : sz cell t = 4)
    (hvv : Wof cell m v v = 0) (hvp : Wof cell m v p = 1) (hvq : Wof cell m v q = 1)
    (hvr : Wof cell m v r = 1) (hvt : Wof cell m v t = 1)
    (wpq : Wof cell m p q = 1) (wrt : Wof cell m r t = 1) (wpr : Wof cell m p r = 1)
    (wpt : Wof cell m p t = 1) (wqr : Wof cell m q r = 1) (wqt : Wof cell m q t = 1)
    (hpp : Wof cell m p p = 0) (hqq : Wof cell m q q = 0) (hrr : Wof cell m r r = 0)
    (htt : Wof cell m t t = 0)
    (mx : Mat H) (nx : nsm cell mx < nsm cell m)
    (Wx : Wof cell mx = Wr (Wr (Wof cell m) v p q) v r t) :
    (eo cell mx : ℝ) * cs ^ 10 ≤ Psi (sz cell) (Wof cell m) * 64 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ :=
    ev_simple (Wof cell m) hp hq hr ht hpq hpr hpt hqr hqt hrt
  have Ex := ch_simple (sz cell) (Wof cell m) (Wof_symm cell m) hp hq hr ht hpq hpr hpt hqr hqt
    hrt kv kp kq kr kt hvv hvp hvq hvr hvt
  rw [wpq, wrt, show (1 + 1 : ℕ) = 2 from rfl, ec_1, ec_2, ← Wx] at Ex
  have hcs := cs_pos
  have q := rule_K4 cell N IH mx (le_of_lt (lt_of_lt_of_le nx hN)) (u := p) (v := q) (a := r)
    (b := t) (Ne.symm hpq) (Ne.symm hpr) (Ne.symm hpt) (Ne.symm hqr) (Ne.symm hqt) hrt
    kp kq kr kt
    (by rw [Wx, e7, hpp]) (by rw [Wx, e8, hqq]) (by rw [Wx, e9, hrr]) (by rw [Wx, e10, htt])
    (by rw [Wx, e1, wpq]) (by rw [Wx, e3, wpr]) (by rw [Wx, e4, wpt])
    (by rw [Wx, e5, wqr]) (by rw [Wx, e6, wqt]) (by rw [Wx, e2, wrt])
  have t := chain q Ex (by positivity)
  linarith

theorem rule_K5 [Fintype V] [LinearOrder V] [Fintype H] [DecidableEq H] (cell : H → V)
    (N : ℕ)
    (IH : ∀ m' : Mat H, nsm cell m' < N → (eo cell m' : ℝ) ≤ Psi (sz cell) (Wof cell m'))
    (m : Mat H) (hN : nsm cell m ≤ N) {v a b c d : V}
    (ha : a ≠ v) (hb : b ≠ v) (hc : c ≠ v) (hd : d ≠ v)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (kv : sz cell v = 4) (ka : sz cell a = 4) (kb : sz cell b = 4) (kc : sz cell c = 4)
    (kd : sz cell d = 4)
    (hvv : Wof cell m v v = 0) (haa : Wof cell m a a = 0) (hbb : Wof cell m b b = 0)
    (hcc : Wof cell m c c = 0) (hdd : Wof cell m d d = 0)
    (hva : Wof cell m v a = 1) (hvb : Wof cell m v b = 1)
    (hvc : Wof cell m v c = 1) (hvd : Wof cell m v d = 1)
    (wab : Wof cell m a b = 1) (wac : Wof cell m a c = 1) (wad : Wof cell m a d = 1)
    (wbc : Wof cell m b c = 1) (wbd : Wof cell m b d = 1) (wcd : Wof cell m c d = 1) :
    (eo cell m : ℝ) ≤ Psi (sz cell) (Wof cell m) := by
  have hen := hen_abcd cell m v a b c d kv hab hac had hbc hbd hcd (by omega) (by omega)
    (by omega) (by omega)
  obtain ⟨ma, mb, mc, hsum, na, nb, nc, wa, wb, wc⟩ := split4 cell m v a b c d kv hvv hen
  have Wa : Wof cell ma = Wr (Wr (Wof cell m) v a b) v c d :=
    funext fun x => funext fun y => wa x y
  have Wb : Wof cell mb = Wr (Wr (Wof cell m) v a c) v b d :=
    funext fun x => funext fun y => wb x y
  have Wc : Wof cell mc = Wr (Wr (Wof cell m) v a d) v b c :=
    funext fun x => funext fun y => wc x y
  have hsumR : (eo cell ma : ℝ) + eo cell mb + eo cell mc = 8 * eo cell m := by
    exact_mod_cast hsum
  have wcb : Wof cell m c b = 1 := by rw [Wof_symm, wbc]
  have wdb : Wof cell m d b = 1 := by rw [Wof_symm, wbd]
  have wdc : Wof cell m d c = 1 := by rw [Wof_symm, wcd]
  have ta := K5_branch cell N IH m hN ha hb hc hd hab hac had hbc hbd hcd kv ka kb kc kd
    hvv hva hvb hvc hvd wab wcd wac wad wbc wbd haa hbb hcc hdd ma na Wa
  have tb := K5_branch cell N IH m hN ha hc hb hd hac hab had (Ne.symm hbc) hcd hbd kv ka kc kb
    kd hvv hva hvc hvb hvd wac wbd wab wad wcb wcd haa hcc hbb hdd mb nb Wb
  have tc := K5_branch cell N IH m hN ha hd hb hc had hab hac (Ne.symm hbd) (Ne.symm hcd) hbc
    kv ka kd kb kc hvv hva hvd hvb hvc wad wbc wab wac wdb wdc haa hdd hbb hcc mc nc Wc
  have hs10 : ((eo cell ma : ℝ) + eo cell mb + eo cell mc) * cs ^ 10
      = 8 * eo cell m * cs ^ 10 := by
    rw [hsumR]
  have h24 := cs_pow
  have h1 : (eo cell m : ℝ) * cs ^ 10 ≤ Psi (sz cell) (Wof cell m) * 24 := by
    linarith
  rw [h24] at h1
  linarith

end OMAEO

namespace OMAEO

open Finset

variable {V H : Type}

/-! ### numeric facts -/

theorem cs4_lo : (3565 / 1000 : ℝ) < cs ^ 4 := by
  have h := pow_lt_pow_left₀ cs_lo (by norm_num) (show (4 : ℕ) ≠ 0 by norm_num)
  have h2 : (3565 / 1000 : ℝ) < (13741 / 10000 : ℝ) ^ 4 := by norm_num
  linarith

theorem cs6_lo : (673 / 100 : ℝ) < cs ^ 6 := by
  have h := pow_lt_pow_left₀ cs_lo (by norm_num) (show (6 : ℕ) ≠ 0 by norm_num)
  have h2 : (673 / 100 : ℝ) < (13741 / 10000 : ℝ) ^ 6 := by norm_num
  linarith

theorem cs8_lo : (127 / 10 : ℝ) < cs ^ 8 := by
  have h := pow_lt_pow_left₀ cs_lo (by norm_num) (show (8 : ℕ) ≠ 0 by norm_num)
  have h2 : (127 / 10 : ℝ) < (13741 / 10000 : ℝ) ^ 8 := by norm_num
  linarith

theorem ec_prod_bound (x y : ℕ) (h : x + y ≤ 2) (hn : ¬ (x = 1 ∧ y = 1)) :
    ec 4 4 (x + 1) * ec 4 4 (y + 1) ≤ 77 / 64 * (ec 4 4 x * ec 4 4 y) := by
  have hcases : (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 0)
      ∨ (x = 0 ∧ y = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [ec44_val]

theorem ec_prod_one : ec 4 4 (1 + 1) * ec 4 4 (1 + 1) ≤ 64 / 49 * (ec 4 4 1 * ec 4 4 1) := by
  norm_num [ec44_val]

theorem row3 [Fintype V] [DecidableEq V] [Fintype H] (cell : H → V) (m : Mat H) {x y z w : V}
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    Wof cell m x y + (Wof cell m x z + Wof cell m x w) ≤ sz cell x := by
  have := Finset.sum_le_sum_of_subset (f := fun b => Wof cell m x b)
    (Finset.subset_univ {y, z, w})
  rw [Finset.sum_insert (by simp [hyz, hyw]), Finset.sum_pair hzw, Wof_row] at this
  exact this

/-! ### the base case: everything is self-matched -/

theorem dead_bound [Fintype V] [LinearOrder V] [Fintype H] [DecidableEq H] (cell : H → V)
    (hsz : ∀ v, sz cell v = 0 ∨ sz cell v = 2 ∨ sz cell v = 4) (m : Mat H)
    (h0 : nsm cell m = 0) : (eo cell m : ℝ) ≤ Psi (sz cell) (Wof cell m) := by
  have hself : ∀ h : H, cell (m.f h) = cell h := by
    intro h
    by_contra hne
    have hmem : h ∈ univ.filter (fun h : H => cell (m.f h) ≠ cell h) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hne⟩
    unfold nsm at h0
    rw [Finset.card_eq_zero] at h0
    rw [h0] at hmem
    exact absurd hmem (Finset.notMem_empty h)
  have Wdiag : ∀ a, Wof cell m a a = sz cell a := by
    intro a
    unfold Wof sz
    congr 1
    apply Finset.filter_congr
    intro h _
    constructor
    · exact fun hh => hh.1
    · intro hh
      exact ⟨hh, by rw [hself h, hh]⟩
  have Woff : ∀ a b, a ≠ b → Wof cell m a b = 0 := by
    intro a b hab
    unfold Wof
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro h _ hh
    apply hab
    rw [← hh.1, ← hh.2, hself h]
  have hdg : ∀ a, dg (sz cell a) (Wof cell m a a) = (2 : ℝ) ^ (sz cell a / 2) := by
    intro a
    rw [Wdiag a]
    rcases hsz a with h | h | h
    · rw [h]
      simp [dg]
    · rw [h, dg_22]
      norm_num
    · rw [h, dg_44]
      norm_num
  have hpair : ∏ p : V × V, (if p.1 < p.2 then ec (sz cell p.1) (sz cell p.2)
      (Wof cell m p.1 p.2) else 1) = 1 := by
    apply Finset.prod_eq_one
    intro p _
    by_cases hlt : p.1 < p.2
    · rw [if_pos hlt, Woff p.1 p.2 (ne_of_lt hlt), ec_0]
    · rw [if_neg hlt]
  have hPsi : Psi (sz cell) (Wof cell m) = (2 : ℝ) ^ (∑ a, sz cell a / 2) := by
    unfold Psi
    rw [hpair, mul_one, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl (fun a _ => hdg a)
  have hcard : Fintype.card H = 2 * ∑ a, sz cell a / 2 := by
    rw [← sum_sz cell, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rcases hsz a with h | h | h <;> omega
  have hle := eo_le_pow cell m _ hcard
  rw [hPsi]
  exact_mod_cast hle

/-! ### the main induction -/

theorem main_bound [Fintype V] [LinearOrder V] [Fintype H] [DecidableEq H] (cell : H → V)
    (hsz : ∀ v, sz cell v = 0 ∨ sz cell v = 2 ∨ sz cell v = 4) :
    ∀ (N : ℕ) (m : Mat H), nsm cell m ≤ N →
      (eo cell m : ℝ) ≤ Psi (sz cell) (Wof cell m) := by
  intro N
  induction N with
  | zero =>
    intro m hm
    exact dead_bound cell hsz m (by omega)
  | succ N ih =>
    intro m hm
    have IH : ∀ m' : Mat H, nsm cell m' < N + 1 →
        (eo cell m' : ℝ) ≤ Psi (sz cell) (Wof cell m') := fun m' h => ih m' (by omega)
    by_cases h0 : nsm cell m = 0
    · exact dead_bound cell hsz m h0
    by_cases hA : ∃ c, sz cell c = 2 ∧ Wof cell m c c = 0
    · obtain ⟨c, h1, h2⟩ := hA
      exact rule_strand cell hsz (N + 1) IH m hm c (Or.inl ⟨h1, h2⟩)
    by_cases hB : ∃ c, sz cell c = 4 ∧ Wof cell m c c = 2
    · obtain ⟨c, h1, h2⟩ := hB
      exact rule_strand cell hsz (N + 1) IH m hm c (Or.inr ⟨h1, h2⟩)
    have hC2 : ∀ c, sz cell c = 2 → Wof cell m c c ≠ 0 := fun c h1 h2 => hA ⟨c, h1, h2⟩
    have hC4 : ∀ c, sz cell c = 4 → Wof cell m c c ≠ 2 := fun c h1 h2 => hB ⟨c, h1, h2⟩
    have L : ∀ {x y : V}, x ≠ y → 1 ≤ Wof cell m x y →
        sz cell x = 4 ∧ Wof cell m x x = 0 :=
      fun hxy hw => live4 cell m hsz hC2 hC4 hxy hw
    have hsym := Wof_symm cell m
    have hP := Psi_pos (sz cell) (Wof cell m)
    have hcs := cs_pos
    -- a quadruple edge
    by_cases h4 : ∃ a b, a ≠ b ∧ Wof cell m a b = 4
    · obtain ⟨a, b, hab, w⟩ := h4
      obtain ⟨ka, haa⟩ := L hab (by omega)
      obtain ⟨kb, hbb⟩ := L (Ne.symm hab) (by rw [hsym]; omega)
      have q := rule_quad cell (N + 1) IH m hm (Ne.symm hab) ka kb haa hbb w
      have hn := cs4_lo
      have h2 : Psi (sz cell) (Wof cell m) * 60 ≤ Psi (sz cell) (Wof cell m) * (17 * cs ^ 4) :=
        mul_le_mul_of_nonneg_left (by linarith) hP.le
      exact le_of_mul_le_mul_right (q.trans h2) (by positivity)
    -- a triple edge
    by_cases h3 : ∃ a b, a ≠ b ∧ Wof cell m a b = 3
    · obtain ⟨a, b, hab, w⟩ := h3
      obtain ⟨ka, haa⟩ := L hab (by omega)
      obtain ⟨kb, hbb⟩ := L (Ne.symm hab) (by rw [hsym]; omega)
      obtain ⟨c, hcS, hc1⟩ := exists_more cell m a {a, b} (by
        rw [Finset.sum_pair hab, haa, w, ka]
        norm_num)
      have hca : c ≠ a := by
        intro e; apply hcS; rw [e]; simp
      have hcb : c ≠ b := by
        intro e; apply hcS; rw [e]; simp
      obtain ⟨kc, -⟩ := L hca (by rw [hsym]; exact hc1)
      have hac : Wof cell m a c = 1 := by
        have := row2 cell m (x := a) (y := b) (z := c) (Ne.symm hcb)
        omega
      have hbc : Wof cell m b c ≤ 1 := by
        have h1 := row2 cell m (x := b) (y := a) (z := c) (Ne.symm hca)
        have h2 := hsym b a
        omega
      exact rule_tri cell (N + 1) IH m hm (Ne.symm hab) hca hcb ka kb kc haa hbb w hac hbc
    have hle2 : ∀ x y, x ≠ y → Wof cell m x y ≤ 2 := by
      intro x y hxy
      have h1 := Wof_le_sz cell m x y
      have h2 := hsz x
      have h3' : Wof cell m x y ≠ 3 := fun e => h3 ⟨x, y, hxy, e⟩
      have h4' : Wof cell m x y ≠ 4 := fun e => h4 ⟨x, y, hxy, e⟩
      omega
    -- a double edge
    by_cases h2 : ∃ u v, u ≠ v ∧ Wof cell m u v = 2
    · obtain ⟨u, v, huv, w⟩ := h2
      obtain ⟨ku, huu⟩ := L huv (by omega)
      obtain ⟨kv, hvv⟩ := L (Ne.symm huv) (by rw [hsym]; omega)
      obtain ⟨a, haS, ha1⟩ := exists_more cell m u {u, v} (by
        rw [Finset.sum_pair huv, huu, w, ku]
        norm_num)
      have hau : a ≠ u := by
        intro e; apply haS; rw [e]; simp
      have hav : a ≠ v := by
        intro e; apply haS; rw [e]; simp
      obtain ⟨ka, haa⟩ := L hau (by rw [hsym]; exact ha1)
      by_cases hua2 : Wof cell m u a = 2
      · by_cases hva2 : Wof cell m v a = 2
        · have q := rule_K3 cell (N + 1) IH m hm (Ne.symm huv) hau hav ku kv ka huu hvv haa w
            hua2 hva2
          have hn := cs6_lo
          have h2 : Psi (sz cell) (Wof cell m) * 1715
              ≤ Psi (sz cell) (Wof cell m) * (256 * cs ^ 6) :=
            mul_le_mul_of_nonneg_left (by linarith) hP.le
          exact le_of_mul_le_mul_right (q.trans h2) (by positivity)
        · have hva : Wof cell m v a ≤ 1 := by
            have := hle2 v a (Ne.symm hav)
            omega
          exact rule_dbl2 cell (N + 1) IH m hm (Ne.symm huv) hau hav ku kv ka huu hvv haa w
            hua2 hva
      · have hua : Wof cell m u a = 1 := by
          have := hle2 u a (Ne.symm hau)
          omega
        obtain ⟨b, hbS, hb1⟩ := exists_more cell m u {u, v, a} (by
          rw [Finset.sum_insert (by simp [huv, Ne.symm hau]), Finset.sum_pair (Ne.symm hav),
            huu, w, hua, ku]
          norm_num)
        have hbu : b ≠ u := by
          intro e; apply hbS; rw [e]; simp
        have hbv : b ≠ v := by
          intro e; apply hbS; rw [e]; simp
        have hba : b ≠ a := by
          intro e; apply hbS; rw [e]; simp
        obtain ⟨kb, hbb⟩ := L hbu (by rw [hsym]; exact hb1)
        have hub : Wof cell m u b = 1 := by
          have := row3 cell m (x := u) (y := v) (z := a) (w := b) (Ne.symm hav) (Ne.symm hbv)
            (Ne.symm hba)
          omega
        have hvrow : Wof cell m v a + Wof cell m v b ≤ 2 := by
          have h1 := row3 cell m (x := v) (y := u) (z := a) (w := b) (Ne.symm hau) (Ne.symm hbu)
            (Ne.symm hba)
          have h2 := hsym v u
          omega
        have hc3 := cs_cu_lo
        have hch := cs_hi
        by_cases h11 : Wof cell m v a = 1 ∧ Wof cell m v b = 1
        · by_cases hab2 : Wof cell m a b = 2
          · have q := rule_K4 cell (N + 1) IH m hm (Ne.symm huv) hau hbu hav hbv (Ne.symm hba)
              ku kv ka kb huu hvv haa hbb w hua hub h11.1 h11.2 hab2
            have hn := cs8_lo
            have h2 : Psi (sz cell) (Wof cell m) * 49
                ≤ Psi (sz cell) (Wof cell m) * (4 * cs ^ 8) :=
              mul_le_mul_of_nonneg_left (by linarith) hP.le
            exact le_of_mul_le_mul_right (q.trans h2) (by positivity)
          · have hab1 : Wof cell m a b ≤ 1 := by
              have := hle2 a b (Ne.symm hba)
              omega
            exact rule_dbl1 cell (N + 1) IH m hm (Ne.symm huv) hau hbu hav hbv (Ne.symm hba)
              ku kv ka kb huu hvv w hua hub (8 / 7) (64 / 49) (ec44_ratio1 hab1)
              (by rw [h11.1, h11.2]; exact ec_prod_one) (by linarith)
        · exact rule_dbl1 cell (N + 1) IH m hm (Ne.symm huv) hau hbu hav hbv (Ne.symm hba)
            ku kv ka kb huu hvv w hua hub (77 / 64) (77 / 64)
            (ec44_ratio2 (hle2 a b (Ne.symm hba)))
            (ec_prod_bound _ _ hvrow h11) (by linarith)
    -- no multiple edges
    have hle1 : ∀ x y, x ≠ y → Wof cell m x y ≤ 1 := by
      intro x y hxy
      have h1 := hle2 x y hxy
      have h2' : Wof cell m x y ≠ 2 := fun e => h2 ⟨x, y, hxy, e⟩
      omega
    have hne : (univ.filter (fun h : H => cell (m.f h) ≠ cell h)).Nonempty := by
      rw [← Finset.card_pos]
      unfold nsm at h0
      omega
    obtain ⟨h, hh⟩ := hne
    rw [Finset.mem_filter] at hh
    obtain ⟨v, a, hav, hva1⟩ : ∃ v a : V, a ≠ v ∧ 1 ≤ Wof cell m v a := by
      refine ⟨cell h, cell (m.f h), hh.2, ?_⟩
      unfold Wof
      rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
      exact ⟨h, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, rfl, rfl⟩⟩
    obtain ⟨kv, hvv⟩ := L (Ne.symm hav) hva1
    have hva : Wof cell m v a = 1 := by
      have := hle1 v a (Ne.symm hav)
      omega
    obtain ⟨b, hbS, hb1⟩ := exists_more cell m v {v, a} (by
      rw [Finset.sum_pair (Ne.symm hav), hvv, hva, kv]
      norm_num)
    have hbv : b ≠ v := by
      intro e; apply hbS; rw [e]; simp
    have hba : b ≠ a := by
      intro e; apply hbS; rw [e]; simp
    have hvb : Wof cell m v b = 1 := by
      have := hle1 v b (Ne.symm hbv)
      omega
    obtain ⟨c, hcS, hc1⟩ := exists_more cell m v {v, a, b} (by
      rw [Finset.sum_insert (by simp [Ne.symm hav, Ne.symm hbv]), Finset.sum_pair (Ne.symm hba),
        hvv, hva, hvb, kv]
      norm_num)
    have hcv : c ≠ v := by
      intro e; apply hcS; rw [e]; simp
    have hca : c ≠ a := by
      intro e; apply hcS; rw [e]; simp
    have hcb : c ≠ b := by
      intro e; apply hcS; rw [e]; simp
    have hvc : Wof cell m v c = 1 := by
      have := hle1 v c (Ne.symm hcv)
      omega
    obtain ⟨d, hdS, hd1⟩ := exists_more cell m v {v, a, b, c} (by
      rw [Finset.sum_insert (by simp [Ne.symm hav, Ne.symm hbv, Ne.symm hcv]),
        Finset.sum_insert (by simp [Ne.symm hba, Ne.symm hca]), Finset.sum_pair (Ne.symm hcb),
        hvv, hva, hvb, hvc, kv]
      norm_num)
    have hdv : d ≠ v := by
      intro e; apply hdS; rw [e]; simp
    have hda : d ≠ a := by
      intro e; apply hdS; rw [e]; simp
    have hdb : d ≠ b := by
      intro e; apply hdS; rw [e]; simp
    have hdc : d ≠ c := by
      intro e; apply hdS; rw [e]; simp
    have hvd : Wof cell m v d = 1 := by
      have := hle1 v d (Ne.symm hdv)
      omega
    obtain ⟨ka, haa⟩ := L hav (by rw [hsym]; omega)
    obtain ⟨kb, hbb⟩ := L hbv (by rw [hsym]; omega)
    obtain ⟨kc, hcc⟩ := L hcv (by rw [hsym]; omega)
    obtain ⟨kd, hdd⟩ := L hdv (by rw [hsym]; omega)
    have hab : a ≠ b := Ne.symm hba
    have hac : a ≠ c := Ne.symm hca
    have had : a ≠ d := Ne.symm hda
    have hbc : b ≠ c := Ne.symm hcb
    have hbd : b ≠ d := Ne.symm hdb
    have hcd : c ≠ d := Ne.symm hdc
    by_cases e1 : Wof cell m a b = 0
    · exact rule_simple cell (N + 1) IH m hm hav hbv hcv hdv hab hac had hbc hbd hcd
        kv ka kb kc kd hvv hva hvb hvc hvd e1 (hle1 c d hcd) (hle1 a c hac) (hle1 b d hbd)
        (hle1 a d had) (hle1 b c hbc)
    by_cases e2 : Wof cell m a c = 0
    · exact rule_simple cell (N + 1) IH m hm hav hcv hbv hdv hac hab had hcb hcd hbd
        kv ka kc kb kd hvv hva hvc hvb hvd e2 (hle1 b d hbd) (hle1 a b hab) (hle1 c d hcd)
        (hle1 a d had) (hle1 c b hcb)
    by_cases e3 : Wof cell m a d = 0
    · exact rule_simple cell (N + 1) IH m hm hav hdv hbv hcv had hab hac hdb hdc hbc
        kv ka kd kb kc hvv hva hvd hvb hvc e3 (hle1 b c hbc) (hle1 a b hab) (hle1 d c hdc)
        (hle1 a c hac) (hle1 d b hdb)
    by_cases e4 : Wof cell m b c = 0
    · exact rule_simple cell (N + 1) IH m hm hbv hcv hav hdv hbc hba hbd hca hcd had
        kv kb kc ka kd hvv hvb hvc hva hvd e4 (hle1 a d had) (hle1 b a hba) (hle1 c d hcd)
        (hle1 b d hbd) (hle1 c a hca)
    by_cases e5 : Wof cell m b d = 0
    · exact rule_simple cell (N + 1) IH m hm hbv hdv hav hcv hbd hba hbc hda hdc hac
        kv kb kd ka kc hvv hvb hvd hva hvc e5 (hle1 a c hac) (hle1 b a hba) (hle1 d c hdc)
        (hle1 b c hbc) (hle1 d a hda)
    by_cases e6 : Wof cell m c d = 0
    · exact rule_simple cell (N + 1) IH m hm hcv hdv hav hbv hcd hca hcb hda hdb hab
        kv kc kd ka kb hvv hvc hvd hva hvb e6 (hle1 a b hab) (hle1 c a hca) (hle1 d b hdb)
        (hle1 c b hcb) (hle1 d a hda)
    have w1 := hle1 a b hab
    have w2 := hle1 a c hac
    have w3 := hle1 a d had
    have w4 := hle1 b c hbc
    have w5 := hle1 b d hbd
    have w6 := hle1 c d hcd
    exact rule_K5 cell (N + 1) IH m hm hav hbv hcv hdv hab hac had hbc hbd hcd kv ka kb kc kd
      hvv haa hbb hcc hdd hva hvb hvc hvd (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)

end OMAEO

namespace OMAEO

open Finset

variable {V : Type}

/-! ### explicit Eulerian orientations of small complete graphs -/

def KD (n c : ℕ) (i j : Fin n) : Bool :=
  if i < j then c.testBit (n * i + j) else if j < i then !c.testBit (n * j + i) else false

theorem KD_orient (n c : ℕ) (v w : Fin n) :
    KD n c v w = true ↔ (⊤ : SimpleGraph (Fin n)).Adj v w ∧ KD n c w v = false := by
  rcases lt_trichotomy v w with h | h | h
  · simp [KD, h, lt_asymm h, ne_of_lt h]
  · subst h
    simp [KD]
  · simp [KD, h, lt_asymm h, ne_of_gt h]

def K5codes : List ℕ :=
  [536, 786, 8724, 8850, 16536, 16660, 16786, 16908, 17034, 17158, 24724, 25222, 524568, 525066,
    532632, 532756, 532882, 533004, 533130, 533254, 540940, 541066, 549004, 549254]

def K5G (D : Fin 5 → Fin 5 → Bool) : ℕ :=
  (if D 0 1 then 2 ^ 1 else 0) + (if D 0 2 then 2 ^ 2 else 0) + (if D 0 3 then 2 ^ 3 else 0)
    + (if D 0 4 then 2 ^ 4 else 0) + (if D 1 2 then 2 ^ 7 else 0) + (if D 1 3 then 2 ^ 8 else 0)
    + (if D 1 4 then 2 ^ 9 else 0) + (if D 2 3 then 2 ^ 13 else 0)
    + (if D 2 4 then 2 ^ 14 else 0) + (if D 3 4 then 2 ^ 19 else 0)

set_option maxRecDepth 100000 in
theorem K5_bal : ∀ k : Fin 24, ∀ v : Fin 5,
    (univ.filter (fun w : Fin 5 => KD 5 (K5codes.getD k.val 0) v w = true)).card
      = (univ.filter (fun w : Fin 5 => KD 5 (K5codes.getD k.val 0) w v = true)).card := by
  decide

set_option maxRecDepth 100000 in
theorem K5_dec : ∀ k : Fin 24, K5G (KD 5 (K5codes.getD k.val 0)) = K5codes.getD k.val 0 := by
  decide

set_option maxRecDepth 100000 in
theorem K5_inj : ∀ a b : Fin 24, K5codes.getD a.val 0 = K5codes.getD b.val 0 → a = b := by
  decide

theorem K5_E : ∀ k : Fin 24, OMA.S_arxiv_2611_29726.IsEulerianOrientation
    (⊤ : SimpleGraph (Fin 5)) (KD 5 (K5codes.getD k.val 0)) := by
  intro k
  constructor
  · exact fun v w => KD_orient 5 _ v w
  · intro v
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact K5_bal k v

theorem K5_fi : Function.Injective (fun k : Fin 24 =>
    (⟨KD 5 (K5codes.getD k.val 0), K5_E k⟩ : {D : Fin 5 → Fin 5 → Bool //
      OMA.S_arxiv_2611_29726.IsEulerianOrientation (⊤ : SimpleGraph (Fin 5)) D})) := by
  intro a b hab
  simp only [Subtype.mk.injEq] at hab
  have h1 := congrArg K5G hab
  exact K5_inj a b ((K5_dec a).symm.trans (h1.trans (K5_dec b)))

theorem K5_ge : 24 ≤ OMA.S_arxiv_2611_29726.orientationCount (⊤ : SimpleGraph (Fin 5)) := by
  have h := Nat.card_le_card_of_injective _ K5_fi
  rw [Nat.card_fin] at h
  exact h

theorem K3_bal : ∀ k : Fin 2, ∀ v : Fin 3,
    (univ.filter (fun w : Fin 3 => KD 3 ([4, 34].getD k.val 0) v w = true)).card
      = (univ.filter (fun w : Fin 3 => KD 3 ([4, 34].getD k.val 0) w v = true)).card := by
  decide

theorem K3_dec : ∀ k : Fin 2,
    (if KD 3 ([4, 34].getD k.val 0) 0 1 = true then 1 else 0) = k.val := by
  decide

theorem K3_ge : 2 ≤ OMA.S_arxiv_2611_29726.orientationCount (⊤ : SimpleGraph (Fin 3)) := by
  have hE : ∀ k : Fin 2, OMA.S_arxiv_2611_29726.IsEulerianOrientation
      (⊤ : SimpleGraph (Fin 3)) (KD 3 ([4, 34].getD k.val 0)) := by
    intro k
    constructor
    · exact fun v w => KD_orient 3 _ v w
    · intro v
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact K3_bal k v
  have hf : Function.Injective (fun k : Fin 2 =>
      (⟨KD 3 ([4, 34].getD k.val 0), hE k⟩ : {D : Fin 3 → Fin 3 → Bool //
        OMA.S_arxiv_2611_29726.IsEulerianOrientation (⊤ : SimpleGraph (Fin 3)) D})) := by
    intro a b hab
    apply Fin.ext
    rw [← K3_dec a, ← K3_dec b]
    exact congrArg (fun x : {D : Fin 3 → Fin 3 → Bool //
      OMA.S_arxiv_2611_29726.IsEulerianOrientation (⊤ : SimpleGraph (Fin 3)) D} =>
      if x.1 0 1 = true then 1 else 0) hab
  have := Nat.card_le_card_of_injective _ hf
  rwa [Nat.card_fin] at this

theorem K1_ge : 1 ≤ OMA.S_arxiv_2611_29726.orientationCount (⊤ : SimpleGraph (Fin 1)) := by
  have hE : OMA.S_arxiv_2611_29726.IsEulerianOrientation
      (⊤ : SimpleGraph (Fin 1)) (KD 1 0) := by
    constructor
    · exact fun v w => KD_orient 1 _ v w
    · intro v
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      revert v
      decide
  have hne : Nonempty {D : Fin 1 → Fin 1 → Bool //
      OMA.S_arxiv_2611_29726.IsEulerianOrientation (⊤ : SimpleGraph (Fin 1)) D} := ⟨⟨_, hE⟩⟩
  exact Nat.card_pos

/-! ### the dart model of a simple graph -/

abbrev Dt (G : SimpleGraph V) : Type := {p : V × V // G.Adj p.1 p.2}

def dcell (G : SimpleGraph V) : Dt G → V := fun h => h.1.1

def dmat (G : SimpleGraph V) : Mat (Dt G) where
  f := fun h => ⟨(h.1.2, h.1.1), h.2.symm⟩
  inv := fun _ => rfl
  nf := fun h e => G.ne_of_adj h.2 (congrArg (fun x : Dt G => x.1.2) e)

theorem sz_bridge [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    sz (dcell G) v = OMA.S_arxiv_2611_29726.degree G v := by
  have hd : OMA.S_arxiv_2611_29726.degree G v = (univ.filter (fun w : V => G.Adj v w)).card := by
    unfold OMA.S_arxiv_2611_29726.degree
    show Nat.card {w : V // G.Adj v w} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hd]
  unfold sz
  apply Finset.card_bij (fun h _ => h.1.2)
  · intro h hh
    rw [Finset.mem_filter] at hh ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h2 := h.2
    have h1 : h.1.1 = v := hh.2
    rw [h1] at h2
    exact h2
  · intro h1 h1' h2 h2' e
    rw [Finset.mem_filter] at h1' h2'
    have a1 : h1.1.1 = v := h1'.2
    have a2 : h2.1.1 = v := h2'.2
    apply Subtype.ext
    apply Prod.ext
    · rw [a1, a2]
    · exact e
  · intro w hw
    rw [Finset.mem_filter] at hw
    exact ⟨⟨(v, w), hw.2⟩, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, rfl⟩, rfl⟩

theorem W0_le_one [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) : Wof (dcell G) (dmat G) a b ≤ 1 := by
  unfold Wof
  rw [Finset.card_le_one]
  intro x hx y hy
  rw [Finset.mem_filter] at hx hy
  have x1 : x.1.1 = a := hx.2.1
  have x2 : x.1.2 = b := hx.2.2
  have y1 : y.1.1 = a := hy.2.1
  have y2 : y.1.2 = b := hy.2.2
  apply Subtype.ext
  apply Prod.ext
  · rw [x1, y1]
  · rw [x2, y2]

theorem W0_diag [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    Wof (dcell G) (dmat G) a a = 0 := by
  unfold Wof
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx
  have x1 : x.1.1 = a := hx.1
  have x2 : x.1.2 = a := hx.2
  exact G.ne_of_adj x.2 (x1.trans x2.symm)

theorem ec_le1 {k1 k2 w : ℕ} (h : w ≤ 1) : ec k1 k2 w = 1 := by
  unfold ec
  rw [if_pos h]

theorem psi0 [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Psi (sz (dcell G)) (Wof (dcell G) (dmat G)) = ∏ a, dg (sz (dcell G) a) 0 := by
  unfold Psi
  have hpair : ∏ p : V × V, (if p.1 < p.2 then ec (sz (dcell G) p.1) (sz (dcell G) p.2)
      (Wof (dcell G) (dmat G) p.1 p.2) else 1) = 1 := by
    apply Finset.prod_eq_one
    intro p _
    by_cases hlt : p.1 < p.2
    · rw [if_pos hlt, ec_le1 (W0_le_one G _ _)]
    · rw [if_neg hlt]
  rw [hpair, mul_one]
  apply Finset.prod_congr rfl
  intro a _
  rw [W0_diag]

theorem pt_bridge (G : SimpleGraph V) (D : V → V → Bool)
    (h1 : ∀ v w, D v w = true ↔ G.Adj v w ∧ D w v = false) (v w : V) [Decidable (G.Adj v w)] :
    (if G.Adj v w then sg (D v w) else 0)
      = (if D v w = true then (1 : ℤ) else 0) - (if D w v = true then 1 else 0) := by
  by_cases hadj : G.Adj v w
  · rw [if_pos hadj]
    have key : ∀ a b : Bool, (a = true ↔ b = false) →
        sg a = (if a = true then (1 : ℤ) else 0) - (if b = true then 1 else 0) := by decide
    exact key _ _ ⟨fun h => ((h1 v w).mp h).2, fun h => (h1 v w).mpr ⟨hadj, h⟩⟩
  · rw [if_neg hadj]
    have e1 : D v w = false := by
      cases hval : D v w
      · rfl
      · exact absurd ((h1 v w).mp hval).1 hadj
    have e2 : D w v = false := by
      cases hval : D w v
      · rfl
      · exact absurd ((h1 w v).mp hval).1.symm hadj
    rw [e1, e2]
    simp

theorem bal_bridge [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : V → V → Bool) (h1 : ∀ v w, D v w = true ↔ G.Adj v w ∧ D w v = false) (v : V) :
    ∑ h : Dt G, (if dcell G h = v then sg (D h.1.1 h.1.2) else 0)
      = ((univ.filter (fun w : V => D v w = true)).card : ℤ)
        - ((univ.filter (fun w : V => D w v = true)).card : ℤ) := by
  have s1 : ∑ h : Dt G, (if dcell G h = v then sg (D h.1.1 h.1.2) else 0)
      = ∑ p ∈ univ.filter (fun p : V × V => G.Adj p.1 p.2),
          (if p.1 = v then sg (D p.1 p.2) else 0) :=
    (Finset.sum_subtype (univ.filter (fun p : V × V => G.Adj p.1 p.2)) (fun p => by simp)
      (fun p => if p.1 = v then sg (D p.1 p.2) else 0)).symm
  rw [s1, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single v]
  · have s4 : ∑ w : V, (if G.Adj v w then (if v = v then sg (D v w) else 0) else 0)
        = ∑ w : V, ((if D v w = true then (1 : ℤ) else 0) - (if D w v = true then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [if_pos rfl]
      exact pt_bridge G D h1 v w
    rw [s4, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro w _
    rw [if_neg ha, ite_self]
  · intro h
    exact absurd (Finset.mem_univ v) h

theorem eo_of_euler [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : V → V → Bool) (hD : OMA.S_arxiv_2611_29726.IsEulerianOrientation G D) :
    IsEO (dcell G) (dmat G) (fun h : Dt G => D h.1.1 h.1.2) := by
  constructor
  · intro h
    show D h.1.2 h.1.1 = !D h.1.1 h.1.2
    have key : ∀ a b : Bool, (a = true ↔ b = false) → b = !a := by decide
    exact key _ _ ⟨fun e => ((hD.1 h.1.1 h.1.2).mp e).2, fun e => (hD.1 h.1.1 h.1.2).mpr ⟨h.2, e⟩⟩
  · intro v
    rw [bal_bridge G D hD.1 v]
    have hb := hD.2 v
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at hb
    rw [hb]
    simp

theorem euler_of_eo [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Dt G → Bool) (hσ : IsEO (dcell G) (dmat G) σ) :
    OMA.S_arxiv_2611_29726.IsEulerianOrientation G
      (fun v w => if hvw : G.Adj v w then σ ⟨(v, w), hvw⟩ else false) := by
  have h1 : ∀ v w, (if hvw : G.Adj v w then σ ⟨(v, w), hvw⟩ else false) = true ↔
      G.Adj v w ∧ (if hwv : G.Adj w v then σ ⟨(w, v), hwv⟩ else false) = false := by
    intro v w
    by_cases hadj : G.Adj v w
    · rw [dif_pos hadj, dif_pos hadj.symm]
      have h2 : σ ⟨(w, v), hadj.symm⟩ = !σ ⟨(v, w), hadj⟩ := hσ.1 ⟨(v, w), hadj⟩
      rw [h2]
      simp [hadj]
    · rw [dif_neg hadj]
      simp [hadj]
  refine ⟨h1, fun v => ?_⟩
  have hb := hσ.2 v
  have e : ∀ h : Dt G,
      (if hvw : G.Adj h.1.1 h.1.2 then σ ⟨(h.1.1, h.1.2), hvw⟩ else false) = σ h :=
    fun h => by rw [dif_pos h.2]
  have hb' := bal_bridge G _ h1 v
  simp only [e] at hb'
  rw [hb] at hb'
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  omega

theorem count_bridge [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    OMA.S_arxiv_2611_29726.orientationCount G = eo (dcell G) (dmat G) := by
  unfold OMA.S_arxiv_2611_29726.orientationCount eo
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact
    { toFun := fun D => ⟨fun h : Dt G => D.1 h.1.1 h.1.2, eo_of_euler G D.1 D.2⟩
      invFun := fun σ => ⟨fun v w => if hvw : G.Adj v w then σ.1 ⟨(v, w), hvw⟩ else false,
        euler_of_eo G σ.1 σ.2⟩
      left_inv := by
        rintro ⟨D, hD⟩
        apply Subtype.ext
        funext v w
        by_cases hadj : G.Adj v w
        · simp [hadj]
        · have e1 : D v w = false := by
            cases hval : D v w
            · rfl
            · exact absurd ((hD.1 v w).mp hval).1 hadj
          simp [hadj, e1]
      right_inv := by
        rintro ⟨σ, hσ⟩
        apply Subtype.ext
        funext h
        simp [h.2] }

/-! ### the three local factors of the right-hand side -/

theorem term4 : dg 4 0 ≤
    ((OMA.S_arxiv_2611_29726.orientationCount (⊤ : SimpleGraph (Fin (4 + 1))) : ℕ) : ℝ)
      ^ (1 / (((4 : ℕ) : ℝ) + 1)) := by
  have h24 : (24 : ℝ) ≤
      ((OMA.S_arxiv_2611_29726.orientationCount (⊤ : SimpleGraph (Fin (4 + 1))) : ℕ) : ℝ) := by
    exact_mod_cast K5_ge
  have e : dg 4 0 = (24 : ℝ) ^ (1 / (((4 : ℕ) : ℝ) + 1)) := by
    rw [dg_40]
    unfold cs
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [e]
  exact Real.rpow_le_rpow (by norm_num) h24 (by norm_num)

theorem term2 : dg 2 0 ≤
    ((OMA.S_arxiv_2611_29726.orientationCount (⊤ : SimpleGraph (Fin (2 + 1))) : ℕ) : ℝ)
      ^ (1 / (((2 : ℕ) : ℝ) + 1)) := by
  have h2 : (2 : ℝ) ≤
      ((OMA.S_arxiv_2611_29726.orientationCount (⊤ : SimpleGraph (Fin (2 + 1))) : ℕ) : ℝ) := by
    exact_mod_cast K3_ge
  have e : dg 2 0 = (2 : ℝ) ^ (1 / (((2 : ℕ) : ℝ) + 1)) := by
    rw [dg_20]
    unfold cr
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [e]
  exact Real.rpow_le_rpow (by norm_num) h2 (by norm_num)

theorem term0 : dg 0 0 ≤
    ((OMA.S_arxiv_2611_29726.orientationCount (⊤ : SimpleGraph (Fin (0 + 1))) : ℕ) : ℝ)
      ^ (1 / (((0 : ℕ) : ℝ) + 1)) := by
  have h1 : (1 : ℝ) ≤
      ((OMA.S_arxiv_2611_29726.orientationCount (⊤ : SimpleGraph (Fin (0 + 1))) : ℕ) : ℝ) := by
    exact_mod_cast K1_ge
  have e : (1 / (((0 : ℕ) : ℝ) + 1)) = 1 := by norm_num
  have d : dg 0 0 = 1 := by simp [dg]
  rw [e, Real.rpow_one, d]
  exact h1

end OMAEO

theorem OMA.solution : OMA.R_arxiv_2611_29726_R1.H1 := by
  unfold OMA.R_arxiv_2611_29726_R1.H1
  intro n G _ heven hle4 _
  classical
  have hszeq : ∀ v, OMAEO.sz (OMAEO.dcell G) v = OMA.S_arxiv_2611_29726.degree G v :=
    fun v => OMAEO.sz_bridge G v
  have hdeg : ∀ v, OMA.S_arxiv_2611_29726.degree G v = 0 ∨
      OMA.S_arxiv_2611_29726.degree G v = 2 ∨ OMA.S_arxiv_2611_29726.degree G v = 4 := by
    intro v
    obtain ⟨k, hk⟩ := heven v
    have := hle4 v
    omega
  have hsz : ∀ v, OMAEO.sz (OMAEO.dcell G) v = 0 ∨ OMAEO.sz (OMAEO.dcell G) v = 2 ∨
      OMAEO.sz (OMAEO.dcell G) v = 4 := by
    intro v
    rw [hszeq]
    exact hdeg v
  have hmain := OMAEO.main_bound (OMAEO.dcell G) hsz _ (OMAEO.dmat G) le_rfl
  rw [← OMAEO.count_bridge G, OMAEO.psi0 G] at hmain
  refine hmain.trans ?_
  apply Finset.prod_le_prod
  · intro v _
    exact (OMAEO.dg_pos _ _).le
  · intro v _
    rw [hszeq v]
    rcases hdeg v with h | h | h
    · rw [h]
      exact OMAEO.term0
    · rw [h]
      exact OMAEO.term2
    · rw [h]
      exact OMAEO.term4
