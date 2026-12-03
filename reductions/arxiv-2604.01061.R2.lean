import OMAStatements.S_arxiv_2604_01061
import Mathlib

namespace OMA.R_arxiv_2604_01061_R2

open OMA.S_arxiv_2604_01061

private abbrev Vertex (n : ℕ) := Fin n → Bool

private def mix {n : ℕ} (x y : Vertex n) (k : ℕ) : Vertex n :=
  fun i => if i.val < k then y i else x i

private theorem find_cut {n : ℕ} {S : Finset (Vertex (n+1))}
    {x y : Vertex (n+1)} (hx : x ∈ S) (hy : y ∉ S) :
    ∃ i : Fin (n+1), mix x y i.val ∈ S ∧ mix x y (i.val+1) ∉ S := by
  classical
  have hlast : mix x y (n+1) = y := by funext j; simp [mix,j.isLt]
  have h : ∃ k : ℕ, mix x y k ∉ S := ⟨n+1,by rwa [hlast]⟩
  let k := Nat.find h
  have hk : mix x y k ∉ S := Nat.find_spec h
  have hle : k ≤ n+1 := Nat.find_min' h (by rwa [hlast])
  have hpos : 0 < k := by
    by_contra! hc
    have hz : k = 0 := by omega
    have hzero : mix x y 0 = x := by funext j; simp [mix]
    exact hk (by rwa [hz,hzero])
  refine ⟨⟨k-1,by omega⟩,?_,?_⟩
  · by_contra hc
    have := Nat.find_min' h hc
    change k ≤ k - 1 at this
    omega
  · simpa [Nat.sub_add_cancel hpos] using hk

open Classical in
private noncomputable def boundary {n : ℕ} (U S : Finset (Vertex n)) :=
  (S ×ˢ (U \ S)).filter fun p => ∃! i : Fin n, p.1 i ≠ p.2 i

private theorem edge_agree {n : ℕ} (x y : Vertex n) {i j : Fin n} (h : j ≠ i) :
    mix x y i.val j = mix x y (i.val+1) j := by
  have h' : j.val ≠ i.val := fun he => h (Fin.ext he)
  simp only [mix]
  split_ifs <;> first | rfl | omega

private theorem encode_cut (n : ℕ) (S : Finset (Vertex (n+1))) :
    S.card * (Finset.univ \ S).card ≤ (boundary Finset.univ S).card * 2^n := by
  classical
  let Outside := (Finset.univ : Finset (Vertex (n+1))) \ S
  let Domain := S × Outside
  let idx (p : Domain) : Fin (n+1) := (find_cut p.1.property (Finset.mem_sdiff.mp p.2.property).2).choose
  have idx_spec (p : Domain) :
      mix p.1.val p.2.val (idx p).val ∈ S ∧ mix p.1.val p.2.val ((idx p).val+1) ∉ S :=
    (find_cut p.1.property (Finset.mem_sdiff.mp p.2.property).2).choose_spec
  let lo (p : Domain) := mix p.1.val p.2.val (idx p).val
  let hi (p : Domain) := mix p.1.val p.2.val ((idx p).val+1)
  have proper (p : Domain) : lo p (idx p) ≠ hi p (idx p) := by
    intro he
    have eqv : lo p = hi p := by
      funext j
      rcases eq_or_ne j (idx p) with rfl | hh
      · exact he
      · exact edge_agree _ _ hh
    have hhi : hi p ∈ S := eqv ▸ (show lo p ∈ S from (idx_spec p).1)
    exact (idx_spec p).2 hhi
  have edge (p : Domain) : (lo p,hi p) ∈ boundary Finset.univ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨(idx_spec p).1,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(idx_spec p).2⟩⟩,
      idx p, proper p,?_⟩
    exact fun j hj => by_contra fun h => hj (edge_agree _ _ h)
  let code (p : Domain) : (boundary Finset.univ S) × Vertex n :=
    (⟨_,edge p⟩,fun j =>
      let k := (idx p).succAbove j
      if k < idx p then p.1.val k else p.2.val k)
  have inj : Function.Injective code := by
    intro p q he
    have el : lo p = lo q := congrArg (fun t : (boundary Finset.univ S) × Vertex n => t.1.val.1) he
    have eh : hi p = hi q := congrArg (fun t : (boundary Finset.univ S) × Vertex n => t.1.val.2) he
    have ei : idx p = idx q := by
      by_contra hn
      have cut := proper p
      rw [el,eh] at cut
      exact cut (edge_agree _ _ hn)
    have ec (j : Fin n) := congrFun (congrArg Prod.snd he) j
    apply Prod.ext <;> apply Subtype.ext <;> funext k
    · by_cases hk : k < idx p
      · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hk.ne
        have hh := ec j
        dsimp only [code] at hh
        simpa only [← ei,if_pos hk] using hh
      · have hh := congrFun el k
        simpa only [lo,mix,← ei,if_neg (show ¬ k.val < (idx p).val from hk)] using hh
    · by_cases hk : idx p < k
      · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hk.ne'
        have hh := ec j
        dsimp only [code] at hh
        simpa only [← ei,if_neg hk.not_gt] using hh
      · have hh := congrFun eh k
        have hle : k.val < (idx p).val+1 := by change ¬ (idx p).val < k.val at hk; omega
        simpa only [hi,mix,← ei,if_pos hle] using hh
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  simpa [Domain,Outside,Fintype.card_fun] using Fintype.card_le_of_injective code inj

/-- Every set of at most half the vertices has at least its cardinality in outgoing cube edges. -/
theorem cube_expansion {n : ℕ} (S : Finset (Vertex n))
    (h : 2 * S.card ≤ (Finset.univ : Finset (Vertex n)).card) :
    S.card ≤ boundaryCard Finset.univ S := by
  classical
  change S.card ≤ (boundary Finset.univ S).card
  cases n with
  | zero =>
    have hc : (Finset.univ : Finset (Vertex 0)).card = 1 := by simp [Vertex]
    omega
  | succ n =>
    have hc : (Finset.univ : Finset (Vertex (n+1))).card = 2^n * 2 := by
      simp [Vertex,pow_succ]
    have ho : 2^n ≤ (Finset.univ \ S).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),hc]
      omega
    exact Nat.le_of_mul_le_mul_right
      ((Nat.mul_le_mul_left S.card ho).trans (encode_cut n S)) (by positivity)

/-- When the normals are independent, every cube vertex is a chamber. -/
theorem chambers_full {d n : ℕ} (normal : Fin n → Fin d → ℝ) (offset : Fin n → ℝ)
    (hg : GeneralPosition normal offset) (hnd : n ≤ d) : chambers normal offset = Finset.univ := by
  classical
  let M : Matrix (Fin n) (Fin d) ℝ := normal
  have hi := hg.1 Finset.univ (by simpa using hnd)
  have hl : LinearIndependent ℝ M.row :=
    hi.comp (fun j : Fin n => ⟨j,Finset.mem_univ j⟩) (fun i j h => congrArg Subtype.val h)
  have hs : Function.Surjective M.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    simpa [Matrix.rank] using hl.rank_matrix
  apply Finset.eq_univ_of_forall
  intro signs
  obtain ⟨x,hx⟩ := hs (fun i => offset i + if signs i then 1 else -1)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,x,?_⟩
  intro i
  have hh := congrFun hx i
  change (∑ j, normal i j * x j) = offset i + (if signs i then 1 else -1) at hh
  unfold affineForm
  rw [hh]
  split <;> simp_all

/-- Some selected chamber has a cube neighbor which is not realized by the arrangement. -/
private def Missing {n : ℕ} (U S : Finset (Vertex n)) : Prop :=
  ∃ x ∈ S, ∃ y : Vertex n, y ∉ U ∧ ∃! i : Fin n, x i ≠ y i

private theorem no_missing_bound {n : ℕ} (U S : Finset (Vertex n))
    (hh : 2*S.card ≤ U.card) (hm : ¬ Missing U S) :
    S.card ≤ boundaryCard U S := by
  classical
  have h := cube_expansion S (hh.trans (Finset.card_le_card (Finset.subset_univ U)))
  apply h.trans
  change (boundary Finset.univ S).card ≤ (boundary U S).card
  apply Finset.card_le_card
  intro p hp
  obtain ⟨he,hi⟩ := Finset.mem_filter.mp hp
  obtain ⟨hs,ht⟩ := Finset.mem_product.mp he
  have hu : p.2 ∈ U := by
    by_contra hc
    exact hm ⟨_,hs,_,hc,hi⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs,
    Finset.mem_sdiff.mpr ⟨hu,(Finset.mem_sdiff.mp ht).2⟩⟩,hi⟩

private theorem binomial_lower {d : ℕ} {k : ℝ} (hk : (d : ℝ)-1 ≤ k) :
    binomialSum k d ≤ binomialSum k (d+1) := by
  rw [binomialSum,binomialSum,Finset.sum_range_succ]
  apply le_add_of_nonneg_right
  unfold realChoose
  apply div_nonneg _ (by positivity)
  apply Finset.prod_nonneg
  intro i hi
  have hh := Finset.mem_range.mp hi
  have hcast : (i : ℝ)+1 ≤ d := by exact_mod_cast hh
  linarith

/-- The arrangement has exactly one more hyperplane than ambient dimensions. -/
def H1 : Prop :=
  ∀ (d n : ℕ), 1 ≤ d → n = d+1 →
    ∀ (normal : Fin n → Fin d → ℝ) (offset : Fin n → ℝ), GeneralPosition normal offset →
      ∀ S : Finset (Fin n → Bool), S ⊆ chambers normal offset →
        2*S.card ≤ (chambers normal offset).card → Missing (chambers normal offset) S →
        ∀ k : ℝ, (d : ℝ)-1 ≤ k → (S.card : ℝ) = binomialSum k (d+1) →
          binomialSum k d ≤ (boundaryCard (chambers normal offset) S : ℝ)

/-- Higher codimension case with an edge leaving the set of realizable signs. -/
def H2 : Prop :=
  ∀ (d n : ℕ), 1 ≤ d → d+1 < n →
    ∀ (normal : Fin n → Fin d → ℝ) (offset : Fin n → ℝ), GeneralPosition normal offset →
      ∀ S : Finset (Fin n → Bool), S ⊆ chambers normal offset →
        2*S.card ≤ (chambers normal offset).card → Missing (chambers normal offset) S →
        ∀ k : ℝ, (d : ℝ)-1 ≤ k → (S.card : ℝ) = binomialSum k (d+1) →
          binomialSum k d ≤ (boundaryCard (chambers normal offset) S : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2604_01061.main := by
  intro h1 h2 d n hd normal offset hg S hs hh k hk he
  by_cases hm : Missing (chambers normal offset) S
  · have hn : d < n := by
      by_contra! hn
      rw [chambers_full normal offset hg hn] at hm
      obtain ⟨x,hx,y,hy,_⟩ := hm
      exact hy (Finset.mem_univ _)
    rcases eq_or_lt_of_le (show d+1 ≤ n by omega) with heq | hlt
    · exact h1 d n hd heq.symm normal offset hg S hs hh hm k hk he
    · exact h2 d n hd hlt normal offset hg S hs hh hm k hk he
  · have hb := no_missing_bound _ _ hh hm
    calc
      binomialSum k d ≤ binomialSum k (d+1) := binomial_lower hk
      _ = S.card := he.symm
      _ ≤ (boundaryCard (chambers normal offset) S : ℝ) := by exact_mod_cast hb

end OMA.R_arxiv_2604_01061_R2
