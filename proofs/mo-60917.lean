import OMAStatements.S_mo_60917
/- References:
David Harris, When is polytope compatible with network flow?, 2011, https://mathoverflow.net/questions/60917
M. Krein and D. Milman, On extreme points of regular convex sets, 1940, https://doi.org/10.4064/sm-9-1-133-138
-/

open Set Filter OMA.S_mo_60917
open scoped BigOperators Topology

namespace Mo60917

-- Parallel unit-capacity arcs give the simplex of convex weights.
lemma parallelFlow {m : ℕ} (x : Fin m → ℝ) :
    x ∈ flow (fun _ : Fin m => (0 : Fin 2)) (fun _ => 1) ![-1,1] (fun _ => 1) ↔
      (∑ e, x e) = 1 ∧ ∀ e, 0 ≤ x e ∧ x e ≤ 1 := by
  change (_ = _ ∧ _) ↔ _
  have h : Matrix.mulVec
      (fun i (_ : Fin m) => (if i = (1 : Fin 2) then 1 else 0 : ℝ) -
        (if i = 0 then 1 else 0)) x = ![-1,1] ↔ (∑ e, x e) = 1 := by
    constructor
    · intro he
      simpa [Matrix.mulVec, dotProduct] using congrFun he (1 : Fin 2)
    · intro he
      funext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib, he]
      · simp [Matrix.mulVec, dotProduct, he]
  exact and_congr_left (fun _ => h)

lemma parallelRepresentation (d m : ℕ) (v : Fin m → Fin d → ℝ) :
    ∃ L : (Fin m → ℝ) →ₗ[ℝ] (Fin d → ℝ),
      L '' flow (fun _ : Fin m => (0 : Fin 2)) (fun _ => 1) ![-1,1] (fun _ => 1) =
        convexHull ℝ (range v) := by
  classical
  let L := Fintype.linearCombination ℝ v
  have hflow :
      flow (fun _ : Fin m => (0 : Fin 2)) (fun _ => 1) ![-1,1] (fun _ => 1) =
        stdSimplex ℝ (Fin m) := by
    ext w
    rw [parallelFlow]
    change (_ = _ ∧ _) ↔ ((∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1)
    constructor
    · exact fun ⟨hs, hw⟩ => ⟨fun i => (hw i).1, hs⟩
    · rintro ⟨hw, hs⟩
      refine ⟨hs, fun i => ⟨hw i, ?_⟩⟩
      rw [← hs]
      exact Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
  refine ⟨L, ?_⟩
  rw [hflow, ← convexHull_rangle_single_eq_stdSimplex ℝ (Fin m),
      LinearMap.image_convexHull, ← Set.range_comp]
  have hv : (L ∘ fun i => Pi.single i (1 : ℝ)) = v := by
    funext e
    change (∑ j, (Pi.single e (1 : ℝ) : Fin m → ℝ) j • v j) = v e
    simp [Pi.single_apply]
  rw [hv]

lemma binaryDigits (d k : ℕ) (hk : k < 2^d) :
    ∃ b : Fin d → ℕ, (∀ i, b i ≤ 1) ∧ (∑ i : Fin d, 2^(i : ℕ) * b i) = k := by
  induction d generalizing k with
  | zero =>
      have : k = 0 := by simpa using hk
      exact ⟨Fin.elim0, fun i => i.elim0, by simp [this]⟩
  | succ d ih =>
      rw [pow_succ] at hk
      by_cases h : k < 2^d
      · obtain ⟨b, hb, hs⟩ := ih k h
        refine ⟨Fin.snoc b 0, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simpa using hb j
        · simpa [Fin.sum_univ_castSucc] using hs
      · obtain ⟨b, hb, hs⟩ := ih (k - 2^d) (by omega)
        refine ⟨Fin.snoc b 1, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simpa using hb j
        · simp [Fin.sum_univ_castSucc, hs]
          omega

lemma cubePoint (d : ℕ) (k : Fin (2^d)) :
    ∃ p ∈ cube d, p.1 = 1 / (((2^d)^2 + k.val : ℕ) : ℝ) ∧
      ∀ a ∈ cube d, ∀ b ∈ cube d, (2 : ℝ)⁻¹ • (a + b) = p → a = p := by
  obtain ⟨bits, hbits, hk⟩ := binaryDigits d k k.isLt
  let C : ℝ := (((2^d)^2 : ℕ) : ℝ)
  let D : ℝ := (((2^d)^2 + k.val : ℕ) : ℝ)
  have hD : 0 < D := by
    dsimp [D]
    positivity
  have hsum : (∑ i : Fin d, (2 : ℝ)^(i : ℕ) * (bits i : ℝ)) = (k.val : ℝ) := by
    exact_mod_cast hk
  let p : ℝ × (Fin d → ℝ) := (1 / D, fun i => (bits i : ℝ) * (1 / D))
  have hval (x : ℝ) :
      C * x + ∑ i : Fin d, (2 : ℝ)^(i : ℕ) * ((bits i : ℝ) * x) = D * x := by
    rw [show D = C + (k.val : ℝ) by simp [D, C], ← hsum, add_mul, Finset.sum_mul]
    simp only [mul_assoc]
  refine ⟨p, ⟨?_, ?_⟩, rfl, ?_⟩
  · intro i
    have hi : (bits i : ℝ) = 0 ∨ (bits i : ℝ) = 1 := by
      have : bits i = 0 ∨ bits i = 1 := by have := hbits i; omega
      exact_mod_cast this
    rcases hi with hi | hi
    · simp [p, hi, le_of_lt hD]
    · simp [p, hi, le_of_lt hD]
  · change C * (1 / D) + ∑ i : Fin d, (2 : ℝ)^(i : ℕ) * ((bits i : ℝ) * (1 / D)) = 1
    rw [hval]
    field_simp
  · intro a ha b hb hab
    obtain ⟨habox, haeq⟩ := ha
    obtain ⟨hbbox, _⟩ := hb
    have hf : (a.1 + b.1) / 2 = 1 / D := by
      have h := congrArg Prod.fst hab
      change (2 : ℝ)⁻¹ * (a.1 + b.1) = 1 / D at h
      linarith only [h]
    have hcoord (i : Fin d) : (a.2 i + b.2 i) / 2 = (bits i : ℝ) * (1 / D) := by
      have h := congrArg (fun x : ℝ × (Fin d → ℝ) => x.2 i) hab
      change (2 : ℝ)⁻¹ * (a.2 i + b.2 i) = (bits i : ℝ) * (1 / D) at h
      linarith only [h]
    have haform (i : Fin d) : a.2 i = (bits i : ℝ) * a.1 := by
      have hi : bits i = 0 ∨ bits i = 1 := by have := hbits i; omega
      rcases hi with hi | hi
      · have hc := hcoord i
        simp only [hi, Nat.cast_zero, zero_mul] at hc ⊢
        linarith only [hc, (habox i).1, (hbbox i).1]
      · have hc := hcoord i
        simp only [hi, Nat.cast_one, one_mul] at hc ⊢
        linarith only [hc, hf, (habox i).2, (hbbox i).2]
    have haf : a.1 = 1 / D := by
      change C * a.1 + ∑ i : Fin d, (2 : ℝ)^(i : ℕ) * a.2 i = 1 at haeq
      simp_rw [haform] at haeq
      rw [hval] at haeq
      exact (eq_div_iff hD.ne').2 (by linarith)
    apply Prod.ext haf
    funext i
    rw [haform, haf]

-- An extreme lift admits no circulation supported on unsaturated arcs.
noncomputable def balance {n m : ℕ} (tail head : Fin m → Fin n) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  Matrix.mulVecLin (fun i e => (if i = head e then 1 else 0 : ℝ) -
    (if i = tail e then 1 else 0))

lemma balance_single {n m : ℕ} (tail head : Fin m → Fin n) (e : Fin m) :
    balance tail head (Pi.single e 1) = Pi.single (head e) 1 - Pi.single (tail e) 1 := by
  funext v
  change (∑ j : Fin m, ((if v = head j then 1 else 0 : ℝ) -
      (if v = tail j then 1 else 0)) * (Pi.single e 1 : Fin m → ℝ) j) =
    (Pi.single (head e) 1 : Fin n → ℝ) v - (Pi.single (tail e) 1 : Fin n → ℝ) v
  simp [Pi.single_apply, mul_ite]

lemma flowLift {n m : ℕ} {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] [T2Space Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]
    (tail head : Fin m → Fin n) (s : Fin n → ℝ) (u : Fin m → ℝ)
    (L : (Fin m → ℝ) →ₗ[ℝ] Y) (p : Y) (hp : p ∈ L '' flow tail head s u)
    (hmid : ∀ a ∈ L '' flow tail head s u, ∀ b ∈ L '' flow tail head s u,
      (2 : ℝ)⁻¹ • (a + b) = p → a = p) :
    ∃ x ∈ flow tail head s u, L x = p ∧
      ∀ w : Fin m → ℝ, balance tail head w = 0 →
        (∀ e, ¬ (0 < x e ∧ x e < u e) → w e = 0) → w = 0 := by
  let B := balance tail head
  let F : Set (Fin m → ℝ) := {x | x ∈ flow tail head s u ∧ L x = p}
  have hF : F = Icc 0 u ∩ (B ⁻¹' {s} ∩ L ⁻¹' {p}) := by
    ext x
    change ((B x = s ∧ ∀ e, 0 ≤ x e ∧ x e ≤ u e) ∧ L x = p) ↔
      ((0 ≤ x ∧ x ≤ u) ∧ B x = s ∧ L x = p)
    constructor
    · rintro ⟨⟨hs, hu⟩, hp⟩
      exact ⟨⟨fun e => (hu e).1, fun e => (hu e).2⟩, hs, hp⟩
    · rintro ⟨⟨h0, hu⟩, hs, hp⟩
      exact ⟨⟨hs, fun e => ⟨h0 e, hu e⟩⟩, hp⟩
  have hc : IsCompact F := by
    rw [hF]
    exact isCompact_Icc.inter_right
      ((isClosed_singleton.preimage B.continuous_of_finiteDimensional).inter
        (isClosed_singleton.preimage L.continuous_of_finiteDimensional))
  obtain ⟨x, hx⟩ := hc.extremePoints_nonempty (show F.Nonempty from hp)
  obtain ⟨hxF, hx⟩ := mem_extremePoints.mp hx
  obtain ⟨hxflow, hxp⟩ := (show x ∈ flow tail head s u ∧ L x = p from hxF)
  obtain ⟨hxs, hxu⟩ := (show B x = s ∧ ∀ e, 0 ≤ x e ∧ x e ≤ u e from hxflow)
  refine ⟨x, hxflow, hxp, fun w hw hwzero => ?_⟩
  have hevent (z : Fin m → ℝ)
      (hz : ∀ e, ¬ (0 < x e ∧ x e < u e) → z e = 0) :
      ∀ᶠ t : ℝ in 𝓝 0, ∀ e, 0 ≤ x e + t * z e ∧ x e + t * z e ≤ u e := by
    rw [Filter.eventually_all]
    intro e
    by_cases he : 0 < x e ∧ x e < u e
    · have hfun : ContinuousAt (fun t : ℝ => x e + t * z e) 0 := by fun_prop
      have hmem : Ioo 0 (u e) ∈ 𝓝 ((fun t : ℝ => x e + t * z e) 0) := by
        simp only [zero_mul, add_zero]
        exact Ioo_mem_nhds he.1 he.2
      filter_upwards [hfun.preimage_mem_nhds hmem] with t ht
      exact ⟨ht.1.le, ht.2.le⟩
    · simp only [hz e he, mul_zero, add_zero]
      exact Filter.Eventually.of_forall fun _ => hxu e
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hpw := (hevent w hwzero).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hnw := (hevent (-w) (fun e he => by simp [hwzero e he])).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨t, ht, hplus, hminus⟩ := (hpos.and (hpw.and hnw)).exists
  let a := x + t • w
  let b := x - t • w
  have ha : a ∈ flow tail head s u := by
    change B (x + t • w) = s ∧ _
    refine ⟨by rw [map_add, map_smul, hw, smul_zero, add_zero, hxs], hplus⟩
  have hb : b ∈ flow tail head s u := by
    change B (x - t • w) = s ∧ _
    refine ⟨by rw [map_sub, map_smul, hw, smul_zero, sub_zero, hxs], ?_⟩
    intro e
    simpa [b, sub_eq_add_neg] using hminus e
  have hsum : a + b = x + x := by dsimp [a, b]; abel
  have hmid' : (2 : ℝ)⁻¹ • (a + b) = x := by
    rw [hsum, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  have hLap : L a = p :=
    hmid (L a) ⟨a, ha, rfl⟩ (L b) ⟨b, hb, rfl⟩ (by
      rw [← map_add, ← map_smul, hmid', hxp])
  have hLbp : L b = p := by
    have h := congrArg L hsum
    simp only [map_add, hLap, hxp] at h
    exact add_left_cancel h
  have hm : x ∈ openSegment ℝ a b := by
    refine ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
    rwa [← smul_add]
  have haeq := (hx a (show a ∈ F from ⟨ha, hLap⟩) b (show b ∈ F from ⟨hb, hLbp⟩) hm).1
  have hz : t • w = 0 := by
    apply add_left_cancel (a := x)
    simpa [a] using haeq
  exact (smul_eq_zero.mp hz).resolve_left ht.ne'

-- Summing balances across a cut expresses each free coordinate using the input data.
def nodes {n m : ℕ} (tail head : Fin m → Fin n) : Finset (Fin n) :=
  Finset.univ.image tail ∪ Finset.univ.image head

lemma nodesCard {n m : ℕ} (tail head : Fin m → Fin n) :
    (nodes tail head).card ≤ 2*m := by
  have ht : (Finset.univ.image tail).card ≤ m := by
    simpa using (Finset.card_image_le (s := Finset.univ) (f := tail))
  have hh : (Finset.univ.image head).card ≤ m := by
    simpa using (Finset.card_image_le (s := Finset.univ) (f := head))
  unfold nodes
  exact (Finset.card_union_le _ _).trans (by omega)

def cutIndicator {n : ℕ} (S : Finset (Fin n)) (v : Fin n) : ℤ :=
  if v ∈ S then 1 else 0

def cutSign {n m : ℕ} (tail head : Fin m → Fin n) (S : Finset (Fin n)) (e : Fin m) : ℤ :=
  cutIndicator S (head e) - cutIndicator S (tail e)

lemma cutSignBound {n m : ℕ} (tail head : Fin m → Fin n)
    (S : Finset (Fin n)) (e : Fin m) : |cutSign tail head S e| ≤ 1 := by
  unfold cutSign cutIndicator
  split_ifs <;> norm_num

lemma cutBalance {n m : ℕ} (tail head : Fin m → Fin n) (s : Fin n → ℝ)
    (x : Fin m → ℝ) (hs : balance tail head x = s) (S : Finset (Fin n))
    (hS : S ⊆ nodes tail head) :
    (∑ v : ↥(nodes tail head), (cutIndicator S v : ℝ) * s v) =
      ∑ j, (cutSign tail head S j : ℝ) * x j := by
  rw [← Finset.sum_subtype (nodes tail head) (fun _ => Iff.rfl)
    (fun v => (cutIndicator S v : ℝ) * s v)]
  have hfilter : (nodes tail head).filter (fun v => v ∈ S) = S := by
    ext v
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨hS h, h⟩⟩
  have hleft : (∑ v ∈ nodes tail head, (cutIndicator S v : ℝ) * s v) =
      ∑ v ∈ S, s v := by
    calc
      _ = ∑ v ∈ (nodes tail head).filter (fun v => v ∈ S), s v := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : v ∈ S <;> simp [cutIndicator, hv]
      _ = _ := by rw [hfilter]
  rw [hleft]
  have hs' (v : Fin n) :
      s v = ∑ j, ((if v = head j then 1 else 0 : ℝ) -
        (if v = tail j then 1 else 0)) * x j := by
    exact (congrFun hs v).symm
  simp_rw [hs']
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, cutSign, Int.cast_sub, Finset.sum_sub_distrib]
  congr 1
  congr 1
  · simp [cutIndicator, Int.cast_ite, Finset.sum_ite_eq']
  · simp [cutIndicator, Int.cast_ite, Finset.sum_ite_eq']

lemma separatingCut {n m : ℕ} (tail head : Fin m → Fin n) (x u : Fin m → ℝ)
    (hker : ∀ w : Fin m → ℝ, balance tail head w = 0 →
      (∀ e, ¬ (0 < x e ∧ x e < u e) → w e = 0) → w = 0)
    (e : Fin m) (he : 0 < x e ∧ x e < u e) :
    ∃ S : Finset (Fin n), S ⊆ nodes tail head ∧ cutSign tail head S e = -1 ∧
      ∀ j, j ≠ e → (0 < x j ∧ x j < u j) → cutSign tail head S j = 0 := by
  classical
  let R (v : Fin n) : Prop := ∃ w : Fin m → ℝ,
    balance tail head w = Pi.single v 1 - Pi.single (tail e) 1 ∧
      ∀ j, j = e ∨ ¬ (0 < x j ∧ x j < u j) → w j = 0
  have ht : R (tail e) := ⟨0, by simp, by simp⟩
  have hh : ¬ R (head e) := by
    rintro ⟨w, hw, hwzero⟩
    have hz : Pi.single e 1 - w = 0 := hker _ (by rw [map_sub, balance_single, hw, sub_self])
      (fun j hj => by
        have hj' : j ≠ e := by rintro rfl; exact hj he
        simp [hj', hwzero j (Or.inr hj)])
    have h := congrFun hz e
    simp [hwzero e (Or.inl rfl)] at h
  have hstep (j : Fin m) (hje : j ≠ e) (hj : 0 < x j ∧ x j < u j) :
      R (tail j) ↔ R (head j) := by
    have hjzero (k : Fin m) (hk : k = e ∨ ¬ (0 < x k ∧ x k < u k)) :
        (Pi.single j (1 : ℝ) : Fin m → ℝ) k = 0 := by
      have hkj : k ≠ j := by rintro rfl; exact hk.elim hje (fun h => h hj)
      simp [hkj]
    constructor
    · rintro ⟨w, hw, hwzero⟩
      refine ⟨w + Pi.single j 1, ?_, fun k hk => ?_⟩
      · rw [map_add, hw, balance_single]
        abel
      · simp [hwzero k hk, hjzero k hk]
    · rintro ⟨w, hw, hwzero⟩
      refine ⟨w - Pi.single j 1, ?_, fun k hk => ?_⟩
      · rw [map_sub, hw, balance_single]
        abel
      · simp [hwzero k hk, hjzero k hk]
  let S := (nodes tail head).filter R
  have htail (j : Fin m) : tail j ∈ S ↔ R (tail j) := by
    simp [S, nodes, Finset.mem_image_of_mem tail (Finset.mem_univ j)]
  have hhead (j : Fin m) : head j ∈ S ↔ R (head j) := by
    simp [S, nodes, Finset.mem_image_of_mem head (Finset.mem_univ j)]
  refine ⟨S, Finset.filter_subset _ _, ?_, ?_⟩
  · simp [cutSign, cutIndicator, htail, hhead, ht, hh]
  · intro j hje hj
    simp [cutSign, cutIndicator, htail, hhead, hstep j hje hj]

lemma flowCoordinates {n m : ℕ} (tail head : Fin m → Fin n) (x u : Fin m → ℝ) (s : Fin n → ℝ)
    (hx : x ∈ flow tail head s u)
    (hker : ∀ w : Fin m → ℝ, balance tail head w = 0 →
      (∀ e, ¬ (0 < x e ∧ x e < u e) → w e = 0) → w = 0) :
    ∃ A : Fin m → (Fin m ⊕ ↥(nodes tail head)) → ℤ,
      (∀ e j, |A e j| ≤ 1) ∧
      ∀ e, x e = ∑ j, (A e j : ℝ) * Sum.elim u (fun v : ↥(nodes tail head) => s v) j := by
  classical
  obtain ⟨hs, hu⟩ := (show balance tail head x = s ∧ ∀ e, 0 ≤ x e ∧ x e ≤ u e from hx)
  have coord (e : Fin m) :
      ∃ a : Fin m → ℤ, ∃ b : ↥(nodes tail head) → ℤ,
        (∀ j, |a j| ≤ 1) ∧ (∀ v, |b v| ≤ 1) ∧
        x e = (∑ j, (a j : ℝ) * u j) + ∑ v : ↥(nodes tail head), (b v : ℝ) * s v := by
    by_cases hz : x e = 0
    · exact ⟨fun _ => 0, fun _ => 0, by simp, by simp, by simp [hz]⟩
    by_cases hc : x e = u e
    · refine ⟨fun j => if j = e then 1 else 0, fun _ => 0, ?_, by simp, ?_⟩
      · intro j
        change |(if j = e then (1 : ℤ) else 0)| ≤ 1
        split_ifs <;> norm_num
      · simp [Int.cast_ite, Finset.sum_ite_eq', hc]
    have he : 0 < x e ∧ x e < u e :=
      ⟨lt_of_le_of_ne (hu e).1 (fun h => hz h.symm), lt_of_le_of_ne (hu e).2 hc⟩
    obtain ⟨S, hS, heS, hjS⟩ := separatingCut tail head x u hker e he
    let a (j : Fin m) : ℤ := if x j = u j then cutSign tail head S j else 0
    refine ⟨a, fun v => -cutIndicator S v, ?_, ?_, ?_⟩
    · intro j
      unfold a
      split_ifs
      · exact cutSignBound tail head S j
      · simp
    · intro v
      simp only [abs_neg, cutIndicator]
      split_ifs <;> norm_num
    have hsum (j : Fin m) :
        (cutSign tail head S j : ℝ) * x j =
          (if j = e then -x e else 0) + (a j : ℝ) * u j := by
      by_cases hje : j = e
      · subst j
        simp [a, hc, heS]
      · simp only [hje, if_false, zero_add]
        by_cases hju : x j = u j
        · simp [a, hju]
        by_cases hjz : x j = 0
        · rw [show a j = 0 by simp [a, hju]]
          simp [hjz]
        · have hj : 0 < x j ∧ x j < u j :=
            ⟨lt_of_le_of_ne (hu j).1 (fun h => hjz h.symm), lt_of_le_of_ne (hu j).2 hju⟩
          simp [a, hju, hjS j hje hj]
    have hcut := cutBalance tail head s x hs S hS
    simp_rw [hsum, Finset.sum_add_distrib] at hcut
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hcut
    simp only [Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
    linarith only [hcut]
  choose a b ha hb hcoord using coord
  refine ⟨fun e => Sum.elim (a e) (b e), ?_, ?_⟩
  · rintro e (j | v)
    · exact ha e j
    · exact hb e v
  · intro e
    rw [Fintype.sum_sum_type]
    exact hcoord e

lemma linearFlowCoordinates {n m : ℕ} (tail head : Fin m → Fin n) (u : Fin m → ℝ) (s : Fin n → ℝ)
    (Q : (Fin m → ℝ) →ₗ[ℝ] ℝ) :
    ∃ g : (Fin m × (Fin m ⊕ ↥(nodes tail head))) → ℝ,
      ∀ x ∈ flow tail head s u,
        (∀ w : Fin m → ℝ, balance tail head w = 0 →
          (∀ e, ¬ (0 < x e ∧ x e < u e) → w e = 0) → w = 0) →
        ∃ A : (Fin m × (Fin m ⊕ ↥(nodes tail head))) → ℤ,
          (∀ j, |A j| ≤ 1) ∧ Q x = ∑ j, (A j : ℝ) * g j := by
  classical
  refine ⟨fun j => Sum.elim u (fun v : ↥(nodes tail head) => s v) j.2 * Q (Pi.single j.1 1),
    fun x hx hker => ?_⟩
  obtain ⟨A, hA, hxA⟩ := flowCoordinates tail head x u s hx hker
  refine ⟨fun j => A j.1 j.2, fun j => hA j.1 j.2, ?_⟩
  have hxsum : (∑ e, x e • Pi.single e (1 : ℝ)) = x := by
    funext e
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← hxsum, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [hxA e, Finset.sum_mul]
  simp only [mul_assoc]

-- Finite differences combine the reciprocal coordinates into a small positive step.
noncomputable def rising (B n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, ((B + i : ℕ) : ℝ)

lemma risingLast (B n : ℕ) : rising B (n + 1) = rising B n * ((B + n : ℕ) : ℝ) := by
  simp [rising, Finset.prod_range_succ]

lemma risingFirst (B n : ℕ) : rising B (n + 1) = rising (B + 1) n * (B : ℝ) := by
  unfold rising
  rw [Finset.prod_range_succ']
  simp only [Nat.add_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  omega

lemma risingPositive {B : ℕ} (hB : 0 < B) (n : ℕ) : 0 < rising B n := by
  apply Finset.prod_pos
  intro i _
  exact_mod_cast (show 0 < B + i by omega)

noncomputable def reciprocalDifference (B n : ℕ) : ℝ :=
  (n.factorial : ℝ) / rising B (n + 1)

lemma reciprocalStep {B : ℕ} (hB : 0 < B) (n : ℕ) :
    reciprocalDifference B (n + 1) =
      reciprocalDifference B n - reciprocalDifference (B + 1) n := by
  unfold reciprocalDifference
  symm
  apply (eq_div_iff (risingPositive hB (n + 1 + 1)).ne').2
  rw [sub_mul]
  have h₁ : (n.factorial : ℝ) / rising B (n + 1) * rising B (n + 1 + 1) =
      (n.factorial : ℝ) * ((B + (n + 1) : ℕ) : ℝ) := by
    rw [risingLast B (n + 1), ← mul_assoc, div_mul_cancel₀ _ (risingPositive hB (n + 1)).ne']
  have h₂ : (n.factorial : ℝ) / rising (B + 1) (n + 1) * rising B (n + 1 + 1) =
      (n.factorial : ℝ) * B := by
    rw [risingFirst B (n + 1), ← mul_assoc,
      div_mul_cancel₀ _ (risingPositive (by omega : 0 < B + 1) (n + 1)).ne']
  rw [h₁, h₂, Nat.factorial_succ]
  push_cast
  ring

lemma reciprocalCombination {B : ℕ} (hB : 0 < B) (n : ℕ) :
    ∃ c : ℕ → ℤ,
      reciprocalDifference B n = ∑ i ∈ Finset.range (n + 1), (c i : ℝ) / ((B + i : ℕ) : ℝ) := by
  induction n generalizing B with
  | zero =>
      refine ⟨fun _ => 1, ?_⟩
      simp [reciprocalDifference, rising]
  | succ n ih =>
      obtain ⟨a, ha⟩ := ih hB
      obtain ⟨b, hb⟩ := ih (by omega : 0 < B + 1)
      let a' (i : ℕ) : ℤ := if i < n + 1 then a i else 0
      let b' (i : ℕ) : ℤ := if i = 0 then 0 else b (i - 1)
      refine ⟨fun i => a' i - b' i, ?_⟩
      rw [reciprocalStep hB n, ha, hb]
      simp only [Int.cast_sub, sub_div, Finset.sum_sub_distrib]
      congr 1
      · conv_rhs => rw [Finset.sum_range_succ]
        simp only [a', lt_irrefl, if_false, Int.cast_zero, zero_div, add_zero]
        apply Finset.sum_congr rfl
        intro i hi
        simp [Finset.mem_range.mp hi]
      · conv_rhs => rw [Finset.sum_range_succ']
        simp only [b', if_true, Int.cast_zero, zero_div, add_zero, Nat.succ_ne_zero,
          if_false, Nat.add_sub_cancel]
        apply Finset.sum_congr rfl
        intro i _
        congr 2
        omega

lemma reciprocalSmall (N n : ℕ) (hn : n + 1 = N) :
    0 < reciprocalDifference (N^2) n ∧
      ((N^(N+1) : ℕ) : ℝ) * reciprocalDifference (N^2) n ≤ 1 := by
  have hN : 0 < N := by omega
  have hB : 0 < N^2 := pow_pos hN _
  have hden := risingPositive hB (n + 1)
  have hnum : (n.factorial : ℝ) ≤ (N : ℝ)^n := by
    exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (by omega : n ≤ N) n)
  have hprod : (N : ℝ)^(2*N) ≤ rising (N^2) (n+1) := by
    calc
      _ = ∏ _i ∈ Finset.range N, (N : ℝ)^2 := by
        rw [Finset.prod_const, Finset.card_range, pow_mul]
      _ ≤ _ := by
        rw [hn, rising]
        apply Finset.prod_le_prod
        · intro i _
          positivity
        · intro i _
          push_cast
          linarith [show 0 ≤ (i : ℝ) by positivity]
  unfold reciprocalDifference
  refine ⟨div_pos (by exact_mod_cast Nat.factorial_pos n) hden, ?_⟩
  rw [← mul_div_assoc, div_le_one hden, Nat.cast_pow]
  calc
    (N : ℝ) ^ (N+1) * (n.factorial : ℝ)
        ≤ (N : ℝ) ^ (N+1) * (N : ℝ)^n :=
      mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = (N : ℝ)^(2*N) := by
      rw [← pow_add]
      congr 1
      omega
    _ ≤ _ := hprod

lemma reciprocalCount (N : ℕ) (hN : 5 ≤ N) {I : Type} [Fintype I] (g : I → ℝ)
    (A : Fin N → I → ℤ) (hA : ∀ i j, |A i j| ≤ 1)
    (hrep : ∀ i : Fin N, 1 / (((N^2 + i.val : ℕ) : ℝ)) = ∑ j, (A i j : ℝ) * g j) :
    N + 1 ≤ 4 * Fintype.card I := by
  classical
  let n := N - 1
  have hn : n + 1 = N := by omega
  have hB : 0 < N^2 := pow_pos (by omega) _
  let q := reciprocalDifference (N^2) n
  obtain ⟨hq, hsmall⟩ := reciprocalSmall N n hn
  obtain ⟨c, hc⟩ := reciprocalCombination hB n
  let D (i : Fin N) : ℤ := (N^2 + i.val : ℕ)
  have hD (i : Fin N) : 0 < D i := by
    change 0 < ((N^2 + i.val : ℕ) : ℤ)
    exact_mod_cast (show 0 < N^2 + i.val by omega)
  have hDle (i : Fin N) : D i ≤ ((2*N^2 : ℕ) : ℤ) := by
    change ((N^2 + i.val : ℕ) : ℤ) ≤ _
    exact_mod_cast (show N^2 + i.val ≤ 2*N^2 by
      have hi := i.isLt
      have hNN : N ≤ N^2 := Nat.le_self_pow (by decide) N
      omega)
  have hqsum : q = ∑ i : Fin N, (c i.val : ℝ) / (D i : ℝ) := by
    simp only [D, Int.cast_natCast]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (c i : ℝ) / ((N^2 + i : ℕ) : ℝ)) N]
    rw [hn] at hc
    exact hc
  let K := N^(N+1)
  let M := 2*N^3
  let z (t : Fin K) (i : Fin N) : ℤ := ((t.val : ℤ) * c i.val) % D i
  let w (t : Fin K) (i : Fin N) : ℤ := ((t.val : ℤ) * c i.val) / D i
  have hz (t : Fin K) (i : Fin N) : 0 ≤ z t i ∧ z t i ≤ ((2*N^2 : ℕ) : ℤ) :=
    ⟨Int.emod_nonneg _ (hD i).ne', ((Int.emod_lt_of_pos _ (hD i)).le).trans (hDle i)⟩
  let F (t : Fin K) (j : I) : ℤ := ∑ i : Fin N, z t i * A i j
  have hF (t : Fin K) (j : I) : |F t j| ≤ (M : ℤ) := calc
    _ ≤ ∑ i : Fin N, |z t i * A i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, ((2*N^2 : ℕ) : ℤ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hz t i).1]
      calc
        z t i * |A i j| ≤ z t i * 1 := mul_le_mul_of_nonneg_left (hA i j) (hz t i).1
        _ ≤ _ := by simpa using (hz t i).2
    _ = _ := by
      simp [M, pow_succ]
      ring
  have hcombo (t : Fin K) :
      (t.val : ℝ)*q = (∑ j, (F t j : ℝ) * g j) + ((∑ i : Fin N, w t i : ℤ) : ℝ) := by
    have he (i : Fin N) :
        (t.val : ℝ) * ((c i.val : ℝ) / (D i : ℝ)) =
          (z t i : ℝ) * (1 / (((N^2 + i.val : ℕ) : ℝ))) + (w t i : ℝ) := by
      have h := Int.ediv_mul_add_emod ((t.val : ℤ) * c i.val) (D i)
      have h' : (w t i : ℝ) * (D i : ℝ) + (z t i : ℝ) = (t.val : ℝ) * (c i.val : ℝ) := by
        exact_mod_cast h
      have hdcast : (D i : ℝ) = (((N^2 + i.val : ℕ) : ℝ)) := by simp [D]
      rw [← hdcast, ← mul_div_assoc, ← h']
      field_simp [show (D i : ℝ) ≠ 0 by exact_mod_cast (hD i).ne']
      ring
    rw [hqsum, Finset.mul_sum]
    simp_rw [he, hrep, Finset.sum_add_distrib, Finset.mul_sum, Int.cast_sum]
    congr 1
    rw [Finset.sum_comm]
    simp only [F, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]
  have hfract (t : Fin K) :
      Int.fract (∑ j, (F t j : ℝ) * g j) = (t.val : ℝ)*q := by
    have ht : (t.val : ℝ) < (K : ℝ) := by exact_mod_cast t.isLt
    have h := (Int.fract_eq_self).2
      ⟨mul_nonneg (by positivity) hq.le, (mul_lt_mul_of_pos_right ht hq).trans_le hsmall⟩
    rw [← Int.fract_add_intCast _ (∑ i : Fin N, w t i), ← hcombo, h]
  let f (t : Fin K) (j : I) : Fin (2*M+1) :=
    ⟨(F t j + (M : ℤ)).toNat, by
      have h := (abs_le.mp (hF t j)).2
      omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hFab (j : I) : F a j = F b j := by
      have h := congrArg (fun v : I → Fin (2*M+1) => (v j).val) hab
      change (F a j + (M : ℤ)).toNat = (F b j + (M : ℤ)).toNat at h
      have ha := (abs_le.mp (hF a j)).1
      have hb := (abs_le.mp (hF b j)).1
      omega
    have he : (a.val : ℝ)*q = (b.val : ℝ)*q := by
      rw [← hfract a, ← hfract b]
      simp_rw [hFab]
    apply Fin.ext
    exact_mod_cast (mul_right_cancel₀ hq.ne' he)
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_fun] at hc
  have hbase : 2*M+1 ≤ N^4 := calc
    _ ≤ 5*N^3 := by
      have hpos : 0 < N^3 := pow_pos (by omega) _
      dsimp [M]
      omega
    _ ≤ _ := by
      rw [show N^4 = N^3*N by exact pow_succ N 3, mul_comm 5]
      exact Nat.mul_le_mul_left _ hN
  have hend := hc.trans (Nat.pow_le_pow_left hbase (Fintype.card I))
  rw [← pow_mul] at hend
  by_contra! hbad
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by omega : 1 < N) hbad)) hend

lemma cubeArcBound (d n m : ℕ) (tail head : Fin m → Fin n) (s : Fin n → ℝ)
    (u : Fin m → ℝ) (L : (Fin m → ℝ) →ₗ[ℝ] (ℝ × (Fin d → ℝ)))
    (h : cube d = L '' flow tail head s u) :
    2^d + 1 ≤ 12*m^2 := by
  classical
  let N := 2^d
  have hm : 0 < m := by
    by_contra! h0
    have hm0 : m = 0 := by omega
    subst m
    obtain ⟨p, hp, hp₀, _⟩ := cubePoint d ⟨0, by positivity⟩
    rw [h] at hp
    obtain ⟨x, _, hx⟩ := hp
    have hx₀ : x = 0 := by funext i; exact i.elim0
    rw [hx₀, map_zero] at hx
    have hpos : 0 < p.1 := by rw [hp₀]; positivity
    simp [← hx] at hpos
  change N + 1 ≤ 12*m^2
  by_cases hN : 5 ≤ N
  · let I := Fin m × (Fin m ⊕ ↥(nodes tail head))
    let Q := (LinearMap.fst ℝ ℝ (Fin d → ℝ)).comp L
    obtain ⟨g, hg⟩ := linearFlowCoordinates tail head u s Q
    have hrep (k : Fin N) : ∃ A : I → ℤ, (∀ j, |A j| ≤ 1) ∧
        (1 / (((N^2 + k.val : ℕ) : ℝ))) = ∑ j, (A j : ℝ) * g j := by
      obtain ⟨p, hp, hp₀, hmid⟩ := cubePoint d k
      rw [h] at hp
      obtain ⟨x, hx, hLx, hker⟩ :=
        flowLift tail head s u L p hp (by simpa only [← h] using hmid)
      obtain ⟨A, hA, hQA⟩ := hg x hx hker
      refine ⟨A, hA, ?_⟩
      change (L x).1 = _ at hQA
      rwa [hLx, hp₀] at hQA
    choose A hA hrep using hrep
    have hcard : Fintype.card I ≤ 3*m^2 := by
      simp only [I, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      calc
        _ ≤ m*(m+2*m) := Nat.mul_le_mul_left m (Nat.add_le_add_left (nodesCard tail head) m)
        _ = _ := by ring
    calc
      N + 1 ≤ 4 * Fintype.card I := reciprocalCount N hN g A hA hrep
      _ ≤ 4 * (3*m^2) := Nat.mul_le_mul_left _ hcard
      _ = _ := by ring
  · have hsq : 0 < m^2 := pow_pos hm _
    omega

end Mo60917

theorem OMA.solution : type_of% @OMA.S_mo_60917.main := by
  refine ⟨Mo60917.parallelRepresentation, ?_⟩
  intro d n m _ tail head s u L h
  exact Mo60917.cubeArcBound d n m tail head s u L h
