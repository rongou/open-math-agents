import FormalConjectures.ErdosProblems.«713»

-- Credit: @jsk1004ha
/-!
# Erdős 713(i)

The graph uses two cycles of length 256 which agree in the first 255
side labels. Two private witnesses are adjacent to each side and its label.

The finite field construction and the recovery of an abelian group
are adapted from Wang and Zhao, A Turán number with no asymptotic
leading coefficient, Hexagon 2612.00389v1.
https://hexagonmath.org/pdf/2612.00389v1

The weighted walk argument builds on Janzer and Sudakov,
On the Turán number of the hypercube, Forum of Mathematics, Sigma
12 (2024), e38, Section 3. https://doi.org/10.1017/fms.2024.27
-/

-- Base
section

open SimpleGraph Finset
open scoped Classical
namespace Long713

open Filter

/-- Erdős 713(i), copied from FormalConjectures.ErdosProblems.713 at
commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53. -/
def Statement : Prop :=
    ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α)

/-- Each copy has a cycle of length 256. Its indices are periodic. -/
def point (j : Fin 2) (i : ℕ) : Fin 1793 :=
  ⟨256 * j.val + i % 256, by omega⟩

/-- The copies use the same labels at indices 0 to 254. -/
def label (j : Fin 2) (i : ℕ) : Fin 1793 :=
  ⟨512 + i % 256 + (if i % 256 = 255 then j.val else 0), by split <;> omega⟩

def wit (j : Fin 2) (i : Fin 256) (k : Fin 2) : Fin 1793 :=
  ⟨769 + 512 * j.val + 2 * i.val + k.val, by omega⟩

def InTriple (j : Fin 2) (i : Fin 256) (v : Fin 1793) : Prop :=
  v = point j i.val ∨ v = point j (i.val + 1) ∨ v = label j i.val

def H : SimpleGraph (Fin 1793) :=
  fromRel fun v w => ∃ j i k, InTriple j i v ∧ w = wit j i k

lemma point_lt (j : Fin 2) (i : ℕ) : (point j i).val < 512 := by
  simp only [point]
  omega

lemma point_ne_label (j : Fin 2) (i m : ℕ) : point j i ≠ label j m := by
  intro he
  have h := point_lt j i
  rw [he] at h
  simp only [label] at h
  omega

lemma consecutive_ne (j : Fin 2) (i : Fin 256) :
    point j i.val ≠ point j (i.val + 1) := by
  intro he
  have h := congrArg Fin.val he
  simp only [point, Nat.mod_eq_of_lt i.isLt] at h
  omega

lemma triple_lt {j : Fin 2} {i : Fin 256} {v : Fin 1793} (h : InTriple j i v) :
    v.val < 769 := by
  rcases h with rfl | rfl | rfl
  · exact lt_trans (point_lt _ _) (by decide)
  · exact lt_trans (point_lt _ _) (by decide)
  · simp only [label]
    split <;> omega

lemma wit_ge (j : Fin 2) (i : Fin 256) (k : Fin 2) : ¬(wit j i k).val < 769 := by
  simp only [wit]
  omega

lemma incident {v : Fin 1793} (j : Fin 2) (i : Fin 256) (k : Fin 2) (h : InTriple j i v) :
    H.Adj v (wit j i k) := by
  refine (fromRel_adj _ _ _).mpr ⟨?_, Or.inl ⟨j, i, k, h, rfl⟩⟩
  rintro rfl
  exact wit_ge j i k (triple_lt h)

lemma bipartite : H.IsBipartite := by
  refine ⟨Coloring.mk (fun v => if v.val < 769 then 0 else 1) ?_⟩
  intro v w hw
  rcases ((fromRel_adj _ _ _).mp hw).2 with
    ⟨j,i,k,h,rfl⟩ | ⟨j,i,k,h,rfl⟩ <;> simp [triple_lt h, wit_ge]

lemma two_edges : 2 ≤ H.edgeFinset.card := by
  have h : ({s(0,769), s(0,770)} : Finset (Sym2 (Fin 1793))) ⊆ H.edgeFinset := by
    intro e he
    rw [mem_edgeFinset]
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact incident (v := 0) 0 0 0 (Or.inl rfl)
    · exact incident (v := 0) 0 0 1 (Or.inl rfl)
  have hn : (s(0,769) : Sym2 (Fin 1793)) ≠ s(0,770) := by simp
  simpa [hn] using card_le_card h

/-- In two zero-sum cycles of even length, if the first labels agree,
then the differences of corresponding points alternate in sign. Closing
the cycles forces the last labels to agree as well. -/
lemma forced_equal {A : Type*} [AddCommGroup A] (x y p q : ℕ → A) (r : ℕ)
    (hx : ∀ i, i ≤ 2*r+1 → x i + x (i+1) + p i = 0)
    (hy : ∀ i, i ≤ 2*r+1 → y i + y (i+1) + q i = 0)
    (hp : ∀ i, i < 2*r+1 → p i = q i)
    (cx : x (2*r+2) = x 0) (cy : y (2*r+2) = y 0) :
    p (2*r+1) = q (2*r+1) := by
  have alt (i : ℕ) (hi : i < 2*r+1) : x (i+1) - y (i+1) = -(x i - y i) := by
    have a := hx i hi.le
    have b := hy i hi.le
    rw [hp i hi] at a
    apply sub_eq_zero.mp
    calc
      _ = (x i + x (i+1) + q i) - (y i + y (i+1) + q i) := by abel
      _ = 0 := by rw [a, b, sub_self]
  have ev (s : ℕ) (hs : s ≤ r) : x (2*s) - y (2*s) = x 0 - y 0 := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Nat.mul_succ, show 2*s+2 = 2*s+1+1 by omega, alt (2*s+1) (by omega),
        alt (2*s) (by omega), neg_neg]
      exact ih (by omega)
  have odd := alt (2*r) (by omega)
  rw [ev r le_rfl] at odd
  have a := hx (2*r+1) le_rfl
  have b := hy (2*r+1) le_rfl
  change x (2*r+1) + x (2*r+2) + p (2*r+1) = 0 at a
  change y (2*r+1) + y (2*r+2) + q (2*r+1) = 0 at b
  rw [cx] at a
  rw [cy] at b
  apply sub_eq_zero.mp
  calc
    _ = (x (2*r+1) + x 0 + p (2*r+1)) - (y (2*r+1) + y 0 + q (2*r+1)) -
        ((x (2*r+1) - y (2*r+1)) + (x 0 - y 0)) := by abel
    _ = 0 := by rw [a, b, odd]; abel

lemma free_of_zero_sum {V A : Type*} [AddCommGroup A] (G : SimpleGraph V)
    (L : V → A) (inj : Function.Injective L)
    (h : ∀ x y z u v : V, x ≠ y → y ≠ z → x ≠ z → u ≠ v →
      G.Adj x u → G.Adj y u → G.Adj z u → G.Adj x v → G.Adj y v → G.Adj z v →
      L x + L y + L z = 0) : H.Free G := by
  rintro ⟨g⟩
  let X := fun j i => L (g (point j i))
  let Z := fun j i => L (g (label j i))
  have E (j : Fin 2) (i : ℕ) (hi : i ≤ 2*127+1) :
      X j i + X j (i+1) + Z j i = 0 := by
    let m : Fin 256 := ⟨i, by omega⟩
    have hw : wit j m 0 ≠ wit j m 1 := by simp [wit]
    have ha (k : Fin 2) : H.Adj (point j i) (wit j m k) := incident j m k (Or.inl rfl)
    have hb (k : Fin 2) : H.Adj (point j (i+1)) (wit j m k) :=
      incident j m k (Or.inr (Or.inl rfl))
    have hc (k : Fin 2) : H.Adj (label j i) (wit j m k) :=
      incident j m k (Or.inr (Or.inr rfl))
    exact h _ _ _ (g (wit j m 0)) (g (wit j m 1))
      (g.injective.ne (consecutive_ne j m)) (g.injective.ne (point_ne_label j (i+1) i))
      (g.injective.ne (point_ne_label j i i)) (g.injective.ne hw)
      (g.toHom.map_rel' (ha 0)) (g.toHom.map_rel' (hb 0)) (g.toHom.map_rel' (hc 0))
      (g.toHom.map_rel' (ha 1)) (g.toHom.map_rel' (hb 1)) (g.toHom.map_rel' (hc 1))
  have hp (i : ℕ) (hi : i < 2*127+1) : Z 0 i = Z 1 i := by
    have he : label 0 i = label 1 i := by
      simp [label, Nat.mod_eq_of_lt (show i < 256 by omega), show i ≠ 255 by omega]
    simp only [Z, he]
  have he := forced_equal (X 0) (X 1) (Z 0) (Z 1) 127 (E 0) (E 1) hp rfl rfl
  exact (show label 0 255 ≠ label 1 255 by decide) (g.injective (inj he))

section Field
variable (K : Type) [Field K] [CharP K 3]

def psi : K →+ K where
  toFun x := x ^ 3 - x
  map_zero' := by simp
  map_add' x y := by rw [add_pow_char]; abel

variable {K}

lemma ker_psi {x : K} : psi K x = 0 ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
  change x ^ 3 - x = 0 ↔ _
  rw [show x ^ 3 - x = x * ((x - 1) * (x + 1)) by ring]
  simp [mul_eq_zero, sub_eq_zero, eq_neg_iff_add_eq_zero]

lemma pair_inverse {x y : K} (hx : psi K x = 0) (hy : psi K y = 0)
    (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y) : x + y = 0 := by
  rcases (ker_psi.mp hx).resolve_left nx with rfl | rfl <;>
    rcases (ker_psi.mp hy).resolve_left ny with rfl | rfl <;> simp_all

abbrev Pt (K : Type) [Field K] [CharP K 3] := K × (psi K).range

def incidence (x u : Pt K) : Prop := x.2.val + u.2.val = psi K (x.1 * u.1)

def P (K : Type) [Field K] [CharP K 3] : SimpleGraph (Pt K) := fromRel incidence

lemma incid {x u : Pt K} (h : (P K).Adj x u) : incidence x u := by
  rcases ((fromRel_adj _ _ _).mp h).2 with a | a
  · exact a
  · unfold incidence at *
    rwa [add_comm, mul_comm]

lemma fst_ne {x y u : Pt K} (hne : x ≠ y) (a : incidence x u) (b : incidence y u) :
    x.1 ≠ y.1 := by
  intro e
  unfold incidence at a b
  rw [e] at a
  exact hne (Prod.ext e (Subtype.ext (add_right_cancel (a.trans b.symm))))

lemma cross {x y u v : Pt K} (a : incidence x u) (b : incidence y u)
    (c : incidence x v) (d : incidence y v) :
    psi K ((y.1 - x.1) * (u.1 - v.1)) = 0 := by
  unfold incidence at *
  rw [mul_sub, sub_mul, sub_mul, map_sub, map_sub, map_sub, ← a, ← b, ← c, ← d]
  abel

lemma field_free : H.Free (P K) := by
  apply free_of_zero_sum (P K) (fun x : Pt K => (x.1,x.2.val))
  · intro x y h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (Subtype.ext h₂)
  intro x y z u v hxy hyz hxz huv a b c d e f
  have aux := fst_ne hxy (incid a) (incid b)
  have auz := fst_ne hxz (incid a) (incid c)
  have ayz := fst_ne hyz (incid b) (incid c)
  have auv := fst_ne huv (incid a.symm) (incid d.symm)
  have nv := sub_ne_zero.mpr auv
  have h := pair_inverse (cross (incid a) (incid b) (incid d) (incid e))
    (cross (incid a) (incid c) (incid d) (incid f))
    (mul_ne_zero (sub_ne_zero.mpr aux.symm) nv) (mul_ne_zero (sub_ne_zero.mpr auz.symm) nv)
    (fun he => ayz (sub_left_injective (mul_right_cancel₀ nv he)))
  rw [← add_mul] at h
  have h' := (mul_eq_zero.mp h).resolve_right nv
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have hs : x.1 + y.1 + z.1 = 0 := by linear_combination h' + x.1 * h3
  apply Prod.ext
  · exact hs
  · change x.2.val + y.2.val + z.2.val = 0
    have ht : psi K ((x.1+y.1+z.1)*u.1) = 0 := by rw [hs, zero_mul, map_zero]
    rw [add_mul, add_mul, map_add, map_add, ← incid a, ← incid b, ← incid c] at ht
    linear_combination ht - u.2.val * h3

variable (K)

lemma ker_card : Nat.card (psi K).ker = 3 := by
  have h : ((psi K).ker : Set K) = ↑({0,1,-1} : Finset K) := by
    ext x
    simp [ker_psi]
  have : Fact (2 < 3) := ⟨by decide⟩
  have hn : (1 : K) ≠ -1 := (CharP.neg_one_ne_one K 3).symm
  change Nat.card ↥((psi K).ker : Set K) = 3
  rw [h, Nat.card_eq_fintype_card]
  simp [hn]

variable [Fintype K]

lemma pt_card : Fintype.card (Pt K) * 3 = (Fintype.card K)^2 := by
  have e := (psi K).ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (psi K)).toEquiv,
    ker_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at e
  rw [Fintype.card_prod, mul_assoc, ← e, pow_two]

lemma d_lower (x : Pt K) : Fintype.card K - 1 ≤ (P K).degree x := by
  let f : K → Pt K := fun b =>
    (b, (⟨psi K (x.1*b), AddMonoidHom.mem_range.mpr ⟨x.1*b,rfl⟩⟩ : (psi K).range) - x.2)
  have hinj : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have hs : (univ.erase x.1).image f ⊆ (P K).neighborFinset x := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [mem_neighborFinset, P, fromRel_adj]
    refine ⟨fun he => (mem_erase.mp hb).1 (congrArg Prod.fst he.symm), Or.inl ?_⟩
    change x.2.val + (psi K (x.1*b) - x.2.val) = psi K (x.1*b)
    abel
  rw [← card_neighborFinset_eq_degree]
  simpa [card_image_of_injective _ hinj, card_erase_of_mem] using card_le_card hs

lemma size_lower : Fintype.card (Pt K) * (Fintype.card K - 1) ≤
    2 * extremalNumber (Fintype.card (Pt K)) H := by
  calc
    _ = ∑ _x : Pt K, (Fintype.card K - 1) := by simp
    _ ≤ ∑ x : Pt K, (P K).degree x := sum_le_sum fun x _ => d_lower K x
    _ = 2 * (P K).edgeFinset.card := (P K).sum_degrees_eq_twice_card_edges
    _ ≤ _ := Nat.mul_le_mul_left _ (card_edgeFinset_le_extremalNumber field_free)

end Field

theorem odd_power_lower (j : ℕ) :
    3^(2*j+1) * (3^(j+1) - 1) ≤ 2 * extremalNumber (3^(2*j+1)) H := by
  let K := GaloisField 3 (j+1)
  let _ : Fintype K := Fintype.ofFinite K
  have hk : Fintype.card K = 3^(j+1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 (j+1) (by omega)
  have hp : Fintype.card (Pt K) = 3^(2*j+1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 3 by decide)
    rw [pt_card, hk, ← pow_mul, ← pow_succ, show (j+1)*2 = 2*j+1+1 by omega]
  simpa only [hk, hp] using size_lower K

open Filter Topology Asymptotics

noncomputable def density (n : ℕ) : ℝ := (extremalNumber n H : ℝ) / ((n : ℝ) * Real.sqrt n)

lemma odd_density (j : ℕ) :
    Real.sqrt 3 / 2 - 1 / (2 * Real.sqrt ((3 : ℝ)^(2*j+1))) ≤ density (3^(2*j+1)) := by
  have a : (3 : ℝ)^(2*j+1) * (3^(j+1) - 1) ≤
      2 * (extremalNumber (3^(2*j+1)) H : ℝ) := by
    have h : (1 : ℕ) ≤ 3^(j+1) := Nat.one_le_pow _ _ (by decide)
    exact_mod_cast odd_power_lower j
  have b : Real.sqrt 3 * Real.sqrt ((3 : ℝ)^(2*j+1)) = (3:ℝ)^(j+1) := by
    rw [← Real.sqrt_mul (by norm_num), ← pow_succ',
      show 2*j+1+1 = (j+1)*2 by omega, pow_mul, Real.sqrt_sq (by positivity)]
  unfold density
  rw [Nat.cast_pow, Nat.cast_ofNat]
  apply (le_div_iff₀ (by positivity)).mpr
  have hs : 0 < Real.sqrt ((3:ℝ)^(2*j+1)) := by positivity
  calc
    _ = (3 : ℝ)^(2*j+1) * ((Real.sqrt 3 * Real.sqrt ((3:ℝ)^(2*j+1))) - 1) / 2 := by
      field_simp
    _ ≤ _ := by rw [b]; linarith

lemma infinitely_often_large {b : ℝ} (hb : b < Real.sqrt 3 / 2) :
    ∃ᶠ n in atTop, b < density n := by
  have f : Tendsto (fun j : ℕ => 2*j+1) atTop atTop :=
    tendsto_atTop_mono (fun j => by change j ≤ 2*j+1; omega) tendsto_id
  have t : Tendsto (fun j : ℕ => (3:ℝ)^(2*j+1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3)).comp f
  have ts := (tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).comp t
  have tp : Tendsto (fun j : ℕ => 2 * Real.sqrt ((3:ℝ)^(2*j+1))) atTop atTop := by
    simp only [Real.sqrt_eq_rpow]
    exact ts.const_mul_atTop (by norm_num)
  have tl : Tendsto (fun j : ℕ => Real.sqrt 3 / 2 - 1 / (2 * Real.sqrt ((3:ℝ)^(2*j+1))))
      atTop (𝓝 (Real.sqrt 3 / 2)) := by
    simpa [one_div] using (tendsto_const_nhds (x := Real.sqrt 3 / 2)).sub tp.inv_tendsto_atTop
  have tn : Tendsto (fun j : ℕ => (3:ℕ)^(2*j+1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 3)).comp f
  apply frequently_atTop.mpr
  intro m
  obtain ⟨j,hj,hm⟩ := ((tl.eventually (lt_mem_nhds hb)).and
    (tn.eventually (eventually_ge_atTop m))).exists
  exact ⟨_,hm,lt_of_lt_of_le hj (odd_density j)⟩

lemma power_law_floor {α c : ℝ} (hc : 0 < c)
    (ht : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    ∀ b < Real.sqrt 3 / 2, ∀ᶠ n in atTop, b < density n := by
  obtain ⟨φ,hφ,he⟩ := ht.exists_eq_mul
  have hf : ∀ᶠ n : ℕ in atTop, density n = φ n * (c * (n:ℝ) ^ (α - 3/2)) := by
    filter_upwards [he, eventually_gt_atTop 0] with n hn hn0
    change (extremalNumber n H : ℝ) = φ n * (c * (n:ℝ)^α) at hn
    unfold density
    have hpos : 0 < (n:ℝ) := by exact_mod_cast hn0
    rw [hn, Real.rpow_sub hpos, show (3:ℝ)/2 = 1 + 1/2 by norm_num,
      Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]
    ring
  intro b hb
  rcases lt_trichotomy α (3/2) with ha|ha|ha
  · have ht0 : Tendsto (fun n : ℕ => (n:ℝ) ^ (α - 3/2)) atTop (𝓝 0) := by
      rw [← neg_sub]
      exact (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
    have td : Tendsto density atTop (𝓝 0) := by
      apply (tendsto_congr' hf).mpr
      simpa using hφ.mul (ht0.const_mul c)
    have hp : 0 < Real.sqrt 3 / 4 := by positivity
    have hh := infinitely_often_large (show Real.sqrt 3 / 4 < Real.sqrt 3 / 2 by linarith)
    obtain ⟨n,h₁,h₂⟩ := (hh.and_eventually (td.eventually (gt_mem_nhds hp))).exists
    exact False.elim (lt_asymm h₁ h₂)
  · subst α
    have td : Tendsto density atTop (𝓝 c) := by
      apply (tendsto_congr' hf).mpr
      simpa using hφ.mul_const c
    have hbc : b < c := by
      by_contra! h
      obtain ⟨m,hm,hm'⟩ := exists_between hb
      obtain ⟨n,h₁,h₂⟩ := ((infinitely_often_large hm').and_eventually
        (td.eventually (gt_mem_nhds (h.trans_lt hm)))).exists
      exact lt_asymm h₁ h₂
    exact td.eventually (lt_mem_nhds hbc)
  · have ht' : Tendsto (fun n : ℕ => c * (n:ℝ) ^ (α - 3/2)) atTop atTop :=
      ((tendsto_rpow_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
    filter_upwards [hf, hφ.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
      ht'.eventually (eventually_gt_atTop (max (2*b) 0))] with n hn hφ' hx
    rw [hn]
    change 1/2 < φ n at hφ'
    have ⟨hx₁,hx₂⟩ := max_lt_iff.mp hx
    exact lt_of_lt_of_le (by linarith : b < 1/2 * (c * (n:ℝ) ^ (α - 3/2)))
      (mul_le_mul_of_nonneg_right hφ'.le hx₂.le)

/-- A uniform loss on arbitrarily large orders for this one graph would refute part (i). -/
theorem disproof_of_gap (gap : ∃ b < Real.sqrt 3 / 2, ∃ᶠ n in atTop, density n ≤ b) :
    ¬ Statement := by
  rintro h
  obtain ⟨α,c,_,hc,ht⟩ := h 1793 H bipartite two_edges
  obtain ⟨b,hb,hfreq⟩ := gap
  obtain ⟨n,h₁,h₂⟩ := (hfreq.and_eventually (power_law_floor hc ht b hb)).exists
  exact (not_lt_of_ge h₁) h₂

end Long713

/-
# Trace interpolation for the synchronized walk argument

For symmetric real matrices A and X, the trace with exponents j and m − j
is bounded by its value at even endpoints. The proof uses the squared
Frobenius norm of a difference and a finite maximum.
-/

open Matrix
namespace Long713

variable {ι : Type*} [Fintype ι]

lemma frobenius_nonneg (M : Matrix ι ι ℝ) : 0 ≤ trace (Mᵀ * M) := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

variable [DecidableEq ι]

lemma trace_inner (A X : Matrix ι ι ℝ) (hA : Aᵀ = A) (hX : Xᵀ = X)
    {k u v : ℕ} (hu : u ≤ k) (hv : v ≤ k) :
    trace ((A^u * X * A^(k-u))ᵀ * (A^v * X * A^(k-v))) =
      trace (X * A^(u+v) * X * A^(k+k-(u+v))) := by
  rw [transpose_mul, transpose_mul, transpose_pow, transpose_pow, hA, hX]
  rw [Matrix.mul_assoc (A^(k-u)), trace_mul_comm (A^(k-u))]
  rw [show k+k-(u+v) = (k-v)+(k-u) by omega, pow_add, pow_add]
  simp only [Matrix.mul_assoc]

/-- At an integral midpoint of two even exponents, the trace is bounded by
the arithmetic mean of the corresponding traces. -/
lemma trace_midpoint (A X : Matrix ι ι ℝ) (hA : Aᵀ = A) (hX : Xᵀ = X)
    {k u v : ℕ} (hu : u ≤ k) (hv : v ≤ k) :
    2 * trace (X * A^(u+v) * X * A^(k+k-(u+v))) ≤
      trace (X * A^(u+u) * X * A^(k+k-(u+u))) +
      trace (X * A^(v+v) * X * A^(k+k-(v+v))) := by
  have h := frobenius_nonneg (A^u * X * A^(k-u) - A^v * X * A^(k-v))
  simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub] at h
  rw [trace_inner A X hA hX hu hu, trace_inner A X hA hX hu hv,
    trace_inner A X hA hX hv hu, trace_inner A X hA hX hv hv,
    Nat.add_comm v u] at h
  linarith

/-- Interpolation on an interval with even endpoints. A maximizing index
is a midpoint between one endpoint and another point of the interval.
Since the endpoint traces agree, their value must equal the maximum. -/
theorem trace_interpolation (A X : Matrix ι ι ℝ) (hA : Aᵀ = A) (hX : Xᵀ = X)
    {m b j : ℕ} (hm : Even m) (hb : Even b) (h₁ : b ≤ j) (h₂ : j ≤ m-b) :
    trace (X * A^j * X * A^(m-j)) ≤ trace (X * A^b * X * A^(m-b)) := by
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨r, rfl⟩ := hb
  let f (i : ℕ) := trace (X * A^i * X * A^(k+k-i))
  let S := Finset.Icc (r+r) (k+k-(r+r))
  have hj : j ∈ S := Finset.mem_Icc.mpr ⟨h₁, h₂⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image S f ⟨j, hj⟩
  obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp ha
  have mid (u v : ℕ) (hu : u ≤ k) (hv : v ≤ k) :
      2 * f (u+v) ≤ f (u+u) + f (v+v) :=
    trace_midpoint A X hA hX hu hv
  apply le_trans (hmax j hj)
  change f a ≤ f (r+r)
  by_cases h : a ≤ k
  · have ht := mid r (a-r) (by omega) (by omega)
    rw [show r+(a-r) = a by omega] at ht
    have hm := hmax ((a-r)+(a-r)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    linarith
  · have he : f ((k-r)+(k-r)) = f (r+r) := by
      unfold f
      rw [show k+k-((k-r)+(k-r)) = r+r by omega,
        show (k-r)+(k-r) = k+k-(r+r) by omega]
      simpa only [Matrix.mul_assoc] using trace_mul_comm (X * A^(k+k-(r+r))) (X * A^(r+r))
    have ht := mid (k-r) (a-(k-r)) (by omega) (by omega)
    rw [show (k-r)+(a-(k-r)) = a by omega, he] at ht
    have hm := hmax ((a-(k-r))+(a-(k-r))) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    linarith

end Long713

namespace Long713

open Filter

/-- The order rigidity hypothesis. Along any sequence whose
normalized extremal numbers reach the stated thresholds, eventually
each order lies within a factor of two of an odd power of three. -/
def NearOrderRigidity : Prop :=
  ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
    (∀ k : ℕ, Real.sqrt 3 / 2 - 1 / ((k : ℝ) + 1) ≤ density (n k)) →
      ∀ᶠ k in atTop, ∃ j : ℕ,
        n k ≤ 2 * 3^(2*j+1) ∧ 3^(2*j+1) ≤ 2 * n k

lemma even_odd_separated (k j : ℕ) :
    ¬ ((3:ℕ)^(2*k) ≤ 2 * 3^(2*j+1) ∧ 3^(2*j+1) ≤ 2 * 3^(2*k)) := by
  rintro ⟨ha,hb⟩
  by_cases h : k ≤ j
  · have hc := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
      (show 2*k+1 ≤ 2*j+1 by omega)
    rw [pow_succ (3:ℕ) (2*k)] at hc
    have hp : 0 < (3:ℕ)^(2*k) := by positivity
    omega
  · have hc := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
      (show 2*j+1+1 ≤ 2*k by omega)
    rw [pow_succ (3:ℕ) (2*j+1)] at hc
    have hp : 0 < (3:ℕ)^(2*j+1) := by positivity
    omega

lemma even_orders_tend : Tendsto (fun k : ℕ => (3:ℕ)^(2*k)) atTop atTop := by
  have t : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 2*k; omega) tendsto_id
  exact (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 3)).comp t

/-- A diagonal subsequence of even powers would violate order rigidity
if there were no strict uniform gap on all sufficiently large even powers. -/
theorem even_gap_of_rigidity (rigid : NearOrderRigidity) :
    ∃ b < Real.sqrt 3 / 2, ∀ᶠ k : ℕ in atTop, density (3^(2*k)) ≤ b := by
  by_contra hgap
  have hs (k : ℕ) : ∃ m : ℕ, k ≤ m ∧
      Real.sqrt 3 / 2 - 1 / ((k:ℝ)+1) ≤ density (3^(2*m)) := by
    by_contra! h
    apply hgap
    refine ⟨Real.sqrt 3 / 2 - 1 / ((k:ℝ)+1), sub_lt_self _ (by positivity), ?_⟩
    exact eventually_atTop.mpr ⟨k, fun m hm => (h m hm).le⟩
  choose m hm hd using hs
  have tm : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have near := rigid (fun k => 3^(2*m k)) (even_orders_tend.comp tm) hd
  obtain ⟨k, j, hj⟩ := near.exists
  exact even_odd_separated (m k) j hj

/-- Conditional reduction of Erdős 713(i) to the order rigidity hypothesis. -/
theorem disproof_of_rigidity (rigid : NearOrderRigidity) : ¬ Statement := by
  obtain ⟨b, hb, he⟩ := even_gap_of_rigidity rigid
  apply disproof_of_gap
  refine ⟨b, hb, frequently_atTop.mpr ?_⟩
  intro m
  obtain ⟨k, hk, hm⟩ := (he.and (even_orders_tend.eventually (eventually_ge_atTop m))).exists
  exact ⟨_, hm, hk⟩

end Long713

namespace Long713

open Filter

/-- An ordered pair for which both equations from common neighborhoods fail. -/
def OrderException {A : Type*} [AddCommGroup A] (g : A) (xy : A × A) : Prop :=
  (2 : ℕ) • (xy.2 - xy.1) ≠ 0 ∧ (3 : ℕ) • xy.2 ≠ g

private lemma two_shifts {A : Type*} [AddCommGroup A] {k : ℕ} {a : A}
    (ha : k • a ≠ 0) (x c : A) :
    ∃ i : Bool, k • (x + if i then a else 0) ≠ c := by
  by_cases h : k • x = c
  · refine ⟨true, ?_⟩
    simp [smul_add, h, ha]
  · exact ⟨false, by simpa using h⟩

/-- Four translates of the exceptional pairs cover the whole square
if neither 2 nor 3 kills the group. -/
lemma exponent_of_few_exceptions {A : Type*} [AddCommGroup A] [Finite A] (g : A)
    (h : 4 * Nat.card {xy : A × A // OrderException g xy} < Nat.card A ^ 2) :
    (∀ x : A, (2 : ℕ) • x = 0) ∨ ∀ x : A, (3 : ℕ) • x = 0 := by
  by_contra! h'
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h'
  let S := {xy : A × A // OrderException g xy}
  let f : S × (Bool × Bool) → A × A := fun z =>
    let s := if z.2.1 then a else 0
    let t := if z.2.2 then b else 0
    (z.1.val.1 + s - t, z.1.val.2 - t)
  have hs : Function.Surjective f := by
    rintro ⟨x, y⟩
    obtain ⟨i, hi⟩ := two_shifts ha (y - x) 0
    obtain ⟨j, hj⟩ := two_shifts hb y g
    let s := if i then a else 0
    let t := if j then b else 0
    have bad : OrderException g (x - s + t, y + t) := by
      refine ⟨?_, hj⟩
      change (2 : ℕ) • (y + t - (x - s + t)) ≠ 0
      rw [show y + t - (x - s + t) = y - x + s by abel]
      exact hi
    refine ⟨(⟨_, bad⟩, i, j), ?_⟩
    change (x - s + t + s - t, y + t - t) = (x, y)
    congr 1 <;> abel
  have hc := Nat.card_le_card_of_surjective f hs
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, show Nat.card Bool = 2 from
    by simp, ← pow_two, show (2 : ℕ) * 2 = 4 from rfl, mul_comm (Nat.card S)] at hc
  exact (not_lt_of_ge hc) h

/-- Cauchy's theorem forces the order to be a power of the given prime. -/
lemma order_prime_power {A : Type*} [AddCommGroup A] [Finite A] {p : ℕ}
    (hp : Nat.Prime p) (h : ∀ x : A, p • x = 0) : ∃ k : ℕ, Nat.card A = p ^ k := by
  have hd : Nat.card A ∣ p ^ Nat.card A := by
    apply (Nat.dvd_pow_self_iff Nat.card_pos.ne' hp.ne_zero).mpr
    intro q hq
    obtain ⟨hpr, hdiv, _⟩ := Nat.mem_primeFactors.mp hq
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' q (hp := ⟨hpr⟩) hdiv
    exact Nat.mem_primeFactors.mpr ⟨hpr, hx ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (h x), hp.ne_zero⟩
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hd
  exact ⟨k, hk⟩

/-- Only a power of three raised to the first power lies strictly
between 5/2 and 7/2 among integral powers of 2 or 3. -/
lemma order_ratio {p k j : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 3)
    (low : 5 * p^k < 2 * (p^j)^2) (high : 2 * (p^j)^2 < 7 * p^k) :
    p = 3 ∧ ∃ i : ℕ, k = 2*i+1 := by
  rw [← pow_mul] at low high
  have lo : k < j*2 := by
    apply (Nat.pow_lt_pow_iff_right (show 1 < p by omega)).mp
    omega
  have hi : j*2 < k+2 := by
    apply (Nat.pow_lt_pow_iff_right (show 1 < p by omega)).mp
    have hs := Nat.mul_le_mul_left (p^k) (show 4 ≤ p^2 from Nat.pow_le_pow_left hp 2)
    rw [pow_add]
    omega
  have hk : j*2 = k+1 := by omega
  rw [hk, pow_succ] at low
  have ne : p ≠ 2 := by
    rintro rfl
    omega
  exact ⟨by omega, j-1, by omega⟩

/-- Quantitative finite form of the last step in the group argument. -/
theorem odd_group_order {A : Type*} [AddCommGroup A] [Finite A]
    (J : AddSubgroup A) (g : A)
    (low : 5 * Nat.card A < 2 * Nat.card J ^ 2)
    (high : 2 * Nat.card J ^ 2 < 7 * Nat.card A)
    (few : 4 * Nat.card {xy : A × A // OrderException g xy} < Nat.card A ^ 2) :
    ∃ i : ℕ, Nat.card A = 3^(2*i+1) := by
  have aux {p : ℕ} (hp : Nat.Prime p) (hp' : p ≤ 3) (h : ∀ x : A, p • x = 0) :
      ∃ i : ℕ, Nat.card A = 3^(2*i+1) := by
    have hJ (x : J) : p • x = 0 := by
      apply Subtype.ext
      rw [J.coe_nsmul]
      exact h x
    obtain ⟨k, hk⟩ := order_prime_power hp h
    obtain ⟨j, hj⟩ := order_prime_power hp hJ
    rw [hk, hj] at low high
    obtain ⟨hp3, i, hi⟩ := order_ratio hp.two_le hp' low high
    exact ⟨i, by rw [hk, hp3, hi]⟩
  rcases exponent_of_few_exceptions g few with h | h
  · exact aux Nat.prime_two (by decide) h
  · exact aux Nat.prime_three le_rfl h

/-- The certificate uses a finite abelian group, one subgroup and
the element appearing in the partial Steiner law. -/
def GroupCertificate (n : ℕ) : Prop :=
  ∃ (A : Type) (_ : AddCommGroup A) (_ : Finite A) (J : AddSubgroup A) (g : A),
    Nat.card A ≤ 2 * n ∧ n ≤ 2 * Nat.card A ∧
    5 * Nat.card A < 2 * Nat.card J ^ 2 ∧ 2 * Nat.card J ^ 2 < 7 * Nat.card A ∧
    4 * Nat.card {xy : A × A // OrderException g xy} < Nat.card A ^ 2

theorem odd_order_of_certificate {n : ℕ} (cert : GroupCertificate n) :
    ∃ j : ℕ, n ≤ 2 * 3^(2*j+1) ∧ 3^(2*j+1) ≤ 2 * n := by
  obtain ⟨A, inst, fin, J, g, hu, hl, low, high, few⟩ := cert
  obtain ⟨j, hj⟩ := odd_group_order J g low high few
  exact ⟨j, hj ▸ hl, hj ▸ hu⟩

/-- An auxiliary group certificate criterion.
The thresholds allow convergence to the limiting coefficient from
either side as well as larger densities. -/
def NearOrderCertificates : Prop :=
  ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
    (∀ k : ℕ, Real.sqrt 3 / 2 - 1 / ((k : ℝ) + 1) ≤ density (n k)) →
      ∀ᶠ k in atTop, GroupCertificate (n k)

theorem rigidity_of_certificates (certs : NearOrderCertificates) : NearOrderRigidity := by
  intro n hn hd
  filter_upwards [certs n hn hd] with k hk
  exact odd_order_of_certificate hk

/-- Conditional on group recovery with the numerical estimates above. -/
theorem disproof_of_certificates (certs : NearOrderCertificates) : ¬ Statement :=
  disproof_of_rigidity (rigidity_of_certificates certs)

end Long713

end

-- Trim
section

/-
Degree trimming under a putative power law. Extend a bounded degree subgraph
until each omitted edge touches a saturated vertex. Cover all those edges
by a fixed number of induced graphs of small order.
-/
open SimpleGraph Finset Filter Topology Asymptotics
open scoped Classical
noncomputable section
namespace Long713.Trim

variable {n : ℕ}

/-- Adding one edge preserves a degree cap at unsaturated endpoints. -/
lemma add_edge_bound (G : SimpleGraph (Fin n)) (x y : Fin n) (d : ℕ)
    (hg : ∀ v, G.degree v ≤ d) (hx : G.degree x < d) (hy : G.degree y < d) :
    ∀ v, (G ⊔ edge x y).degree v ≤ d := by
  intro v
  rw [← card_neighborFinset_eq_degree]
  by_cases h : v = x ∨ v = y
  · rcases h with rfl | rfl
    · have t : (G ⊔ edge v y).neighborFinset v ⊆ insert y (G.neighborFinset v) := by
        intro w hw
        simp only [mem_neighborFinset,sup_adj,edge_adj,mem_insert] at *
        grind
      have c := (card_le_card t).trans (card_insert_le _ _)
      rw [card_neighborFinset_eq_degree] at c
      exact c.trans hx
    · have t : (G ⊔ edge x v).neighborFinset v ⊆ insert x (G.neighborFinset v) := by
        intro w hw
        simp only [mem_neighborFinset,sup_adj,edge_adj,mem_insert] at *
        grind
      have c := (card_le_card t).trans (card_insert_le _ _)
      rw [card_neighborFinset_eq_degree] at c
      exact c.trans hy
  · have t : (G ⊔ edge x y).neighborFinset v ⊆ G.neighborFinset v := by
      intro w hw
      simp only [mem_neighborFinset,sup_adj,edge_adj] at *
      grind
    exact (card_le_card t).trans ((G.card_neighborFinset_eq_degree v).le.trans (hg v))

lemma saturated_subgraph (G : SimpleGraph (Fin n)) (d : ℕ) :
    ∃ F : SimpleGraph (Fin n), F ≤ G ∧ (∀ v, F.degree v ≤ d) ∧
      ∀ x y, G.Adj x y → ¬ F.Adj x y → d ≤ F.degree x ∨ d ≤ F.degree y := by
  let p := fun F : SimpleGraph (Fin n) => F ≤ G ∧ ∀ v, F.degree v ≤ d
  have hp : ∃ F, p F := ⟨⊥,bot_le,by simp⟩
  obtain ⟨F,dec,hF⟩ := (exists_isExtremal_iff_exists p).mpr hp
  obtain ⟨hle,hdeg⟩ := hF.prop
  refine ⟨F,hle,hdeg,?_⟩
  intro x y hxy hne
  by_contra! ht
  have h' : p (F ⊔ edge x y) := ⟨sup_le hle ((edge_le_iff _).mpr (Or.inr hxy)),
    by convert! add_edge_bound F x y d hdeg ht.1 ht.2⟩
  exact (lt_sup_edge F x y hxy.ne hne).ne ((hF.le_iff_eq h').mp le_sup_left)

/-- A partition into k small parts, padded together with the high-degree set. -/
lemma cover_sets (k : ℕ) (hk : 0 < k) (Z : Finset (Fin n)) (hz : Z.card ≤ n/k+1)
    (hn : 2*(n/k+1) ≤ n) :
    ∃ T : Fin k → Finset (Fin n),
      (∀ i, Z ⊆ T i ∧ #(T i) = 2*(n/k+1)) ∧ ∀ v, ∃ i, v ∈ T i := by
  let B : Fin k → Finset (Fin n) := fun i : Fin k => {v : Fin n | v.val % k = i.val}
  have hb (i : Fin k) : (B i).card ≤ n/k+1 := by
    have bound (v : Fin n) : v.val / k < n/k+1 :=
      Nat.lt_succ_of_le (Nat.div_le_div_right v.isLt.le)
    let f := fun v : Fin n => (⟨v.val / k,bound v⟩ : Fin (n/k+1))
    have inj : Set.InjOn f ↑(B i) := by
      intro a ha b hb he
      have eq : a.val/k = b.val/k := congrArg Fin.val he
      have ea := (mem_filter.mp ha).2
      have eb := (mem_filter.mp hb).2
      have c := Nat.mod_add_div a.val k
      rw [ea,eq] at c
      have c' := Nat.mod_add_div b.val k
      rw [eb] at c'
      exact Fin.ext (c.symm.trans c')
    simpa using card_le_card_of_injOn (s := B i) (t := univ) f
      (fun _ _ => mem_univ _) inj
  have ex (i : Fin k) : ∃ t : Finset (Fin n), Z ∪ B i ⊆ t ∧ t.card = 2*(n/k+1) := by
    apply exists_superset_card_eq
    · exact (card_union_le _ _).trans (by have := hb i; omega)
    · simpa using hn
  choose T hT hT' using ex
  refine ⟨T,fun i => ⟨subset_union_left.trans (hT i), hT' i⟩,?_⟩
  intro v
  refine ⟨⟨v.val%k, Nat.mod_lt _ hk⟩, hT _ (mem_union_right _ ?_)⟩
  exact mem_filter.mpr ⟨mem_univ _,rfl⟩

def slice (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (G.induce (T : Set (Fin n))).edgeFinset.image (Sym2.map Subtype.val)

lemma slice_mem {G : SimpleGraph (Fin n)} {T : Finset (Fin n)} {x y : Fin n}
    (he : G.Adj x y) (hx : x ∈ T) (hy : y ∈ T) : s(x,y) ∈ slice G T := by
  apply mem_image.mpr
  refine ⟨s((⟨x,hx⟩ : (T : Set (Fin n))), (⟨y,hy⟩ : (T : Set (Fin n)))), ?_, rfl⟩
  rw [mem_edgeFinset,mem_edgeSet,induce_adj]
  exact he

lemma slice_bound (G : SimpleGraph (Fin n)) (hG : H.Free G) (T : Finset (Fin n)) :
    (slice G T).card ≤ extremalNumber T.card H := by
  have h : H.Free (G.induce (T : Set (Fin n))) :=
    fun hc => hG (hc.trans ⟨Copy.induce G _⟩)
  have hc := card_edgeFinset_le_extremalNumber h
  rw [show Fintype.card (T : Set (Fin n)) = T.card from Fintype.card_coe T] at hc
  exact card_image_le.trans hc

lemma edge_cover (G F : SimpleGraph (Fin n)) (hG : H.Free G)
    (k d : ℕ) (hk : 0 < k) (hn : 2*(n/k+1) ≤ n)
    (hs : ∀ x y, G.Adj x y → ¬ F.Adj x y → d ≤ F.degree x ∨ d ≤ F.degree y)
    (hz : #{v | d ≤ F.degree v} ≤ n/k+1) :
    G.edgeFinset.card ≤ F.edgeFinset.card + k * extremalNumber (2*(n/k+1)) H := by
  obtain ⟨T,ht,hc⟩ := cover_sets k hk _ hz hn
  have he : G.edgeFinset ⊆ F.edgeFinset ∪ univ.biUnion (fun i => slice G (T i)) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_union,mem_edgeFinset,mem_edgeSet,mem_edgeFinset,mem_edgeSet]
      intro hxy
      by_cases hf : F.Adj x y
      · exact Or.inl hf
      right
      apply mem_biUnion.mpr
      rcases hs x y hxy hf with hx | hy
      · obtain ⟨i,hi⟩ := hc y
        exact ⟨i,mem_univ _,slice_mem hxy ((ht i).1 (mem_filter.mpr ⟨mem_univ _,hx⟩)) hi⟩
      · obtain ⟨i,hi⟩ := hc x
        exact ⟨i,mem_univ _,slice_mem hxy hi ((ht i).1 (mem_filter.mpr ⟨mem_univ _,hy⟩))⟩
  refine (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl
    (card_biUnion_le.trans ?_)))
  have h (i : Fin k) : (slice G (T i)).card ≤ extremalNumber (2*(n/k+1)) H := by
    rw [← (ht i).2]
    exact slice_bound _ hG _
  simpa using sum_le_sum (s := univ) fun i _ => h i

lemma few_saturated (F : SimpleGraph (Fin n)) (k : ℕ) (hk : 0 < k)
    (h : (∑ v, F.degree v) < 2*n*(n.sqrt+1)) :
    #{v | 2*k*(n.sqrt+1) ≤ F.degree v} ≤ n/k+1 := by
  let d := 2*k*(n.sqrt+1)
  let Z : Finset (Fin n) := {v | d ≤ F.degree v}
  have t : Z.card * d ≤ ∑ v, F.degree v := by
    calc
      _ = ∑ _v ∈ Z, d := by simp
      _ ≤ ∑ v ∈ Z, F.degree v := sum_le_sum fun _ hv => (mem_filter.mp hv).2
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have b : Z.card*k ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*(n.sqrt+1) by omega)
    rw [show Z.card*k*(2*(n.sqrt+1)) = Z.card*d by unfold d; ring,
      show n*(2*(n.sqrt+1)) = 2*n*(n.sqrt+1) by ring]
    exact t.trans h.le
  exact ((Nat.le_div_iff_mul_le hk).mpr b).trans (Nat.le_succ _)

lemma enough {m : ℕ} (hm : 2*n*(n.sqrt+1) ≤ m) :
    (3*10^90-1)*n^3 ≤ 10^90*m^2 := by
  have hs : n ≤ (n.sqrt+1)^2 := (Nat.lt_succ_sqrt n).le.trans (sq _).ge
  calc
    _ ≤ 10^90 * (2*n)^2 * n := by
      rw [show 10^90 * (2*n)^2 * n = (4*10^90)*n^3 by ring]
      apply Nat.mul_le_mul_right
      omega
    _ ≤ 10^90 * (2*n)^2 * (n.sqrt+1)^2 := Nat.mul_le_mul_left _ hs
    _ ≤ _ := by
      rw [mul_assoc,← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)

lemma after_loss {e f loss : ℕ}
    (he : (3*10^92-1)*n^3 ≤ 10^92*(2*e)^2)
    (hl : 10^92*loss ≤ e) (hf : e ≤ f + loss) :
    (3*10^90-1)*n^3 ≤ 10^90*(2*f)^2 := by
  have h : (10^92-1)*(2*e) ≤ 10^92*(2*f) := by omega
  have h' := Nat.pow_le_pow_left h 2
  rw [mul_pow,mul_pow (10^92)] at h'
  omega

/-- Finite trimming, assuming only the lower bound at n and the
comparison with the extremal number at the smaller order. -/
theorem finite_trim (k : ℕ) (hk : 0 < k) (hn : 2*(n/k+1) ≤ n)
    (he : (3*10^92-1)*n^3 ≤ 10^92*(2*extremalNumber n H)^2)
    (hl : 10^92*(k*extremalNumber (2*(n/k+1)) H) ≤ extremalNumber n H) :
    ∃ G : SimpleGraph (Fin n), H.Free G ∧
      (∀ v, G.degree v ≤ 2*k*(n.sqrt+1)) ∧
      (3*10^90-1)*n^3 ≤ 10^90*(∑ v, G.degree v)^2 := by
  have hh : H ≠ ⊥ := by
    intro e
    have h := incident (v := point 0 0) 0 0 0 (Or.inl rfl)
    rw [e] at h
    exact h
  obtain ⟨G,dec,hG⟩ := exists_isExtremal_free (V := Fin n) hh
  obtain ⟨F,hF,hdeg,hs⟩ := saturated_subgraph G (2*k*(n.sqrt+1))
  have hg : H.Free G := hG.prop
  have free : H.Free F := fun hc => hg (hc.trans ⟨Copy.ofLE _ _ hF⟩)
  refine ⟨F,free,hdeg,?_⟩
  by_cases h : 2*n*(n.sqrt+1) ≤ ∑ v, F.degree v
  · exact enough h
  have ht := edge_cover G F hg k _ hk hn hs (few_saturated F k hk (not_le.mp h))
  have hc := card_edgeFinset_of_isExtremal_free hG
  rw [Fintype.card_fin] at hc
  rw [F.sum_degrees_eq_twice_card_edges]
  apply after_loss he hl
  rw [← hc]
  convert! ht

/-- The odd powers preclude exponents below 3/2. -/
lemma exponent {α c : ℝ}
    (ht : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α)) : 3/2 ≤ α := by
  by_contra! ha
  obtain ⟨φ,hφ,he⟩ := ht.exists_eq_mul
  have hf : ∀ᶠ n : ℕ in atTop, density n = φ n * (c * (n:ℝ) ^ (α - 3/2)) := by
    filter_upwards [he, eventually_gt_atTop 0] with n hn hn0
    change (extremalNumber n H : ℝ) = φ n * (c * (n:ℝ) ^ α) at hn
    unfold density
    have hpos : 0 < (n:ℝ) := by exact_mod_cast hn0
    rw [hn, Real.rpow_sub hpos, show (3:ℝ)/2 = 1 + 1/2 by norm_num,
      Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]
    ring
  have ht0 : Tendsto (fun n : ℕ => (n:ℝ) ^ (α - 3/2)) atTop (𝓝 0) := by
    rw [← neg_sub]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
  have td : Tendsto density atTop (𝓝 0) := by
    apply (tendsto_congr' hf).mpr
    simpa using hφ.mul (ht0.const_mul c)
  have hp : 0 < Real.sqrt 3 / 4 := by positivity
  obtain ⟨n,h₁,h₂⟩ := ((infinitely_often_large (show Real.sqrt 3 / 4 < Real.sqrt 3 / 2 by linarith)).and_eventually (td.eventually
    (gt_mem_nhds hp))).exists
  exact lt_asymm h₁ h₂

/-- A fixed relative loss is permissible below the odd-order threshold. -/
lemma density_large {α c : ℝ} (hc : 0 < c)
    (ht : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    ∀ᶠ n : ℕ in atTop, (3*10^92-1)*n^3 ≤ 10^92*(2*extremalNumber n H)^2 := by
  let B : ℝ := 10^92
  have hb : 0 < B := by unfold B; positivity
  have h₀ : 0 ≤ (3*B-1)/B := by unfold B; norm_num
  have h₁ : Real.sqrt ((3*B-1)/B) / 2 < Real.sqrt 3 / 2 :=
    div_lt_div_of_pos_right (Real.sqrt_lt_sqrt h₀
      ((div_lt_iff₀ hb).mpr (by linarith))) (by norm_num)
  filter_upwards [power_law_floor hc ht _ h₁, eventually_gt_atTop 0] with n hn hn'
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn'
  unfold density at hn
  have h₂ := (div_lt_div_iff₀ (by norm_num : (0:ℝ)<2)
    (by positivity : 0 < (n:ℝ) * Real.sqrt n)).mp hn
  rw [mul_comm _ (2:ℝ)] at h₂
  have h₃ := pow_le_pow_left₀ (by positivity) h₂.le 2
  rw [mul_pow, Real.sq_sqrt h₀, mul_pow, Real.sq_sqrt hn0.le,
      ← pow_succ, div_mul_eq_mul_div, div_le_iff₀ hb, mul_comm ((2 * (extremalNumber n H : ℝ))^2) B] at h₃
  unfold B at h₃
  rw [show (3:ℝ)*10^92-1 = ↑(3*10^92-1 : ℕ) by norm_num] at h₃
  exact_mod_cast h₃

lemma scaling {α : ℝ} (ha : 3/2 ≤ α) (L m n : ℕ) (hl : 1 ≤ L)
    (hm : m*L^2 ≤ n) : (m:ℝ)^α * (L:ℝ)^3 ≤ (n:ℝ)^α := by
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hl
  have hpow : (L:ℝ)^3 ≤ ((L:ℝ)^2)^α := by
    rw [← Real.rpow_natCast_mul, ← Real.rpow_natCast] <;> try positivity
    apply Real.rpow_le_rpow_of_exponent_le hl'
    push_cast
    linarith
  calc
    _ ≤ (m:ℝ)^α * ((L:ℝ)^2)^α := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ((m:ℝ)*L^2)^α := (Real.mul_rpow (by positivity) (by positivity)).symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) (by linarith)

lemma loss_bound {α c : ℝ} (hc : 0 < c)
    (ht : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop,
      2*(n/k+1) ≤ n ∧ 10^92*(k*extremalNumber (2*(n/k+1)) H) ≤ extremalNumber n H := by
  let L : ℕ := 10^94
  let k := 4*L^2
  have hl : 1 ≤ L := by unfold L; norm_num
  have hk : 0 < k := by unfold k L; positivity
  have hL : 4*10^92*k ≤ L^3 := by unfold k L; norm_num
  refine ⟨k,hk,?_⟩
  obtain ⟨φ,hφ,he⟩ := ht.exists_eq_mul
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and ((hφ.eventually
    (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))).and
    (hφ.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)))))
  filter_upwards [eventually_ge_atTop (N*k),eventually_ge_atTop k] with n hn hn'
  let m := 2*(n/k+1)
  have hmk : m*L^2 ≤ n := by
    have h₀ : 1 ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hn')
    calc
      _ ≤ (4*(n/k))*L^2 := Nat.mul_le_mul_right _ (by unfold m; omega)
      _ = k*(n/k) := by unfold k; ring
      _ ≤ _ := Nat.mul_div_le _ _
  have hmn : m ≤ n := (Nat.le_mul_of_pos_right _ (by have : 0 < L := hl; positivity)).trans hmk
  have hnm : N ≤ m := by
    have := (Nat.le_div_iff_mul_le hk).mpr hn
    unfold m
    omega
  refine ⟨hmn,?_⟩
  obtain ⟨hem,_,hum⟩ := hN m hnm
  obtain ⟨hen,hln,_⟩ := hN n (hnm.trans hmn)
  change (extremalNumber m H : ℝ) = φ m * (c * (m : ℝ)^α) at hem
  change (extremalNumber n H : ℝ) = φ n * (c * (n : ℝ)^α) at hen
  have hcmp : (10:ℝ)^92 * (k * (extremalNumber m H : ℝ)) ≤
      (extremalNumber n H : ℝ) := by
    rw [hem,hen]
    have hs : 4*(10:ℝ)^92*(k:ℝ) ≤ (L:ℝ)^3 := by exact_mod_cast hL
    calc
      _ ≤ (10:ℝ)^92 * (k * (2 * (c * (m : ℝ)^α))) := by gcongr
      _ = 1/2 * (c * ((m:ℝ)^α * (4*10^92*k))) := by ring
      _ ≤ 1/2 * (c * ((m:ℝ)^α * (L:ℝ)^3)) := by gcongr
      _ ≤ 1/2 * (c * (n:ℝ)^α) := by
        gcongr
        exact scaling (exponent ht) L m n hl hmk
      _ ≤ _ := by gcongr
  exact_mod_cast hcmp

end Long713.Trim

namespace Long713

/-- Any hypothetical power law implies an eventually available family of
bounded-degree hosts with edge density close to the sharp coefficient. -/
theorem trimmed_of_power_law {α c : ℝ} (hc : 0 < c)
    (ht : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      H.Free G ∧ (∀ v, G.degree v ≤ C*(n.sqrt+1)) ∧
      (3*10^90-1)*n^3 ≤ 10^90*(∑ v, G.degree v)^2 := by
  obtain ⟨k,hk,hk'⟩ := Trim.loss_bound hc ht
  refine ⟨2*k,by omega,?_⟩
  filter_upwards [Trim.density_large hc ht,hk'] with n he hl
  exact Trim.finite_trim k hk hl.1 he hl.2

end Long713

end
end

-- Moment
section

/-
# Local third moment for the coupled polygons

A triple is bad when its common neighborhood has fewer than 1793 vertices.
We use a greedy reassignment of the witness vertices of the specific graph H,
then count incidences between bad triples and large common neighborhoods.
-/

open SimpleGraph Finset
open scoped Classical
namespace Long713

/-- Reassign the images of the vertices in S one by one, retaining injectivity.
At a particular step it suffices to avoid the images of all other vertices. -/
lemma reassign_injection {ι V : Type*} [Fintype ι] [Fintype V]
    (f : ι → V) (hf : Function.Injective f) (S : Finset ι) (P : ι → V → Prop)
    [∀ i, DecidablePred (P i)]
    (many : ∀ i ∈ S, Fintype.card ι ≤ (univ.filter (P i)).card) :
    ∃ g : ι → V, Function.Injective g ∧
      (∀ i ∈ S, P i (g i)) ∧ ∀ i ∉ S, g i = f i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨f, hf, by simp, fun _ _ => rfl⟩
  | @insert i S hi ih =>
    obtain ⟨g,hg,hgS,hgF⟩ := ih fun j hj => many j (mem_insert_of_mem hj)
    have small : ((univ.erase i).image g).card < (univ.filter (P i)).card := by
      refine lt_of_le_of_lt card_image_le (lt_of_lt_of_le ?_ (many i (mem_insert_self _ _)))
      exact card_erase_lt_of_mem (mem_univ i)
    obtain ⟨y,hy,hy'⟩ := exists_mem_notMem_of_card_lt_card small
    have ny (j : ι) (hj : j ≠ i) : g j ≠ y := by
      intro e
      exact hy' (mem_image.mpr ⟨j,mem_erase.mpr ⟨hj,mem_univ _⟩,e⟩)
    refine ⟨fun j => if j = i then y else g j, ?_, ?_, ?_⟩
    · intro a b hab
      by_cases ha : a = i <;> by_cases hb : b = i
      · exact ha.trans hb.symm
      · exact False.elim (ny b hb (by simpa only [if_pos ha,if_neg hb] using hab.symm))
      · exact False.elim (ny a ha (by simpa only [if_neg ha,if_pos hb] using hab))
      · exact hg (by simpa only [if_neg ha,if_neg hb] using hab)
    · intro j hj
      dsimp only
      split
      · subst j; exact (mem_filter.mp hy).2
      · exact hgS j ((mem_insert.mp hj).resolve_left (by assumption))
    · intro j hj
      simp only [mem_insert,not_or] at hj
      simp only [if_neg hj.1]
      exact hgF j hj.2

lemma witness_indices {j j' : Fin 2} {i i' : Fin 256} {k k' : Fin 2}
    (e : wit j i k = wit j' i' k') : j = j' ∧ i = i' ∧ k = k' := by
  have he := congrArg Fin.val e
  simp only [wit] at he
  omega

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Vertices adjacent to every element of a finite set. -/
noncomputable def commonSet (A : Finset V) : Finset V :=
  univ.filter fun y => ∀ x ∈ A, G.Adj x y

/-- The family of bad triples supported on A. -/
noncomputable def badTriples (A : Finset V) : Finset (Finset V) :=
  (A.powersetCard 3).filter fun T => (commonSet G T).card < 1793

/-- If every triple among 1793 vertices has at least 1793 common neighbors,
the host contains a copy of H. -/
lemma copy_of_rich_triples (A : Finset V) (hA : A.card = 1793)
    (rich : ∀ T ∈ A.powersetCard 3, 1793 ≤ (commonSet G T).card) :
    Nonempty (H.Copy G) := by
  let e := (Finset.equivFinOfCardEq hA).symm
  let f : Fin 1793 → V := fun i => (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hmem (v : Fin 1793) : f v ∈ A := (e v).property
  let S := univ.filter fun v => ∃ j i k, v = wit j i k
  let P := fun (v : Fin 1793) (y : V) =>
    ∀ j i k, v = wit j i k → ∀ u, InTriple j i u → G.Adj (f u) y
  have many (v : Fin 1793) (hv : v ∈ S) :
      Fintype.card (Fin 1793) ≤ (univ.filter (P v)).card := by
    obtain ⟨j,i,k,rfl⟩ := (mem_filter.mp hv).2
    let T : Finset V := {f (point j i.val), f (point j (i.val+1)), f (label j i.val)}
    have ht : T ∈ A.powersetCard 3 := by
      refine mem_powersetCard.mpr ⟨?_,?_⟩
      · intro u hu
        simp only [T,mem_insert,mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> exact hmem _
      · simp [T,hf.eq_iff,consecutive_ne j i,point_ne_label]
    rw [Fintype.card_fin]
    refine le_trans (rich T ht) (card_le_card ?_)
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro j' i' k' he u hu
    obtain ⟨rfl,rfl,rfl⟩ := witness_indices he
    apply (mem_filter.mp hy).2
    rcases hu with rfl | rfl | rfl <;> simp [T]
  obtain ⟨g,hg,hP,fix⟩ := reassign_injection f hf S P many
  have adj {v : Fin 1793} (j : Fin 2) (i : Fin 256) (k : Fin 2) (hv : InTriple j i v) :
      G.Adj (g v) (g (wit j i k)) := by
    have hn : v ∉ S := by
      intro h
      obtain ⟨j',i',k',rfl⟩ := (mem_filter.mp h).2
      exact wit_ge j' i' k' (triple_lt hv)
    rw [fix _ hn]
    exact hP _ (mem_filter.mpr ⟨mem_univ _,j,i,k,rfl⟩) j i k rfl v hv
  refine ⟨⟨⟨g,?_⟩,hg⟩⟩
  intro v w hvw
  rcases ((fromRel_adj _ _ _).mp hvw).2 with ⟨j,i,k,h,rfl⟩ | ⟨j,i,k,h,rfl⟩
  · exact adj j i k h
  · exact (adj j i k h).symm

theorem exists_bad_triple (hfree : H.Free G) (A : Finset V) (hA : A.card = 1793) :
    (badTriples G A).Nonempty := by
  by_contra h
  apply hfree
  apply copy_of_rich_triples G A hA
  intro T hT
  exact le_of_not_gt fun ht => h ⟨T,mem_filter.mpr ⟨hT,ht⟩⟩

/-- A lower bound on the number of bad triples, obtained by covering all
1793-subsets of A and counting how often each triple can occur. -/
theorem bad_triples_cover (hfree : H.Free G) (A : Finset V) (hA : 1793 ≤ A.card) :
    A.card.choose 3 ≤ (badTriples G A).card * Nat.choose 1793 3 := by
  let R := fun U T : Finset V => T ⊆ U
  have hit (U) (hU : U ∈ A.powersetCard 1793) :
      1 ≤ ((badTriples G A).bipartiteAbove R U).card := by
    obtain ⟨sub,cu⟩ := mem_powersetCard.mp hU
    obtain ⟨T,hT⟩ := exists_bad_triple G hfree U cu
    obtain ⟨ht,hb⟩ := mem_filter.mp hT
    exact card_pos.mpr ⟨T,(mem_bipartiteAbove R).mpr
      ⟨mem_filter.mpr ⟨powersetCard_mono sub ht,hb⟩,(mem_powersetCard.mp ht).1⟩⟩
  have cap (T) (hT : T ∈ badTriples G A) :
      ((A.powersetCard 1793).bipartiteBelow R T).card ≤
        (A.card - 3).choose (1793 - 3) := by
    obtain ⟨sub,ct⟩ := mem_powersetCard.mp (mem_filter.mp hT).1
    change ((A.powersetCard 1793).filter (T ⊆ ·)).card ≤ _
    rw [card_filter_powersetCard_subset T A 1793 sub (by omega),ct]
  have hc := card_mul_le_card_mul R hit cap
  rw [card_powersetCard,mul_one] at hc
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show 1793-3 ≤ A.card-3 by omega))
  rw [← Nat.choose_mul (show 3 ≤ 1793 by decide),mul_right_comm (badTriples G A).card]
  exact Nat.mul_le_mul_right _ hc

/-- All occurrences of a bad triple in the sets A ∩ N(p) are indexed by
its common neighbors. This double count includes p = x when A = N(x). -/
theorem sum_bad_inter (A : Finset V) :
    ∑ p : V, (badTriples G (A ∩ G.neighborFinset p)).card ≤
      A.card.choose 3 * 1792 := by
  let R := fun (p : V) (T : Finset V) => ∀ a ∈ T, G.Adj a p
  have row (p : V) :
      badTriples G (A ∩ G.neighborFinset p) = (badTriples G A).bipartiteAbove R p := by
    ext T
    rw [mem_bipartiteAbove, badTriples,badTriples,mem_filter,mem_filter,
      mem_powersetCard,mem_powersetCard]
    constructor
    · rintro ⟨⟨sub,ct⟩,hb⟩
      refine ⟨⟨⟨sub.trans inter_subset_left,ct⟩,hb⟩,?_⟩
      intro a ha
      exact ((G.mem_neighborFinset p a).mp (mem_inter.mp (sub ha)).2).symm
    · rintro ⟨⟨⟨sub,ct⟩,hb⟩,hR⟩
      exact ⟨⟨fun a ha => mem_inter.mpr ⟨sub ha,(G.mem_neighborFinset p a).mpr (hR a ha).symm⟩,ct⟩,hb⟩
  simp_rw [row]
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R]
  calc
    _ ≤ ∑ _T ∈ badTriples G A, (1792 : ℕ) := by
      refine sum_le_sum fun T hT => ?_
      change (commonSet G T).card ≤ 1792
      exact Nat.le_of_lt_succ (mem_filter.mp hT).2
    _ = (badTriples G A).card * 1792 := by simp only [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans_eq (card_powersetCard 3 A))

/-- A convenient numerical comparison, using s ≤ 2(s−2) for s ≥ 4. -/
lemma cube_le_choose_three {s : ℕ} (hs : 4 ≤ s) : s^3 ≤ 48 * s.choose 3 := by
  calc
    _ ≤ (2*(s+1-3))^3 := Nat.pow_le_pow_left (by omega) _
    _ = 2^3 * (s+1-3)^3 := mul_pow _ _ _
    _ ≤ 2^3 * s.descFactorial 3 := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial s 3)
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose,← mul_assoc]; rfl

/-- The codegree, including the natural diagonal value d(x). -/
noncomputable def momentCodegree (x p : V) : ℕ :=
  (G.neighborFinset x ∩ G.neighborFinset p).card

/-- An explicit constant for the third moment. -/
def momentConstant : ℕ := 48 * Nat.choose 1793 3 * 1792

/-- Pointwise local third moment. This estimate also counts the diagonal. -/
theorem local_cubic_moment (hfree : H.Free G) (x : V) :
    (∑ p : V, if 1793 ≤ momentCodegree G x p then (momentCodegree G x p)^3 else 0)
      ≤ momentConstant * (G.degree x)^3 := by
  let A := G.neighborFinset x
  calc
    _ ≤ ∑ p : V, (48 * Nat.choose 1793 3) * (badTriples G (A ∩ G.neighborFinset p)).card := by
      refine sum_le_sum fun p _ => ?_
      split
      · next hs =>
        apply le_trans (cube_le_choose_three (by omega : 4 ≤ momentCodegree G x p))
        rw [mul_assoc,mul_comm (Nat.choose 1793 3)]
        exact Nat.mul_le_mul_left _ (bad_triples_cover G hfree _ hs)
      · exact Nat.zero_le _
    _ ≤ (48 * Nat.choose 1793 3) * (A.card.choose 3 * 1792) := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (sum_bad_inter G A)
    _ ≤ (48 * Nat.choose 1793 3) * (A.card^3 * 1792) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))
    _ = _ := by
      rw [mul_comm (A.card ^ 3), ← mul_assoc, show A.card = G.degree x from
        card_neighborFinset_eq_degree _ _]
      rfl

/-- Equation (7) for the actual forbidden graph, in ordered-pair form
with an explicit constant. The diagonal terms can also be included. -/
theorem cubic_moment (hfree : H.Free G) (D : ℕ) (hD : ∀ x : V, G.degree x ≤ D) :
    (∑ x : V, ∑ p : V, if 1793 ≤ momentCodegree G x p then (momentCodegree G x p)^3 else 0)
      ≤ momentConstant * Fintype.card V * D^3 := by
  calc
    _ ≤ ∑ _x : V, momentConstant * D^3 := by
      refine sum_le_sum fun x _ => ?_
      exact (local_cubic_moment G hfree x).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (hD x) _))
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul,mul_left_comm,← mul_assoc]

/-- A class of ordered pairs with common neighborhoods of size at least m
pays a factor m² in the cubic moment. -/
theorem moment_class_bound (hfree : H.Free G) (D m : ℕ) (hD : ∀ x : V, G.degree x ≤ D)
    (hm : 1793 ≤ m) (C : Finset (V × V))
    (hC : ∀ q ∈ C, m ≤ momentCodegree G q.1 q.2) :
    m^2 * (∑ q ∈ C, momentCodegree G q.1 q.2) ≤
      momentConstant * Fintype.card V * D^3 := by
  let f (q : V × V) := if 1793 ≤ momentCodegree G q.1 q.2 then
    (momentCodegree G q.1 q.2)^3 else 0
  calc
    _ ≤ ∑ q ∈ C, f q := by
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      dsimp only [f]
      rw [if_pos (hm.trans (hC q hq)),pow_succ _ 2]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hC q hq) _)
    _ ≤ ∑ q : V × V, f q :=
      sum_le_sum_of_subset_of_nonneg (subset_univ C) fun _ _ _ => Nat.zero_le _
    _ ≤ _ := by rw [Fintype.sum_prod_type]; exact cubic_moment G hfree D hD

/-- Unrestricted first moment for ordered pairs, including the diagonal. -/
theorem first_moment_bound (D : ℕ) (hD : ∀ x : V, G.degree x ≤ D) :
    (∑ x : V, ∑ p : V, momentCodegree G x p) ≤ Fintype.card V * D^2 := by
  have row (x : V) : (∑ p : V, momentCodegree G x p) ≤ D^2 := by
    let R := fun p y => G.Adj p y
    have eq (p : V) : G.neighborFinset x ∩ G.neighborFinset p =
        (G.neighborFinset x).bipartiteAbove R p := by
      ext y; simp [R]
    simp_rw [momentCodegree,eq]
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R]
    calc
      _ ≤ ∑ _y ∈ G.neighborFinset x, D := by
        refine sum_le_sum fun y _ => ?_
        have col : univ.bipartiteBelow R y = G.neighborFinset y := by
          ext p
          simp [R,adj_comm]
        rw [col,card_neighborFinset_eq_degree]
        exact hD y
      _ ≤ D^2 := by
        rw [sum_const,smul_eq_mul,card_neighborFinset_eq_degree,pow_two]
        exact Nat.mul_le_mul_right _ (hD x)
  simpa only [sum_const,smul_eq_mul,card_univ] using sum_le_sum (s := univ) (fun x _ => row x)

end Long713

end

-- MomentPacking
section

/-
# Four-point packings in common neighborhoods

The witness pairs are ordered, as are the pairs used to charge discarded
blocks. A maximal packing in W has at least |W|(|W|−1)/72 blocks.
-/

open SimpleGraph Finset
open scoped Classical
namespace Long713

variable {V : Type*} [DecidableEq V]

/-- A packing of four-subsets in which each pair occurs at most once. -/
structure QuadPacking (W : Finset V) (F : Finset (Finset V)) : Prop where
  four : F ⊆ W.powersetCard 4
  unique_pair : ∀ Q ∈ F, ∀ Q' ∈ F, ∀ T : Finset V,
    T.card = 2 → T ⊆ Q → T ⊆ Q' → Q = Q'

/-- A packing can be chosen so that every four-subset meets a used pair. -/
theorem exists_quad_cover (W : Finset V) :
    ∃ F : Finset (Finset V), QuadPacking W F ∧
      ∀ Q ∈ W.powersetCard 4, ∃ Q' ∈ F, ∃ T ∈ Q'.powersetCard 2, T ⊆ Q := by
  let S := (W.powersetCard 4).powerset.filter (QuadPacking W)
  have h0 : ∅ ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    ⟨empty_subset _,by simp⟩⟩
  obtain ⟨F,hF,hmax⟩ := exists_max_image S Finset.card ⟨∅,h0⟩
  have pack := (mem_filter.mp hF).2
  refine ⟨F,pack,?_⟩
  intro Q hQ
  by_cases yes : Q ∈ F
  · obtain ⟨T,sub,ct⟩ := exists_subset_card_eq (show 2 ≤ Q.card by
      rw [(mem_powersetCard.mp hQ).2]; decide)
    exact ⟨Q,yes,T,mem_powersetCard.mpr ⟨sub,ct⟩,sub⟩
  by_contra nhit
  have sub : insert Q F ⊆ W.powersetCard 4 := insert_subset hQ pack.four
  have larger : insert Q F ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr sub,sub,?_⟩
    intro A hA B hB T ct ha hb
    rcases mem_insert.mp hA with rfl | a <;> rcases mem_insert.mp hB with rfl | b
    · rfl
    · exact False.elim (nhit ⟨B,b,T,mem_powersetCard.mpr ⟨hb,ct⟩,ha⟩)
    · exact False.elim (nhit ⟨A,a,T,mem_powersetCard.mpr ⟨ha,ct⟩,hb⟩)
    · exact pack.unique_pair _ a _ b _ ct ha hb
  have h := hmax _ larger
  rw [card_insert_of_notMem yes] at h
  exact Nat.not_succ_le_self _ h

/-- Fix a maximal packing once for each W. -/
noncomputable def packedQuads (W : Finset V) : Finset (Finset V) :=
  (exists_quad_cover W).choose

theorem packedQuads_spec (W : Finset V) : QuadPacking W (packedQuads W) :=
  (exists_quad_cover W).choose_spec.1

/-- The number of pairs in W is at most 36 times the number of blocks. -/
theorem packedQuads_pair_count (W : Finset V) (hw : 4 ≤ W.card) :
    W.card.choose 2 ≤ (packedQuads W).card * 36 := by
  let F := packedQuads W
  let used := F.biUnion fun Q => Q.powersetCard 2
  let R := fun Q T : Finset V => T ⊆ Q
  have hit (Q) (hQ : Q ∈ W.powersetCard 4) : 1 ≤ (used.bipartiteAbove R Q).card := by
    obtain ⟨B,hB,T,hT,sub⟩ := (exists_quad_cover W).choose_spec.2 Q hQ
    exact card_pos.mpr ⟨T,(mem_bipartiteAbove R).mpr
      ⟨mem_biUnion.mpr ⟨B,hB,hT⟩,sub⟩⟩
  have cap (T) (hT : T ∈ used) :
      ((W.powersetCard 4).bipartiteBelow R T).card ≤ (W.card-2).choose (4-2) := by
    obtain ⟨B,hB,hT'⟩ := mem_biUnion.mp hT
    obtain ⟨sub,ct⟩ := mem_powersetCard.mp hT'
    have htw := sub.trans (mem_powersetCard.mp ((packedQuads_spec W).four hB)).1
    change ((W.powersetCard 4).filter (T ⊆ ·)).card ≤ _
    rw [card_filter_powersetCard_subset T W 4 htw (by omega),ct]
  have hc := card_mul_le_card_mul R hit cap
  rw [card_powersetCard,mul_one] at hc
  have hu : used.card ≤ F.card * 6 := by
    calc
      _ ≤ ∑ Q ∈ F, (Q.powersetCard 2).card := card_biUnion_le
      _ = ∑ _Q ∈ F, (6 : ℕ) := by
        refine sum_congr rfl fun Q hQ => ?_
        rw [card_powersetCard, (mem_powersetCard.mp ((packedQuads_spec W).four hQ)).2]
        decide
      _ = _ := by simp only [sum_const,smul_eq_mul]
  have hr : W.card.choose 2 ≤ used.card * Nat.choose 4 2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show 4-2 ≤ W.card-2 by omega))
    rw [← Nat.choose_mul (show 2 ≤ 4 by decide),mul_right_comm used.card]
    exact Nat.mul_le_mul_right _ hc
  calc
    _ ≤ _ := hr
    _ ≤ F.card * 6 * Nat.choose 4 2 := Nat.mul_le_mul_right _ hu
    _ = _ := by rw [mul_assoc]; rfl

theorem packedQuads_count (W : Finset V) (hw : 4 ≤ W.card) :
    W.card * (W.card - 1) ≤ 72 * (packedQuads W).card := by
  have hc := Nat.mul_le_mul_left (Nat.factorial 2) (packedQuads_pair_count W hw)
  rw [← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_succ, Nat.descFactorial_one] at hc
  rw [mul_comm]
  have hf : Nat.factorial 2 = 2 := rfl
  rw [hf] at hc
  omega

lemma packedQuads_square (W : Finset V) (hw : 4 ≤ W.card) :
    W.card ^ 2 ≤ 96 * (packedQuads W).card := by
  have h := packedQuads_count W hw
  have hh := Nat.mul_le_mul_left W.card hw
  rw [Nat.mul_sub,Nat.mul_one] at h
  rw [pow_two]
  omega

/-- A specified pair of distinct points determines at most one block. -/
lemma QuadPacking.eq_of_mem {W : Finset V} {F : Finset (Finset V)}
    (h : QuadPacking W F) {Q Q' : Finset V} (a : Q ∈ F) (b : Q' ∈ F)
    {x y : V} (ne : x ≠ y) (hx : x ∈ Q) (hy : y ∈ Q)
    (hx' : x ∈ Q') (hy' : y ∈ Q') : Q = Q' := by
  exact h.unique_pair Q a Q' b {x,y} (by simp [ne])
    (insert_subset hx (singleton_subset_iff.mpr hy))
    (insert_subset hx' (singleton_subset_iff.mpr hy'))

/-- At most |W| blocks of a packing can use a prescribed point. -/
lemma QuadPacking.through_point {W : Finset V} {F : Finset (Finset V)}
    (h : QuadPacking W F) (x : V) :
    (F.filter fun Q => x ∈ Q).card ≤ W.card := by
  let R := fun (Q : Finset V) y => y ∈ Q ∧ y ≠ x
  apply card_le_card_of_forall_subsingleton R
  · intro Q hQ
    obtain ⟨sub,ct⟩ := mem_powersetCard.mp (h.four (mem_filter.mp hQ).1)
    obtain ⟨y,hy,hy'⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset V).card < Q.card by rw [ct,card_singleton]; decide)
    exact ⟨y,sub hy,hy,fun e => hy' (mem_singleton.mpr e)⟩
  · intro y _ Q hQ Q' hQ'
    obtain ⟨a,h₁⟩ := mem_filter.mp hQ.1
    obtain ⟨b,h₂⟩ := mem_filter.mp hQ'.1
    obtain ⟨hy,ne⟩ := hQ.2
    exact h.eq_of_mem a b ne hy h₁ hQ'.2.1 h₂

variable [Fintype V] (G : SimpleGraph V) (m : ℕ)

/-- All ordered high pairs. -/
noncomputable def highMomentPairs : Finset (V × V) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ m ≤ momentCodegree G p.1 p.2

/-- Low ordered witness pairs supporting a four-subset. -/
noncomputable def lowQuadPairs : Finset (V × V) :=
  univ.filter fun p => p.1 ≠ p.2 ∧
    4 ≤ momentCodegree G p.1 p.2 ∧ momentCodegree G p.1 p.2 < m

/-- A block survives if it has no high pair. -/
def quadClean (Q : Finset V) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → momentCodegree G x y < m

noncomputable def cleanQuads (u v : V) : Finset (Finset V) :=
  (packedQuads (G.neighborFinset u ∩ G.neighborFinset v)).filter (quadClean G m)

theorem cleanQuads_spec (u v : V) :
    QuadPacking (G.neighborFinset u ∩ G.neighborFinset v) (cleanQuads G m u v) := by
  have hp := packedQuads_spec (G.neighborFinset u ∩ G.neighborFinset v)
  exact ⟨(filter_subset _ _).trans hp.four,
    fun Q a Q' b => hp.unique_pair Q (mem_filter.mp a).1 Q' (mem_filter.mp b).1⟩

theorem cleanQuads_low {u v x y : V} {Q : Finset V} (hQ : Q ∈ cleanQuads G m u v)
    (hx : x ∈ Q) (hy : y ∈ Q) (ne : x ≠ y) : momentCodegree G x y < m :=
  (mem_filter.mp hQ).2 x hx y hy ne

/-- The two ordered pairs span a complete bipartite incidence. -/
def quadOpposite (t p : V × V) : Prop :=
  p.1 ∈ G.neighborFinset t.1 ∩ G.neighborFinset t.2 ∧
  p.2 ∈ G.neighborFinset t.1 ∩ G.neighborFinset t.2

lemma quadOpposite_comm (t p : V × V) : quadOpposite G t p ↔ quadOpposite G p t := by
  simp only [quadOpposite,mem_inter,mem_neighborFinset]
  exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a.symm,c.symm⟩,b.symm,d.symm⟩,
    fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a.symm,c.symm⟩,b.symm,d.symm⟩⟩

/-- Each discarded block uses an ordered high pair in W(t), and two
discarded blocks cannot be charged to the same pair. -/
theorem discarded_quads_bound (t : V × V) :
    (packedQuads (G.neighborFinset t.1 ∩ G.neighborFinset t.2)).card ≤
      (cleanQuads G m t.1 t.2).card +
      ((highMomentPairs G m).bipartiteAbove (quadOpposite G) t).card := by
  let W := G.neighborFinset t.1 ∩ G.neighborFinset t.2
  let F := packedQuads W
  let R := fun (Q : Finset V) (p : V × V) => p.1 ∈ Q ∧ p.2 ∈ Q
  have hp := packedQuads_spec W
  change F.card ≤ (F.filter (quadClean G m)).card + _
  apply le_trans (card_filter_add_card_filter_not (s := F) (quadClean G m)).symm.le
  apply Nat.add_le_add_left
  apply card_le_card_of_forall_subsingleton R
  · intro Q hQ
    obtain ⟨a,hdirty⟩ := mem_filter.mp hQ
    have sub := (mem_powersetCard.mp (hp.four a)).1
    unfold quadClean at hdirty
    push Not at hdirty
    obtain ⟨x,hx,y,hy,ne,hm⟩ := hdirty
    exact ⟨(x,y),(mem_bipartiteAbove _).mpr
      ⟨mem_filter.mpr ⟨mem_univ _,ne,hm⟩,sub hx,sub hy⟩,hx,hy⟩
  · intro p hp'
    have ne := (mem_filter.mp ((mem_bipartiteAbove _).mp hp').1).2.1
    intro Q hQ Q' hQ'
    exact hp.eq_of_mem (mem_filter.mp hQ.1).1 (mem_filter.mp hQ'.1).1 ne
      hQ.2.1 hQ.2.2 hQ'.2.1 hQ'.2.2

/-- The low ordered pairs contained in a specified common neighborhood. -/
noncomputable def lowInside (x y : V) : Finset (V × V) :=
  let W := G.neighborFinset x ∩ G.neighborFinset y
  (W ×ˢ W).filter fun q => q.1 ≠ q.2 ∧ momentCodegree G q.1 q.2 < m

/-- A finite ordered-pair version of the discard argument. Only the cross
incidences between high and low pairs can reduce the total packing size. -/
theorem cleanQuads_total_bound :
    (∑ t ∈ lowQuadPairs G m, (momentCodegree G t.1 t.2)^2) ≤
    96 * ((∑ t ∈ lowQuadPairs G m, (cleanQuads G m t.1 t.2).card) +
      ∑ p ∈ highMomentPairs G m, (lowInside G m p.1 p.2).card) := by
  have col (p : V × V) : (lowQuadPairs G m).bipartiteBelow (quadOpposite G) p ⊆
      lowInside G m p.1 p.2 := by
    intro t ht
    obtain ⟨hl,h⟩ := (mem_bipartiteBelow _).mp ht
    obtain ⟨ne,_,hm⟩ := (mem_filter.mp hl).2
    exact mem_filter.mpr ⟨mem_product.mpr ((quadOpposite_comm G t p).mp h),ne,hm⟩
  calc
    _ ≤ ∑ t ∈ lowQuadPairs G m, 96 * ((cleanQuads G m t.1 t.2).card +
        ((highMomentPairs G m).bipartiteAbove (quadOpposite G) t).card) := by
      refine sum_le_sum fun t ht => ?_
      have hw := (mem_filter.mp ht).2.2.1
      exact (packedQuads_square (G.neighborFinset t.1 ∩ G.neighborFinset t.2) hw).trans
        (Nat.mul_le_mul_left _ (discarded_quads_bound G m t))
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (sum_le_sum fun p _ => card_le_card (col p)) _)

end Long713

end

-- Steiner
section

/-
# Common neighborhoods and the partial Steiner operation

For an arbitrary finite simple graph this file constructs a partial operation
from pairs with three common witnesses. Opposite pairs allow us to pass
between the point and witness sides without a bipartition assumption.
-/

open SimpleGraph Finset
open scoped Classical
namespace Long713

noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def common (x y : V) : Finset V :=
  G.neighborFinset x ∩ G.neighborFinset y

structure TriplePair (x y : V) : Prop where
  ne : x ≠ y
  card : (common G x y).card = 3

structure Opposite (x y u v : V) : Prop where
  xy : x ≠ y
  uv : u ≠ v
  left : u ∈ common G x y
  right : v ∈ common G x y

structure RegularPair (x y : V) : Prop where
  pair : TriplePair G x y
  opp : ∀ {u v}, Opposite G x y u v → TriplePair G u v

structure StrongPair (x y : V) : Prop where
  regular : RegularPair G x y
  opp : ∀ {u v}, Opposite G x y u v → RegularPair G u v

structure AllowedTriple (x y z : V) : Prop where
  first : TriplePair G x y
  second : TriplePair G x z
  third : TriplePair G y z
  witnesses : ∃ u v, Opposite G x y u v ∧ TriplePair G u v ∧ z ∈ common G u v

/-- The graph of the partial Steiner operation. -/
structure Genuine (x y z : V) : Prop where
  strong : StrongPair G x y
  allowed : AllowedTriple G x y z
  only : ∀ {w}, AllowedTriple G x y w → w = z

def completions (x y : V) : Finset V :=
  univ.filter (AllowedTriple G x y)

variable {G} {x y z w u v a b : V}

@[simp] lemma mem_common : u ∈ common G x y ↔ G.Adj x u ∧ G.Adj y u := by
  simp [common]

lemma common_comm (G : SimpleGraph V) (x y : V) : common G x y = common G y x :=
  inter_comm _ _

@[simp] lemma mem_completions : z ∈ completions G x y ↔ AllowedTriple G x y z := by
  simp [completions]

lemma TriplePair.symm (h : TriplePair G x y) : TriplePair G y x :=
  ⟨h.ne.symm, (congrArg Finset.card (common_comm G y x)).trans h.card⟩

lemma TriplePair.opposite_of_mem (h : TriplePair G x y) (hu : u ∈ common G x y) :
    ∃ v, Opposite G x y u v := by
  obtain ⟨v,hv,hvu⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u} : Finset V).card < (common G x y).card by rw [h.card]; simp)
  exact ⟨v, h.ne, (fun e => hvu (mem_singleton.mpr e.symm)), hu, hv⟩

lemma TriplePair.exists_opposite (h : TriplePair G x y) : ∃ u v, Opposite G x y u v := by
  obtain ⟨u,v,hu,hv,hne⟩ := one_lt_card_iff.mp
    (show 1 < (common G x y).card by rw [h.card]; decide)
  exact ⟨u,v,h.ne,hne,hu,hv⟩

lemma Opposite.flip (h : Opposite G x y u v) : Opposite G y x u v := by
  exact ⟨h.xy.symm,h.uv, common_comm G x y ▸ h.left, common_comm G x y ▸ h.right⟩

lemma Opposite.symm (h : Opposite G x y u v) : Opposite G u v x y := by
  obtain ⟨hx,hy⟩ := mem_common.mp h.left
  obtain ⟨hx',hy'⟩ := mem_common.mp h.right
  exact ⟨h.uv,h.xy,mem_common.mpr ⟨hx.symm,hx'.symm⟩,
    mem_common.mpr ⟨hy.symm,hy'.symm⟩⟩

lemma RegularPair.symm (h : RegularPair G x y) : RegularPair G y x :=
  ⟨h.pair.symm, fun ho => h.opp ho.flip⟩

lemma StrongPair.symm (h : StrongPair G x y) : StrongPair G y x :=
  ⟨h.regular.symm, fun ho => h.opp ho.flip⟩

lemma StrongPair.transport (h : StrongPair G x y) (hab : a ≠ b)
    (he : common G a b = common G x y) : StrongPair G a b := by
  have ht {u v} (ho : Opposite G a b u v) : Opposite G x y u v :=
    ⟨h.regular.pair.ne, ho.uv, he ▸ ho.left, he ▸ ho.right⟩
  exact ⟨⟨⟨hab, (congrArg Finset.card he).trans h.regular.pair.card⟩,
    fun ho => h.regular.opp (ht ho)⟩, fun ho => h.opp (ht ho)⟩

lemma AllowedTriple.symm (h : AllowedTriple G x y z) : AllowedTriple G y x z := by
  obtain ⟨u,v,ho,hp,hz⟩ := h.witnesses
  exact ⟨h.first.symm, h.third, h.second, u, v, ho.flip, hp, hz⟩

lemma AllowedTriple.rev (h : AllowedTriple G x y z) : AllowedTriple G x z y := by
  obtain ⟨u,v,ho,hp,hz⟩ := h.witnesses
  have hu : Opposite G u v x z := ⟨ho.uv, h.second.ne, ho.symm.left, hz⟩
  exact ⟨h.second, h.first, h.third.symm, u,v,hu.symm,hp,ho.symm.right⟩

lemma Opposite.exact (ho : Opposite G x y u v) (hp : TriplePair G u v)
    (hxz : x ≠ z) (hyz : y ≠ z) (hz : z ∈ common G u v) :
    common G u v = {x,y,z} := by
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact ho.symm.left
    · exact ho.symm.right
    · exact hz
  · rw [hp.card]
    exact (card_eq_three.mpr ⟨x,y,z,ho.xy,hxz,hyz,rfl⟩).ge

/-- Each opposite pair of a strong pair produces a valid completion. -/
lemma StrongPair.completion_at (h : StrongPair G x y) (ho : Opposite G x y u v) :
    ∃ z, AllowedTriple G x y z ∧ z ∈ common G u v := by
  have hr := h.opp ho
  obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Finset V).card < (common G u v).card by rw [hr.pair.card]; simp [ho.xy])
  have hxz : x ≠ z := fun e => hn (mem_insert.mpr (Or.inl e.symm))
  have hyz : y ≠ z := fun e => hn (mem_insert.mpr (Or.inr (mem_singleton.mpr e.symm)))
  exact ⟨z, ⟨h.regular.pair, hr.opp ⟨ho.uv,hxz,ho.symm.left,hz⟩,
    hr.opp ⟨ho.uv,hyz,ho.symm.right,hz⟩, u,v,ho,hr.pair,hz⟩, hz⟩

lemma StrongPair.completion (h : StrongPair G x y) : ∃ z, AllowedTriple G x y z := by
  obtain ⟨u,v,ho⟩ := h.regular.pair.exists_opposite
  obtain ⟨z,hz,_⟩ := h.completion_at ho
  exact ⟨z,hz⟩

lemma Genuine.xy (h : Genuine G x y z) : x ≠ y := h.allowed.first.ne
lemma Genuine.xz (h : Genuine G x y z) : x ≠ z := h.allowed.second.ne
lemma Genuine.yz (h : Genuine G x y z) : y ≠ z := h.allowed.third.ne

lemma Genuine.unique (h : Genuine G x y z) (h' : Genuine G x y w) : z = w :=
  h'.only h.allowed

lemma Genuine.symm (h : Genuine G x y z) : Genuine G y x z :=
  ⟨h.strong.symm, h.allowed.symm, fun hw => h.only hw.symm⟩

lemma Genuine.exact (h : Genuine G x y z) (ho : Opposite G x y u v) :
    common G u v = {x,y,z} := by
  obtain ⟨w,hw,hmem⟩ := h.strong.completion_at ho
  exact ho.exact (h.strong.regular.opp ho) h.xz h.yz (h.only hw ▸ hmem)

/-- Every common neighbor of the inputs is a neighbor of their output. -/
lemma Genuine.sees (h : Genuine G x y z) (hu : G.Adj x u) (hv : G.Adj y u) :
    G.Adj z u := by
  obtain ⟨v,ho⟩ := h.allowed.first.opposite_of_mem (mem_common.mpr ⟨hu,hv⟩)
  have hz : z ∈ common G u v := by rw [h.exact ho]; simp
  exact (mem_common.mp hz).1.symm

lemma Genuine.common_eq (h : Genuine G x y z) : common G x z = common G x y := by
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · intro u hu
    obtain ⟨hx,hy⟩ := mem_common.mp hu
    exact mem_common.mpr ⟨hx,h.sees hx hy⟩
  · rw [h.allowed.first.card, h.allowed.second.card]

/-- The three vertices are exactly the common neighborhood of *any*
two distinct witnesses, including witnesses chosen after the completion. -/
lemma Genuine.closure_pair (h : Genuine G x y z) (ho : Opposite G x y u v)
    (hu : G.Adj w u) (hv : G.Adj w v) : w = x ∨ w = y ∨ w = z := by
  have hw : w ∈ common G u v := mem_common.mpr ⟨hu.symm,hv.symm⟩
  simpa only [h.exact ho, mem_insert, mem_singleton] using hw

lemma Genuine.closure (h : Genuine G x y z) (hw : ∀ u, G.Adj x u → G.Adj y u → G.Adj w u) :
    w = x ∨ w = y ∨ w = z := by
  obtain ⟨u,v,ho⟩ := h.allowed.first.exists_opposite
  exact h.closure_pair ho ((mem_common.mp ho.left).elim (hw u))
    ((mem_common.mp ho.right).elim (hw v))

lemma Genuine.rev (h : Genuine G x y z) : Genuine G x z y := by
  refine ⟨h.strong.transport h.xz h.common_eq, h.allowed.rev, ?_⟩
  intro w hw
  obtain ⟨u,v,ho,_,hm⟩ := hw.witnesses
  have ho' : Opposite G x y u v :=
    ⟨h.xy, ho.uv, h.common_eq ▸ ho.left, h.common_eq ▸ ho.right⟩
  rcases h.closure_pair ho' (mem_common.mp hm).1.symm (mem_common.mp hm).2.symm with e | e | e
  · exact False.elim (hw.second.ne e.symm)
  · exact e
  · exact False.elim (hw.third.ne e.symm)

lemma Genuine.row_injective (h : Genuine G x y z) (h' : Genuine G x w z) : y = w :=
  h.rev.unique h'.rev

variable (G)

/-- Extend each partial row by fixed points. -/
def steinerValue (x y : V) : V :=
  if h : ∃ z, Genuine G x y z then h.choose else y

lemma Genuine.value {G : SimpleGraph V} (h : Genuine G x y z) : steinerValue G x y = z := by
  have he := Exists.intro z h
  rw [steinerValue, dif_pos he]
  exact he.choose_spec.unique h

lemma steinerValue_involutive (x : V) : Function.Involutive (steinerValue G x) := by
  intro y
  by_cases he : ∃ z, Genuine G x y z
  · obtain ⟨z,hz⟩ := he
    rw [hz.value, hz.rev.value]
  · have hf : steinerValue G x y = y := dif_neg he
    rw [hf,hf]

def steinerRow (x : V) : Equiv.Perm V :=
  (steinerValue_involutive G x).toPerm (steinerValue G x)

lemma steinerRow_involutive (x : V) : Function.Involutive (steinerRow G x) :=
  steinerValue_involutive G x

lemma Genuine.row {G : SimpleGraph V} (h : Genuine G x y z) : steinerRow G x y = z :=
  h.value

lemma steinerRow_missing (h : ¬ ∃ z, Genuine G x y z) : steinerRow G x y = y :=
  dif_neg h

/-- With a fixed pair of witnesses, the third point is forced. -/
lemma AllowedTriple.selector {G : SimpleGraph V} (h : AllowedTriple G x y z) :
    ∃ U ∈ (common G x y).powersetCard 2,
      (∀ t ∈ U, G.Adj z t) ∧ ∀ a, a ≠ x → a ≠ y → (∀ t ∈ U, G.Adj a t) → a = z := by
  obtain ⟨u,v,ho,hp,hz⟩ := h.witnesses
  refine ⟨{u,v}, mem_powersetCard.mpr ⟨?_, card_eq_two.mpr ⟨u,v,ho.uv,rfl⟩⟩, ?_, ?_⟩
  · intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ho.left
    · exact ho.right
  · intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact (mem_common.mp hz).1.symm
    · exact (mem_common.mp hz).2.symm
  · intro a hax hay ha
    have hu : a ∈ common G u v :=
      mem_common.mpr ⟨(ha u (by simp)).symm,(ha v (by simp)).symm⟩
    rw [ho.exact hp h.second.ne h.third.ne hz] at hu
    simpa [hax,hay] using hu

/-- At most three completions, even for pairs that are not strong. -/
lemma completions_card_le (x y : V) : (completions G x y).card ≤ 3 := by
  by_cases h : (completions G x y).Nonempty
  · obtain ⟨z,hz⟩ := h
    let S := completions G x y
    let T := (common G x y).powersetCard 2
    have sel (a : S) : ∃ U : T, (∀ t ∈ U.val, G.Adj a.val t) ∧
        ∀ b, b ≠ x → b ≠ y → (∀ t ∈ U.val, G.Adj b t) → b = a.val := by
      obtain ⟨U,hU,hsel⟩ := (mem_completions.mp a.property).selector
      exact ⟨⟨U,hU⟩,hsel⟩
    choose f hf using sel
    have hi : Function.Injective f := by
      intro a b e
      have ha := mem_completions.mp a.property
      apply Subtype.ext
      refine (hf b).2 _ ha.second.ne.symm ha.third.ne.symm ?_
      rw [← e]
      exact (hf a).1
    have hc : T.card = 3 := by
      rw [show T = _ from rfl, card_powersetCard, (mem_completions.mp hz).first.card]
      rfl
    exact (card_le_card_of_injective hi).trans hc.le
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]; decide

/-- Count ordered pairs, reserving separate terms for the diagonal. -/
def distinctPairs (V : Type) [Fintype V] [DecidableEq V] : Finset (V × V) :=
  univ.filter fun p => p.1 ≠ p.2

@[simp] lemma mem_distinctPairs {p : V × V} : p ∈ distinctPairs V ↔ p.1 ≠ p.2 := by
  simp [distinctPairs]

def pairSize (p : V × V) := (common G p.1 p.2).card

def oppositePairs (p : V × V) : Finset (V × V) :=
  let W := common G p.1 p.2
  (W ×ˢ W).filter fun q => q.1 ≠ q.2

lemma oppositePairs_card (p : V × V) :
    (oppositePairs G p).card ≤ pairSize G p ^ 2 := by
  unfold oppositePairs pairSize
  exact (card_filter_le _ _).trans (by rw [card_product,sq])

lemma mem_oppositePairs {G : SimpleGraph V} {p q : V × V} (hp : p.1 ≠ p.2) :
    q ∈ oppositePairs G p ↔ Opposite G p.1 p.2 q.1 q.2 := by
  simp only [oppositePairs, mem_filter, mem_product]
  exact ⟨fun h => ⟨hp,h.2,h.1.1,h.1.2⟩, fun h => ⟨⟨h.left,h.right⟩,h.uv⟩⟩

def pairError : ℕ := ∑ p ∈ distinctPairs V, Nat.dist (pairSize G p) 3

/-- The three sums correspond to (1), (2), (3), with ordered pairs. -/
def highMass (m : ℕ) : ℕ :=
  ∑ p ∈ distinctPairs V, if m ≤ pairSize G p then pairSize G p else 0

def lowOppositeMass (m : ℕ) : ℕ :=
  ∑ p ∈ distinctPairs V, if m ≤ pairSize G p then
    ((oppositePairs G p).filter fun q => pairSize G q < m).card else 0

def mediumMass (m : ℕ) : ℕ :=
  ∑ p ∈ distinctPairs V, if 4 ≤ pairSize G p ∧ pairSize G p < m then pairSize G p ^ 2 else 0

def irregular : Finset (V × V) :=
  (distinctPairs V).filter fun p => ¬ RegularPair G p.1 p.2

def nonstrong : Finset (V × V) :=
  (distinctPairs V).filter fun p => ¬ StrongPair G p.1 p.2

def ambiguous : Finset (V × V) :=
  univ.filter fun p => 1 < (completions G p.1 p.2).card

def holes : Finset (V × V) :=
  univ.filter fun p => ¬ ∃ z, Genuine G p.1 p.2 z

/-- A pair of the wrong codegree spoils itself and its opposite pairs of
codegree three. Only the latter need to be charged to (2) at high codegree. -/
def spoiled (p : V × V) : Finset (V × V) :=
  if pairSize G p = 3 then ∅ else
    insert p ((oppositePairs G p).filter fun q => pairSize G q = 3)

lemma irregular_cover :
    irregular G ⊆ (distinctPairs V).biUnion (spoiled G) := by
  intro p hp
  obtain ⟨hd,hr⟩ := mem_filter.mp hp
  have hpne := mem_distinctPairs.mp hd
  apply mem_biUnion.mpr
  by_cases hc : pairSize G p = 3
  · have he : ∃ u v, Opposite G p.1 p.2 u v ∧ ¬ TriplePair G u v := by
      by_contra! he
      exact hr ⟨⟨hpne,hc⟩, fun ho => he _ _ ho⟩
    obtain ⟨u,v,ho,hb⟩ := he
    have hb' : pairSize G (u,v) ≠ 3 := fun e => hb ⟨ho.uv,e⟩
    refine ⟨(u,v), mem_distinctPairs.mpr ho.uv, ?_⟩
    rw [spoiled, if_neg hb']
    exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_oppositePairs ho.uv).mpr ho.symm,hc⟩)
  · exact ⟨p,hd,by rw [spoiled,if_neg hc]; exact mem_insert_self _ _⟩

lemma spoiled_bound (m : ℕ) (hm : 3 < m) (p : V × V) :
    (spoiled G p).card ≤ 5 * Nat.dist (pairSize G p) 3 +
      (if m ≤ pairSize G p then
        ((oppositePairs G p).filter fun q => pairSize G q < m).card else 0) +
      (if 4 ≤ pairSize G p ∧ pairSize G p < m then pairSize G p ^ 2 else 0) := by
  unfold spoiled
  by_cases hc : pairSize G p = 3
  · rw [if_pos hc, card_empty]; exact Nat.zero_le _
  rw [if_neg hc]
  refine (card_insert_le _ _).trans ?_
  have he : 1 ≤ Nat.dist (pairSize G p) 3 := by unfold Nat.dist; omega
  by_cases hl : m ≤ pairSize G p
  · rw [if_pos hl]
    have hsub : ((oppositePairs G p).filter fun q => pairSize G q = 3) ⊆
        ((oppositePairs G p).filter fun q => pairSize G q < m) := by
      intro q hq
      obtain ⟨h1,h2⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨h1,h2.symm ▸ hm⟩
    have := card_le_card hsub
    omega
  · have hb := (card_filter_le (oppositePairs G p) (fun q => pairSize G q = 3)).trans
      (oppositePairs_card G p)
    by_cases hh : 4 ≤ pairSize G p
    · rw [if_pos (And.intro hh (lt_of_not_ge hl))]
      omega
    · have := Nat.pow_le_pow_left (show pairSize G p ≤ 2 by omega) 2
      omega

theorem irregular_bound (m : ℕ) (hm : 3 < m) :
    (irregular G).card ≤ 5 * pairError G + lowOppositeMass G m + mediumMass G m := by
  refine (card_le_card (irregular_cover G)).trans (card_biUnion_le.trans ?_)
  unfold pairError lowOppositeMass mediumMass
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun p _ => spoiled_bound G m hm p

/-- A nonregular pair of codegree three affects at most nine ordered
pairs even if we relax the requirement that their entries be distinct. -/
def affected (p : V × V) : Finset (V × V) :=
  insert p (if pairSize G p = 3 then oppositePairs G p else ∅)

lemma nonstrong_cover : nonstrong G ⊆ (irregular G).biUnion (affected G) := by
  intro p hp
  obtain ⟨hd,hs⟩ := mem_filter.mp hp
  apply mem_biUnion.mpr
  by_cases hr : RegularPair G p.1 p.2
  · have he : ∃ u v, Opposite G p.1 p.2 u v ∧ ¬ RegularPair G u v := by
      by_contra! he
      exact hs ⟨hr, fun ho => he _ _ ho⟩
    obtain ⟨u,v,ho,hb⟩ := he
    refine ⟨(u,v),mem_filter.mpr ⟨mem_distinctPairs.mpr ho.uv,hb⟩,?_⟩
    rw [affected, if_pos (show pairSize G (u,v) = 3 from (hr.opp ho).card)]
    exact mem_insert_of_mem ((mem_oppositePairs ho.uv).mpr ho.symm)
  · exact ⟨p,mem_filter.mpr ⟨hd,hr⟩,mem_insert_self _ _⟩

lemma nonstrong_le : (nonstrong G).card ≤ 10 * (irregular G).card := by
  refine (card_le_card (nonstrong_cover G)).trans (card_biUnion_le.trans ?_)
  have hb (p : V × V) : (affected G p).card ≤ 10 := by
    unfold affected
    refine (card_insert_le _ _).trans ?_
    by_cases hc : pairSize G p = 3
    · rw [if_pos hc]
      have := oppositePairs_card G p
      rw [hc] at this
      omega
    · rw [if_neg hc,card_empty]; decide
  calc
    _ ≤ ∑ _p ∈ irregular G, 10 := sum_le_sum fun p _ => hb p
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

lemma StrongPair.unique_of_card_le {G : SimpleGraph V} (h : StrongPair G x y)
    (hc : (completions G x y).card ≤ 1) : ∃ z, Genuine G x y z := by
  obtain ⟨z,hz⟩ := h.completion
  refine ⟨z,h,hz,?_⟩
  intro w hw
  exact card_le_one_iff.mp hc (mem_completions.mpr hw) (mem_completions.mpr hz)

lemma holes_cover :
    holes G ⊆ (univ.image (fun x : V => (x,x)) ∪ nonstrong G) ∪ ambiguous G := by
  intro p hp
  by_cases he : p.1 = p.2
  · exact mem_union_left _ (mem_union_left _
      (mem_image.mpr ⟨p.1, mem_univ _, Prod.ext rfl he⟩))
  by_cases hs : StrongPair G p.1 p.2
  · have hc : 1 < (completions G p.1 p.2).card :=
      lt_of_not_ge fun h => (mem_filter.mp hp).2 (hs.unique_of_card_le h)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hc⟩)
  · exact mem_union_left _ (mem_union_right _
      (mem_filter.mpr ⟨mem_distinctPairs.mpr he,hs⟩))

theorem holes_bound (m : ℕ) (hm : 3 < m) :
    (holes G).card ≤ Fintype.card V +
      10 * (5 * pairError G + lowOppositeMass G m + mediumMass G m) +
      (ambiguous G).card := by
  refine (card_le_card (holes_cover G)).trans ((card_union_le _ _).trans ?_)
  refine Nat.add_le_add_right ((card_union_le _ _).trans ?_) _
  exact Nat.add_le_add (card_image_le.trans (card_univ.le))
    ((nonstrong_le G).trans (Nat.mul_le_mul_left _ (irregular_bound G m hm)))

/-- Sum an arbitrary natural weight over ordered pairs, separating its diagonal. -/
lemma pair_sum_split (f : V × V → ℕ) :
    ∑ p, f p = (∑ x, f (x,x)) + ∑ p ∈ distinctPairs V, f p := by
  have hd : (univ.filter fun p : V × V => p.1 = p.2) =
      univ.image (fun x : V => (x,x)) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.ext_iff]
    exact ⟨fun h => ⟨p.1,rfl,h⟩,fun ⟨_,hx,hy⟩ => hx.symm.trans hy⟩
  have hi : Function.Injective (fun x : V => (x,x)) := fun _ _ e => (Prod.mk.inj e).1
  rw [← sum_filter_add_sum_filter_not univ (fun p : V × V => p.1 = p.2) f,hd,
    sum_image hi.injOn]
  rfl

lemma common_diag (x : V) : (common G x x).card = G.degree x := by
  rw [common,inter_self,card_neighborFinset_eq_degree]

/-- Control the excess mass with the diagonal included, as used for
transporting errors through neighborhood incidence counts. -/
lemma excess_bound (m : ℕ) :
    (∑ p : V × V, ((common G p.1 p.2).card - 3)) ≤
      2 * G.edgeFinset.card + highMass G m + mediumMass G m := by
  rw [pair_sum_split,add_assoc,← G.sum_degrees_eq_twice_card_edges]
  apply Nat.add_le_add
  · exact sum_le_sum fun x _ => by rw [common_diag]; exact Nat.sub_le _ _
  · unfold highMass mediumMass
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p _
    change pairSize G p - 3 ≤ _
    have hp := Nat.le_self_pow (show 2 ≠ 0 by decide) (pairSize G p)
    split_ifs <;> omega

/-- The sum over all ordered pairs is the second degree moment. -/
lemma pairSize_sum :
    (∑ p : V × V, pairSize G p) = ∑ u : V, G.degree u ^ 2 := by
  have h (u : V) :
      (univ.filter fun p : V × V => u ∈ common G p.1 p.2) =
        G.neighborFinset u ×ˢ G.neighborFinset u := by
    ext p
    simp [SimpleGraph.adj_comm (u := u)]
  calc
    _ = ∑ p : V × V, ∑ u : V, if u ∈ common G p.1 p.2 then 1 else 0 := by
      refine sum_congr rfl fun p _ => ?_
      rw [← card_filter,filter_mem_eq_inter,univ_inter]; rfl
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [← card_filter,h,card_product,card_neighborFinset_eq_degree,sq]

omit [DecidableEq V] in
lemma degree_cauchy :
    (2 * G.edgeFinset.card) ^ 2 ≤ Fintype.card V * ∑ u : V, G.degree u ^ 2 := by
  simpa [G.sum_degrees_eq_twice_card_edges] using
    sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ => 1) (fun x => G.degree x)

/-- Counting paths of length two, with the absolute error retained. -/
lemma pairError_degree (m : ℕ) :
    pairError G + (∑ u : V, G.degree u ^ 2) ≤
      3 * Fintype.card V ^ 2 + 2 * (2 * G.edgeFinset.card + highMass G m + mediumMass G m) := by
  have hb : pairError G ≤ ∑ p : V × V, Nat.dist (pairSize G p) 3 :=
    sum_le_sum_of_subset (subset_univ _)
  rw [← pairSize_sum,show 3 * Fintype.card V ^ 2 =
    ∑ _p : V × V, 3 by rw [sum_const, card_univ, Fintype.card_prod, smul_eq_mul,sq,mul_comm]]
  refine (Nat.add_le_add_right hb _).trans ?_
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (excess_bound G m)) _)
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  unfold pairSize Nat.dist
  omega

/-- A finite form of the codegree conclusion of (9), valid without
assuming extremality, bounded maximum degree, or an asymptotic limit. -/
theorem pairError_bound (m : ℕ) :
    Fintype.card V * pairError G + (2 * G.edgeFinset.card) ^ 2 ≤
      Fintype.card V *
        (3 * Fintype.card V ^ 2 + 2 * (2 * G.edgeFinset.card + highMass G m + mediumMass G m)) := by
  refine (Nat.add_le_add_left (degree_cauchy G) _).trans ?_
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (pairError_degree G m)

end
end Long713

end

-- Lists
section

/-
# Ordered common-neighbor lists and quantitative alternatives

Every tag is an ordered witness pair. Keys have the form ((u,v),p), with
p the fixed label. Each list gives both endpoints of a reversible step.
-/

open SimpleGraph Finset
open scoped Classical
namespace Long713

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

structure PolygonLists (m R : ℕ) where
  keys : Finset ((V × V) × V)
  rows : (V × V) × V → Finset V
  tag_ne : ∀ k ∈ keys, k.1.1 ≠ k.1.2
  label_mem : ∀ k ∈ keys, k.2 ∈ common G k.1.1 k.1.2
  point_mem : ∀ k ∈ keys, ∀ x ∈ rows k, x ∈ common G k.1.1 k.1.2
  point_ne : ∀ k ∈ keys, ∀ x ∈ rows k, x ≠ k.2
  codeg_lt : ∀ k ∈ keys, ∀ x ∈ rows k, (common G x k.2).card < 2 * m
  size_min : ∀ k ∈ keys, R ≤ (rows k).card
  size_max : ∀ k ∈ keys, (rows k).card < 2 * R

noncomputable def PolygonLists.mass {G : SimpleGraph V} {m R : ℕ}
    (L : PolygonLists G m R) : ℕ := ∑ k ∈ L.keys, (L.rows k).card

/-- Dyadic pigeonhole with the exact number q of available scales.
Only positive weights are retained, so zero weights need no special bin. -/
theorem dyadic_mass {ι : Type*} (I : Finset ι) (f : ι → ℕ) (q : ℕ)
    (hq : 0 < q) (hf : ∀ i ∈ I, f i < 2^q) :
    ∃ m : ℕ, 0 < m ∧ ∃ J ⊆ I, (∀ i ∈ J, m ≤ f i ∧ f i < 2*m) ∧
      (∑ i ∈ I, f i) ≤ q * ∑ i ∈ J, f i := by
  let S := I.filter fun i => 0 < f i
  let L (i : ι) := Nat.log 2 (f i)
  let B (j : ℕ) := S.filter fun i => L i = j
  let w (j : ℕ) := ∑ i ∈ B j, f i
  have hmap (i : ι) (hi : i ∈ S) : L i ∈ range q :=
    mem_range.mpr (Nat.log_lt_of_lt_pow' hq.ne' (hf _ (mem_filter.mp hi).1))
  obtain ⟨j,_,hmax⟩ := exists_max_image (range q) w ⟨0,mem_range.mpr hq⟩
  refine ⟨2^j,by positivity,B j,(filter_subset _ _).trans (filter_subset _ _),?_,?_⟩
  · intro i hi
    obtain ⟨hs,hl⟩ := mem_filter.mp hi
    rw [← hl,← pow_succ']
    exact ⟨Nat.pow_log_le_self 2 (mem_filter.mp hs).2.ne',
      Nat.lt_pow_succ_log_self (by decide) _⟩
  · calc
      _ = ∑ i ∈ S, f i := by
        symm
        refine sum_subset (filter_subset _ _) ?_
        intro i hi hn
        exact Nat.eq_zero_of_not_pos fun h => hn (mem_filter.mpr ⟨hi,h⟩)
      _ = ∑ k ∈ range q, w k := (sum_fiberwise_of_maps_to hmap f).symm
      _ ≤ ∑ _k ∈ range q, w j := sum_le_sum hmax
      _ = _ := by rw [sum_const,smul_eq_mul,card_range]

/-- Keys for every label in the common neighborhood of each selected tag. -/
noncomputable def polygonKeys (T : Finset (V × V)) : Finset ((V × V) × V) :=
  (T ×ˢ univ).filter fun k => k.2 ∈ common G k.1.1 k.1.2

/-- Select the points x for which the ordered pair (x,p) is in C. -/
noncomputable def polygonRow (C : Finset (V × V)) (k : (V × V) × V) : Finset V :=
  (common G k.1.1 k.1.2).filter fun x => (x,k.2) ∈ C

theorem polygonKeys_card (T : Finset (V × V)) :
    (polygonKeys G T).card = ∑ t ∈ T, momentCodegree G t.1 t.2 := by
  rw [polygonKeys,card_eq_sum_ones,sum_filter,sum_product]
  refine sum_congr rfl fun t _ => ?_
  simp [momentCodegree,common]
  congr 1
  ext y
  simp

/-- The total list size is the number of incidences between an ordered
witness pair from T and an ordered point pair from C. -/
theorem polygonRow_mass (T C : Finset (V × V)) :
    (∑ k ∈ polygonKeys G T, (polygonRow G C k).card) =
      ∑ t ∈ T, (C.bipartiteAbove (quadOpposite G) t).card := by
  rw [polygonKeys,sum_filter,sum_product]
  refine sum_congr rfl fun t _ => ?_
  let W := common G t.1 t.2
  have eq : C.bipartiteAbove (quadOpposite G) t = (W ×ˢ W).filter (· ∈ C) := by
    ext p
    rw [mem_bipartiteAbove,mem_filter,mem_product,and_comm]
    rfl
  rw [eq,card_eq_sum_ones,sum_filter,sum_product,sum_comm]
  change (∑ p : V, if p ∈ W then (W.filter (fun x => (x,p) ∈ C)).card else 0) = _
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  refine sum_congr rfl fun p _ => ?_
  rw [card_eq_sum_ones,sum_filter]

/-- When every ordered tag is permitted, a point pair of codegree s
appears in exactly s(s−1) ordered lists. -/
theorem polygonRow_mass_all (C : Finset (V × V)) :
    (∑ k ∈ polygonKeys G (univ : Finset V).offDiag, (polygonRow G C k).card) =
      ∑ p ∈ C, momentCodegree G p.1 p.2 * (momentCodegree G p.1 p.2 - 1) := by
  rw [polygonRow_mass,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  refine sum_congr rfl fun p _ => ?_
  have eq : (univ : Finset V).offDiag.bipartiteBelow (quadOpposite G) p =
      (common G p.1 p.2).offDiag := by
    ext t
    rw [mem_bipartiteBelow,quadOpposite_comm,mem_offDiag,mem_offDiag]
    simp only [mem_univ,true_and,quadOpposite,common]
    exact ⟨fun ⟨ne,x,y⟩ => ⟨x,y,ne⟩, fun ⟨x,y,ne⟩ => ⟨ne,x,y⟩⟩
  rw [eq,offDiag_card,Nat.mul_sub,Nat.mul_one]
  rfl

/-- The class of all low point pairs. -/
noncomputable def lowMomentPairs (m : ℕ) : Finset (V × V) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ momentCodegree G p.1 p.2 < m

theorem polygonRow_mass_cross (m : ℕ) :
    (∑ k ∈ polygonKeys G (highMomentPairs G m), (polygonRow G (lowMomentPairs G m) k).card) =
      ∑ p ∈ highMomentPairs G m, (lowInside G m p.1 p.2).card := by
  rw [polygonRow_mass]
  refine sum_congr rfl fun p _ => congrArg Finset.card ?_
  ext t
  simp only [lowMomentPairs,lowInside,mem_bipartiteAbove,mem_filter,mem_product,mem_univ,
    true_and,quadOpposite]
  exact and_comm

/-- A dyadic class of nonempty lists retains at least a 1/q fraction
of the input incidence count. -/
theorem select_polygon_lists (T C : Finset (V × V)) (q m : ℕ)
    (hq : 0 < q) (hn : Fintype.card V < 2^q)
    (ht : ∀ t ∈ T, t.1 ≠ t.2)
    (hc : ∀ p ∈ C, p.1 ≠ p.2 ∧ momentCodegree G p.1 p.2 < 2*m) :
    ∃ R : ℕ, ∃ L : PolygonLists G m R,
      (∑ k ∈ polygonKeys G T, (polygonRow G C k).card) ≤ q * L.mass ∧
      L.mass ≤ 2 * R * (polygonKeys G T).card := by
  let f (k : (V × V) × V) := (polygonRow G C k).card
  obtain ⟨R,_,K,sub,hr,mass⟩ := dyadic_mass (polygonKeys G T) f q hq
    (fun k _ => lt_of_le_of_lt (card_le_univ _) hn)
  let L : PolygonLists G m R := {
    keys := K
    rows := polygonRow G C
    tag_ne := fun k hk => ht _ (mem_product.mp (mem_filter.mp (sub hk)).1).1
    label_mem := fun k hk => (mem_filter.mp (sub hk)).2
    point_mem := fun _ _ _ hx => (mem_filter.mp hx).1
    point_ne := fun _ _ _ hx => (hc _ (mem_filter.mp hx).2).1
    codeg_lt := fun _ _ _ hx => (hc _ (mem_filter.mp hx).2).2
    size_min := fun k hk => (hr k hk).1
    size_max := fun k hk => (hr k hk).2 }
  refine ⟨R,L,mass,?_⟩
  calc
    _ ≤ ∑ _k ∈ K, 2 * R := sum_le_sum fun k hk => (hr k hk).2.le
    _ = 2 * R * K.card := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card sub)

/-- The three exceptional masses in the quantitative alternative. -/
noncomputable def highPairMass (m : ℕ) : ℕ :=
  ∑ p ∈ highMomentPairs G m, momentCodegree G p.1 p.2

noncomputable def crossPairMass (m : ℕ) : ℕ :=
  ∑ p ∈ highMomentPairs G m, (lowInside G m p.1 p.2).card

noncomputable def lowSquareMass (m : ℕ) : ℕ :=
  ∑ p ∈ lowQuadPairs G m, momentCodegree G p.1 p.2 ^ 2

noncomputable def cleanQuadMass (m : ℕ) : ℕ :=
  ∑ p ∈ lowQuadPairs G m, (cleanQuads G m p.1 p.2).card

/-- Quantitative alternatives for lists or clean four-point blocks. -/
def RichHighLists (q : ℕ) : Prop :=
  ∃ m R : ℕ, ∃ L : PolygonLists G m R, q^23 ≤ m ∧ m ≤ q^58 ∧
    q^6 ≤ R ∧ m * q^387 ≤ L.mass

def RichCrossLists (q : ℕ) : Prop :=
  ∃ R : ℕ, ∃ L : PolygonLists G (q^24) R, q^6 ≤ R ∧ q^397 ≤ L.mass

lemma polygonKeys_all_bound (q : ℕ) (hn : Fintype.card V ≤ q^201)
    (hd : ∀ x, G.degree x ≤ q^101) :
    (polygonKeys G (univ : Finset V).offDiag).card ≤ q^403 := by
  rw [polygonKeys_card]
  calc
    _ ≤ ∑ p : V × V, momentCodegree G p.1 p.2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    _ ≤ Fintype.card V * (q^101)^2 := by
      rw [Fintype.sum_prod_type]
      exact first_moment_bound G _ hd
    _ ≤ q^201 * (q^101)^2 := Nat.mul_le_mul_right _ hn
    _ = _ := by rw [← pow_mul,← pow_add]

lemma high_scale_bound (q m : ℕ) (hq : 0 < q) (hmc : momentConstant ≤ q)
    (hn : Fintype.card V ≤ q^201) (hd : ∀ x, G.degree x ≤ q^101)
    (hfree : H.Free G) (hm : 1793 ≤ m) (C : Finset (V × V))
    (hc : ∀ p ∈ C, m ≤ momentCodegree G p.1 p.2)
    (hw : q^389 ≤ ∑ p ∈ C, momentCodegree G p.1 p.2) : m ≤ q^58 := by
  have hsq : m^2 ≤ (q^58)^2 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hq 389)
    calc
      _ ≤ m^2 * (∑ p ∈ C, momentCodegree G p.1 p.2) := Nat.mul_le_mul_left _ hw
      _ ≤ _ := moment_class_bound G hfree _ m hd hm C hc
      _ ≤ q * q^201 * (q^101)^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hmc hn)
      _ = (q^58)^2 * q^389 := by rw [← pow_succ',← pow_mul,← pow_mul,← pow_add,← pow_add]
  by_contra! h
  exact (not_lt_of_ge hsq) (Nat.pow_lt_pow_left h (by decide))

/-- A large first moment on high pairs gives lists with controlled m. -/
theorem high_pair_lists (q : ℕ) (hq : 1793 ≤ q) (hmc : momentConstant ≤ q)
    (hn : Fintype.card V ≤ q^201) (hlog : Fintype.card V < 2^q)
    (hd : ∀ x, G.degree x ≤ q^101) (hfree : H.Free G)
    (he : q^390 ≤ highPairMass G (q^24)) : RichHighLists G q := by
  have hp : 0 < q := by omega
  have h₂ : 2 ≤ q := by omega
  let f := fun p : V × V => momentCodegree G p.1 p.2
  obtain ⟨m,_,C,sub,hc,hw⟩ := dyadic_mass (highMomentPairs G (q^24)) f q hp
    (fun p _ => lt_of_le_of_lt (card_le_univ (common G p.1 p.2)) hlog)
  have w : q^389 ≤ ∑ p ∈ C, f p := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [← pow_succ', show 389+1 = 390 from rfl]
    exact he.trans hw
  have hne : C.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at w
    exact (not_lt_of_ge w) (pow_pos hp _)
  obtain ⟨p,hpC⟩ := hne
  have leading : q^23 ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [← pow_succ']
    have hl : q^24 ≤ f p := (mem_filter.mp (sub hpC)).2.2
    exact hl.trans ((hc p hpC).2.le.trans (Nat.mul_le_mul_right _ h₂))
  have hm : 1793 ≤ m := hq.trans ((Nat.le_self_pow (by decide : 23 ≠ 0) q).trans leading)
  have cap := high_scale_bound G q m hp hmc hn hd hfree hm C (fun p a => (hc p a).1) w
  obtain ⟨R,L,ret,lim⟩ := select_polygon_lists G (univ : Finset V).offDiag C q m hp hlog
    (fun t ht => (mem_offDiag.mp ht).2.2)
    (fun p a => ⟨(mem_filter.mp (sub a)).2.1,(hc p a).2⟩)
  rw [polygonRow_mass_all] at ret
  have mass : m * q^387 ≤ L.mass := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp hp)
    calc
      _ = m * q^389 := by rw [mul_comm (q*q),mul_assoc,← pow_two,← pow_add]
      _ ≤ m * (∑ p ∈ C, f p) := Nat.mul_le_mul_left _ w
      _ ≤ q * (∑ p ∈ C, f p * (f p - 1)) := by
        rw [mul_sum,mul_sum]
        refine sum_le_sum fun p a => ?_
        rw [mul_comm m,mul_left_comm q]
        have h := (hc p a).1
        exact Nat.mul_le_mul_left (f p)
          ((show m ≤ 2 * (f p - 1) by omega).trans (Nat.mul_le_mul_right _ h₂))
      _ ≤ q * (q * L.mass) := Nat.mul_le_mul_left _ ret
      _ = _ := (mul_assoc _ _ _).symm
  have size : q^6 ≤ R := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 404)
    calc
      _ = q^23 * q^387 := by rw [← pow_add,← pow_add]
      _ ≤ m * q^387 := Nat.mul_le_mul_right _ leading
      _ ≤ _ := mass
      _ ≤ _ := lim
      _ ≤ q * R * q^403 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ h₂) (polygonKeys_all_bound G q hn hd)
      _ = R * q^404 := by rw [mul_comm q R,mul_assoc,← pow_succ']
  exact ⟨m,R,L,leading,cap,size,mass⟩

/-- Cross incidences are already incidences of the appropriate lists. -/
theorem cross_pair_lists (q : ℕ) (hq : 1793 ≤ q) (hlog : Fintype.card V < 2^q)
    (hh : highPairMass G (q^24) < q^390)
    (he : q^398 ≤ crossPairMass G (q^24)) : RichCrossLists G q := by
  have hp : 0 < q := by omega
  obtain ⟨R,L,ret,lim⟩ := select_polygon_lists G
      (highMomentPairs G (q^24)) (lowMomentPairs G (q^24)) q (q^24) hp hlog
      (fun t ht => (mem_filter.mp ht).2.1) (fun p a => by
        obtain ⟨ne,h⟩ := (mem_filter.mp a).2
        exact ⟨ne,lt_of_lt_of_le h (by omega)⟩)
  rw [polygonRow_mass_cross] at ret
  rw [polygonKeys_card] at lim
  have mass : q^397 ≤ L.mass := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [← pow_succ', show 397+1 = 398 from rfl]
    exact he.trans ret
  have size : q^6 ≤ R := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 391)
    calc
      _ = q^397 := by rw [← pow_add]
      _ ≤ _ := mass
      _ ≤ _ := lim
      _ ≤ q * R * q^390 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hh.le
      _ = R * q^391 := by rw [mul_comm q R,mul_assoc,← pow_succ']
  exact ⟨R,L,size,mass⟩

/-- The remaining alternative is a large number of retained blocks. -/
theorem low_pair_quads (q : ℕ) (hq : 1793 ≤ q)
    (hx : crossPairMass G (q^24) < q^398)
    (he : q^399 ≤ lowSquareMass G (q^24)) :
    q^398 ≤ cleanQuadMass G (q^24) := by
  have hh : q^399 ≤ 96 * (cleanQuadMass G (q^24) + crossPairMass G (q^24)) :=
    he.trans (cleanQuads_total_bound G _)
  have bound := Nat.mul_le_mul_right (q^398) hq
  rw [← pow_succ', show 398+1 = 399 from rfl] at bound
  omega

/-- Any failure of the three numerical bounds produces a family of
the type used by the synchronized step argument. -/
theorem polygon_alternative (q : ℕ) (hq : 1793 ≤ q) (hmc : momentConstant ≤ q)
    (hn : Fintype.card V ≤ q^201) (hlog : Fintype.card V < 2^q)
    (hd : ∀ x, G.degree x ≤ q^101) (hfree : H.Free G)
    (he : q^390 ≤ highPairMass G (q^24) ∨ q^398 ≤ crossPairMass G (q^24) ∨
      q^399 ≤ lowSquareMass G (q^24)) :
    RichHighLists G q ∨ RichCrossLists G q ∨ q^398 ≤ cleanQuadMass G (q^24) := by
  by_cases hh : q^390 ≤ highPairMass G (q^24)
  · exact Or.inl (high_pair_lists G q hq hmc hn hlog hd hfree hh)
  right
  by_cases hx : q^398 ≤ crossPairMass G (q^24)
  · exact Or.inl (cross_pair_lists G q hq hlog (lt_of_not_ge hh) hx)
  exact Or.inr (low_pair_quads G q hq (lt_of_not_ge hx) ((he.resolve_left hh).resolve_left hx))

end Long713

end

-- Orders
section

/-
# Testing the power law on even powers of three

Taking q itself a power of three gives arbitrarily large orders q^200.
The degree cap obtained by trimming fits under q^101 once q exceeds
twice the constant in that cap.
-/

open SimpleGraph Finset Filter Asymptotics
open scoped Classical
namespace Long713

lemma test_growth : ∀ᶠ q : ℕ in atTop, q^200 < 2^q := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 200 (by norm_num : (1:ℝ) < 2)
  have hp : ∀ᶠ q : ℕ in atTop, 0 < ‖(2:ℝ)^q‖ := by
    filter_upwards with q
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    positivity
  filter_upwards [h.eventuallyLT_norm_of_eventually_pos hp] with q hq
  change ‖(q:ℝ)^200‖ < ‖(2:ℝ)^q‖ at hq
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at hq
  exact_mod_cast hq

lemma test_degree_cap {C q : ℕ} (hq : 1 ≤ q) (hc : 2*C ≤ q) :
    C * (Nat.sqrt (q^200) + 1) ≤ q^101 := by
  have he : Nat.sqrt (q^200) = q^100 := by
    rw [show 200 = 100*2 by decide, pow_mul, Nat.sqrt_eq']
  rw [he]
  calc
    _ ≤ C * (2 * q^100) := Nat.mul_le_mul_left _ (by have := Nat.one_le_pow 100 q hq; omega)
    _ = (2*C) * q^100 := by ring
    _ ≤ q * q^100 := Nat.mul_le_mul_right _ hc
    _ = _ := (pow_succ' q 100).symm

lemma test_no_certificate (k : ℕ) : ¬ GroupCertificate ((3^k)^200) := by
  rw [← pow_mul, show k*200 = 2*(100*k) by omega]
  intro hc
  obtain ⟨j,hj⟩ := odd_order_of_certificate hc
  exact even_odd_separated (100*k) j hj

/-- Under the claimed power law, trimming at a sufficiently large even
power produces a dense bounded-degree graph at an order where no group
certificate is possible. -/
theorem test_order (h : Statement) :
    ∃ (q : ℕ) (G : SimpleGraph (Fin (q^200))), 10^110 ≤ q ∧ momentConstant ≤ q ∧
      q^200 < 2^q ∧ H.Free G ∧ (∀ v, G.degree v ≤ q^101) ∧
      (3*10^90-1)*(q^200)^3 ≤ 10^90*(∑ v,G.degree v)^2 ∧ ¬ GroupCertificate (q^200) := by
  obtain ⟨α,c,_,hc,ht⟩ := h 1793 H bipartite two_edges
  obtain ⟨C,_,he⟩ := trimmed_of_power_law hc ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  have hu : ∀ᶠ q : ℕ in atTop, 10^110 ≤ q ∧ momentConstant ≤ q ∧
      q^200 < 2^q ∧ 2*C ≤ q ∧ N ≤ q := by
    filter_upwards [eventually_ge_atTop (10^110 : ℕ),eventually_ge_atTop momentConstant,
      test_growth,eventually_ge_atTop (2*C),eventually_ge_atTop N] with q hq hm hg hd hn
    exact ⟨hq,hm,hg,hd,hn⟩
  have t := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 3)
  obtain ⟨k,hq,hm,hg,hd,hn⟩ := (t.eventually hu).exists
  let q : ℕ := 3^k
  have hpos : 1 ≤ q := Nat.one_le_pow k 3 (by decide)
  obtain ⟨G,hfree,hdeg,hs⟩ := hN (q^200) (hn.trans (Nat.le_self_pow (by decide) q))
  exact ⟨q,G,hq,hm,hg,hfree,fun v => (hdeg v).trans (test_degree_cap hpos hd),
    hs,test_no_certificate k⟩

end Long713

end

-- Step
section

namespace Long713
open Finset SimpleGraph
open scoped Classical

variable {V I : Type} [DecidableEq V] (G : SimpleGraph V)

def SeesSide (x p y : V) (D : Finset V) : Prop :=
  ∃ u v : V, u ≠ v ∧ u ∈ D ∧ v ∈ D ∧
    G.Adj x u ∧ G.Adj p u ∧ G.Adj y u ∧ G.Adj x v ∧ G.Adj p v ∧ G.Adj y v

structure StepFamily (I : Type) where
  S : Finset I
  x : I → V
  y : I → V
  p : I → V
  D : I → Finset V
  E : I → Finset V
  rev : I → I
  flip : ∀ a ∈ S, rev a ∈ S
  inv : ∀ a ∈ S, rev (rev a) = a
  rx : ∀ a ∈ S, x (rev a) = y a
  ry : ∀ a ∈ S, y (rev a) = x a
  rp : ∀ a ∈ S, p (rev a) = p a
  rD : ∀ a ∈ S, D (rev a) = D a
  rE : ∀ a ∈ S, E (rev a) = E a
  xe : ∀ a ∈ S, x a ≠ y a
  xp : ∀ a ∈ S, x a ≠ p a
  yp : ∀ a ∈ S, y a ≠ p a
  xD : ∀ a ∈ S, x a ∉ D a
  yD : ∀ a ∈ S, y a ∉ D a
  pD : ∀ a ∈ S, p a ∉ D a
  sub : ∀ a ∈ S, E a ⊆ D a
  sizeD : ∀ a ∈ S, (D a).card ≤ 5
  sizeE : ∀ a ∈ S, (E a).card ≤ 2
  side : ∀ a ∈ S, SeesSide G (x a) (p a) (y a) (E a)
  spare : ∀ a ∈ S, ∀ F : Finset V, F.card ≤ 4096 →
    ∃ z, (z ∈ D a ∨ z ∉ F) ∧ z ≠ p a ∧ SeesSide G (x a) z (y a) (D a)

namespace StepFamily
variable {G} (L : StepFamily G I)

def big (a : I) := insert (L.x a) (insert (L.y a) (L.D a))
def small (a : I) := insert (L.x a) (insert (L.y a) (L.E a))

structure Costs (M B : ℕ) : Prop where
  fixLabel : ∀ p c, (L.S.filter fun a => L.p a = p ∧ c ∈ L.small a).card ≤ B
  fixSourceLabel : ∀ x p, (L.S.filter fun a => L.x a = x ∧ L.p a = p).card ≤ M
  fixSourceMark : ∀ x c, (L.S.filter fun a => L.x a = x ∧ c ∈ L.D a).card ≤ B

structure BoundedCosts (M B : ℕ) : Prop extends L.Costs M B where
  fixSourceNext : ∀ x y, (L.S.filter fun a => L.x a = x ∧ L.y a = y).card ≤ B

def src (e : I × I) := (L.x e.1, L.x e.2)
def dst (e : I × I) := (L.y e.1, L.y e.2)
def flipPair (e : I × I) := (L.rev e.1, L.rev e.2)
def marks (e : I × I) := insert (L.p e.1) (L.D e.1 ∪ L.E e.2)
def state (i : V × V) : Finset V := {i.1, i.2}
noncomputable def arcs := (L.S ×ˢ L.S).filter fun e =>
  L.p e.1 = L.p e.2 ∧ Disjoint (L.big e.1) (L.small e.2)

def LightNext (q : ℕ) : Prop := ∀ c i,
  q^5 * (L.arcs.filter fun e => L.src e = i ∧ c ∈ state (L.dst e)).card ≤
  (L.arcs.filter fun e => L.src e = i).card

end StepFamily
end Long713

end

-- SteinerAmbiguity
section

/-
# Two different completions give a spare label

Use each ambiguous ordered pair exactly once, with deterministic symmetric
choices of two labels and their witnesses. The first component of a
synchronized step carries both options, while the second needs only the
first option. This keeps the costs linear in the maximum degree.
-/

open Finset SimpleGraph
open scoped Classical
namespace Long713
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Discard pairs with a completion adjacent to an endpoint. For a fixed
endpoint and adjacent completion there are at most three other endpoints. -/
def usablePairs : Finset (V × V) :=
  (ambiguous G).filter fun a =>
    ∀ p, AllowedTriple G a.1 a.2 p → ¬ G.Adj a.1 p ∧ ¬ G.Adj a.2 p

def adjacentCompletions : Finset (V × V) :=
  univ.biUnion fun x : V => (G.neighborFinset x).biUnion fun p =>
    (completions G x p).image (fun y => (x,y))

lemma adjacentCompletions_bound (D : ℕ) (hd : ∀ x, G.degree x ≤ D) :
    (adjacentCompletions G).card ≤ Fintype.card V * (D * 3) := by
  rw [← card_univ]
  apply card_biUnion_le_card_mul
  intro x _
  have hh : (G.neighborFinset x).card ≤ D := (card_neighborFinset_eq_degree G x).le.trans (hd x)
  exact (card_biUnion_le_card_mul _ _ 3 (fun p _ =>
    card_image_le.trans (completions_card_le G x p))).trans (Nat.mul_le_mul_right _ hh)

lemma ambiguity_cover :
    ambiguous G ⊆ usablePairs G ∪ adjacentCompletions G ∪
      (adjacentCompletions G).image Prod.swap := by
  have hmem {x y p : V} (h : AllowedTriple G x y p) (ha : G.Adj x p) :
      (x,y) ∈ adjacentCompletions G := by
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_biUnion.mpr ⟨p,(G.mem_neighborFinset _ _).mpr ha,
      mem_image.mpr ⟨y,mem_completions.mpr h.rev,rfl⟩⟩⟩
  rintro ⟨x,y⟩ h
  by_cases he : ∀ p, AllowedTriple G x y p → ¬ G.Adj x p ∧ ¬ G.Adj y p
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,he⟩))
  push Not at he
  obtain ⟨p,hp,ha⟩ := he
  by_cases hx : G.Adj x p
  · exact mem_union_left _ (mem_union_right _ (hmem hp hx))
  · exact mem_union_right _ (mem_image.mpr ⟨(y,x), hmem hp.symm (ha hx), rfl⟩)

lemma usablePairs_bound (D : ℕ) (hd : ∀ x, G.degree x ≤ D) :
    (ambiguous G).card ≤ (usablePairs G).card + 6 * Fintype.card V * D := by
  have h := (card_le_card (ambiguity_cover G)).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) card_image_le))
  have ht := adjacentCompletions_bound G D hd
  rw [show 6 * Fintype.card V * D = 6 * (Fintype.card V * D) by ring]
  rw [← mul_assoc] at ht
  omega

lemma completions_comm (x y : V) : completions G x y = completions G y x := by
  ext p
  simp only [mem_completions]
  exact ⟨AllowedTriple.symm,AllowedTriple.symm⟩

lemma usablePairs_swap (a : V × V) (ha : a ∈ usablePairs G) : a.swap ∈ usablePairs G := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,fun p hp => (h₂ p hp.symm).symm⟩
  change 1 < (completions G a.2 a.1).card
  rw [completions_comm]
  exact (mem_filter.mp h₁).2

/-- A fixed two-element subset of a finite set, when one exists. -/
def ambTwo (A : Finset V) : Finset V :=
  if h : 2 ≤ A.card then (le_card_iff_exists_subset_card.mp h).choose else ∅

omit [Fintype V] [DecidableEq V] in
lemma ambTwo_subset (A : Finset V) : ambTwo A ⊆ A := by
  unfold ambTwo
  split
  · next h => exact (le_card_iff_exists_subset_card.mp h).choose_spec.1
  · exact empty_subset _

omit [Fintype V] [DecidableEq V] in
lemma ambTwo_card {A : Finset V} (h : 2 ≤ A.card) : (ambTwo A).card = 2 := by
  rw [ambTwo,dif_pos h]
  exact (le_card_iff_exists_subset_card.mp h).choose_spec.2

def ambWitness (a : V × V) (p : V) : Finset V :=
  ambTwo (common G a.1 a.2 ∩ G.neighborFinset p)

lemma ambWitness_swap (a : V × V) (p : V) : ambWitness G a.swap p = ambWitness G a p := by
  simp only [ambWitness,Prod.fst_swap,Prod.snd_swap,common_comm G a.2 a.1]

lemma ambWitness_mem {a : V × V} {p w : V} (hw : w ∈ ambWitness G a p) :
    G.Adj a.1 w ∧ G.Adj p w ∧ G.Adj a.2 w := by
  obtain ⟨hu,hv⟩ := mem_inter.mp (ambTwo_subset _ hw)
  have hx := mem_common.mp hu
  exact ⟨hx.1,(G.mem_neighborFinset _ _).mp hv,hx.2⟩

lemma ambWitness_card {a : V × V} {p : V} (hp : AllowedTriple G a.1 a.2 p) :
    (ambWitness G a p).card = 2 := by
  obtain ⟨u,v,ho,_,hm⟩ := hp.witnesses
  apply ambTwo_card
  exact one_lt_card_iff.mpr ⟨u,v,mem_inter.mpr ⟨ho.left,(G.mem_neighborFinset _ _).mpr
    (mem_common.mp hm).1.symm⟩,mem_inter.mpr ⟨ho.right,(G.mem_neighborFinset _ _).mpr
    (mem_common.mp hm).2.symm⟩,ho.uv⟩

lemma ambWitness_side {a : V × V} {p : V} (hp : AllowedTriple G a.1 a.2 p)
    {D : Finset V} (hD : ambWitness G a p ⊆ D) : SeesSide G a.1 p a.2 D := by
  obtain ⟨u,v,hu,hv,hn⟩ := one_lt_card_iff.mp
    (show 1 < (ambWitness G a p).card by rw [ambWitness_card G hp]; decide)
  obtain ⟨h₁,h₂,h₃⟩ := ambWitness_mem G hu
  exact ⟨u,v,hn,hD hu,hD hv,h₁,h₂,h₃,ambWitness_mem G hv⟩

variable [Nonempty V]

def ambChoose (A : Finset V) : V × V :=
  if h : 1 < A.card then
    ((one_lt_card_iff.mp h).choose, (one_lt_card_iff.mp h).choose_spec.choose)
  else (Classical.arbitrary V, Classical.arbitrary V)

omit [Fintype V] [DecidableEq V] in
lemma ambChoose_spec {A : Finset V} (h : 1 < A.card) :
    (ambChoose A).1 ∈ A ∧ (ambChoose A).2 ∈ A ∧ (ambChoose A).1 ≠ (ambChoose A).2 := by
  rw [ambChoose,dif_pos h]
  exact (one_lt_card_iff.mp h).choose_spec.choose_spec

def ambOptions (a : V × V) : V × V := ambChoose (completions G a.1 a.2)

lemma ambOptions_swap (a : V × V) : ambOptions G a.swap = ambOptions G a := by
  simp only [ambOptions,Prod.fst_swap,Prod.snd_swap,completions_comm G a.2 a.1]

lemma ambOptions_spec {a : V × V} (ha : a ∈ usablePairs G) :
    AllowedTriple G a.1 a.2 (ambOptions G a).1 ∧
      AllowedTriple G a.1 a.2 (ambOptions G a).2 ∧ (ambOptions G a).1 ≠ (ambOptions G a).2 := by
  obtain ⟨hp,hz,hn⟩ := ambChoose_spec (mem_filter.mp (mem_filter.mp ha).1).2
  exact ⟨mem_completions.mp hp, mem_completions.mp hz, hn⟩

def ambExtra (a : V × V) : Finset V :=
  insert (ambOptions G a).2
    (ambWitness G a (ambOptions G a).1 ∪ ambWitness G a (ambOptions G a).2)

lemma ambExtra_mem {a : V × V} {c : V} (hc : c ∈ ambExtra G a) :
    c = (ambOptions G a).2 ∨ G.Adj a.1 c ∧ G.Adj a.2 c := by
  rcases mem_insert.mp hc with he | hu
  · exact Or.inl he
  · apply Or.inr
    rcases mem_union.mp hu with h | h <;> exact ⟨(ambWitness_mem G h).1,(ambWitness_mem G h).2.2⟩

def ambiguitySteps : StepFamily G (V × V) where
  S := usablePairs G
  x := Prod.fst
  y := Prod.snd
  p := fun a => (ambOptions G a).1
  D := ambExtra G
  E := fun a => ambWitness G a (ambOptions G a).1
  rev := Prod.swap
  flip := usablePairs_swap G
  inv := fun _ _ => rfl
  rx := fun _ _ => rfl
  ry := fun _ _ => rfl
  rp := fun a _ => congrArg Prod.fst (ambOptions_swap G a)
  rD := by
    intro a _
    simp only [ambExtra,ambOptions_swap,ambWitness_swap]
  rE := by
    intro a _
    rw [ambOptions_swap,ambWitness_swap]
  xe := fun _ ha => (ambOptions_spec G ha).1.first.ne
  xp := fun _ ha => (ambOptions_spec G ha).1.second.ne
  yp := fun _ ha => (ambOptions_spec G ha).1.third.ne
  xD := by
    intro a ha hc
    rcases ambExtra_mem G hc with he | h
    · exact (ambOptions_spec G ha).2.1.second.ne he
    · exact h.1.ne rfl
  yD := by
    intro a ha hc
    rcases ambExtra_mem G hc with he | h
    · exact (ambOptions_spec G ha).2.1.third.ne he
    · exact h.2.ne rfl
  pD := by
    intro a ha hc
    rcases ambExtra_mem G hc with he | h
    · exact (ambOptions_spec G ha).2.2 he
    · exact ((mem_filter.mp ha).2 _ (ambOptions_spec G ha).1).1 h.1
  sub := fun _ _ _ h => mem_insert_of_mem (mem_union_left _ h)
  sizeD := by
    intro a ha
    obtain ⟨hp,hz,_⟩ := ambOptions_spec G ha
    refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1 |>.trans ?_)
    rw [ambWitness_card G hp, ambWitness_card G hz]
  sizeE := fun _ ha => (ambWitness_card G (ambOptions_spec G ha).1).le
  side := fun _ ha => ambWitness_side G (ambOptions_spec G ha).1 (Subset.refl _)
  spare := by
    intro a ha _ _
    obtain ⟨_,hz,hn⟩ := ambOptions_spec G ha
    exact ⟨_,Or.inl (mem_insert_self _ _),hn.symm,
      ambWitness_side G hz (fun _ h => mem_insert_of_mem (mem_union_right _ h))⟩

/-- With the point and label fixed there are at most three endpoints. -/
def ambFrom (x p : V) : Finset (V × V) :=
  (completions G x p).image fun y => (x,y)

omit [Nonempty V] in
lemma ambFrom_card (x p : V) : (ambFrom G x p).card ≤ 3 :=
  card_image_le.trans (completions_card_le G x p)

lemma ambFrom_mem {a : V × V} (ha : a ∈ usablePairs G) :
    a ∈ ambFrom G a.1 (ambOptions G a).1 :=
  mem_image.mpr ⟨a.2,mem_completions.mpr (ambOptions_spec G ha).1.rev,rfl⟩

/-- For the second component the smaller mark set excludes the spare.
Both endpoints cost three possibilities. A prescribed witness restricts
the first endpoint to its neighborhood. -/
lemma ambLabel_bound (p c : V) :
    ((ambiguitySteps G).S.filter fun a =>
        (ambiguitySteps G).p a = p ∧ c ∈ (ambiguitySteps G).small a).card ≤
      3 * G.degree c + 6 := by
  let T := (G.neighborFinset c).biUnion fun x => ambFrom G x p
  have hT : T.card ≤ G.degree c * 3 := by
    rw [← card_neighborFinset_eq_degree]
    exact card_biUnion_le_card_mul _ _ _ (fun x _ => ambFrom_card G x p)
  have hA := ambFrom_card G c p
  have hB : ((ambFrom G c p).image Prod.swap).card ≤ 3 := card_image_le.trans hA
  refine le_trans (b := (ambFrom G c p ∪ (ambFrom G c p).image Prod.swap ∪ T).card)
    (card_le_card ?_) ?_
  · intro a ha
    obtain ⟨hs,hp,hc⟩ := mem_filter.mp ha
    change (ambOptions G a).1 = p at hp
    have hfrom := ambFrom_mem G hs
    rw [hp] at hfrom
    change c ∈ insert a.1 (insert a.2 (ambWitness G a (ambOptions G a).1)) at hc
    simp only [mem_insert] at hc
    rcases hc with he | he | hw
    · subst c
      exact mem_union_left _ (mem_union_left _ hfrom)
    · subst c
      have hf := ambFrom_mem G (usablePairs_swap G a hs)
      rw [ambOptions_swap,hp] at hf
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨a.swap,hf,rfl⟩))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a.1,
        (G.mem_neighborFinset _ _).mpr (ambWitness_mem G hw).1.symm,hfrom⟩)
  · refine (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) hT).trans ?_)
    rw [mul_comm 3]
    omega

lemma ambSourceLabel_bound (x p : V) :
    ((ambiguitySteps G).S.filter fun a =>
        (ambiguitySteps G).x a = x ∧ (ambiguitySteps G).p a = p).card ≤ 3 := by
  refine le_trans (card_le_card ?_) (ambFrom_card G x p)
  intro a ha
  obtain ⟨hs,hx,hp⟩ := mem_filter.mp ha
  change a.1 = x at hx
  change (ambOptions G a).1 = p at hp
  rw [← hx,← hp]
  exact ambFrom_mem G hs

/-- For the first component the extra label also costs at most three:
its identity is enough to recover a list of possible endpoints. -/
lemma ambSourceMark_bound (x c : V) :
    ((ambiguitySteps G).S.filter fun a =>
        (ambiguitySteps G).x a = x ∧ c ∈ (ambiguitySteps G).D a).card ≤ G.degree c + 3 := by
  let T := (G.neighborFinset c).image fun y => (x,y)
  have hT : T.card ≤ G.degree c := card_image_le.trans (card_neighborFinset_eq_degree G c).le
  refine le_trans (b := (T ∪ ambFrom G x c).card) (card_le_card ?_)
    ((card_union_le _ _).trans (Nat.add_le_add hT (ambFrom_card G x c)))
  intro a ha
  obtain ⟨hs,hx,hc⟩ := mem_filter.mp ha
  change a.1 = x at hx
  rcases ambExtra_mem G hc with he | hw
  · subst x c
    exact mem_union_right _ (mem_image.mpr ⟨a.2,
      mem_completions.mpr (ambOptions_spec G hs).2.1.rev,rfl⟩)
  · exact mem_union_left _ (mem_image.mpr ⟨a.2,(G.mem_neighborFinset _ _).mpr hw.2.symm,
      Prod.ext hx.symm rfl⟩)

lemma ambSourceNext_bound (x y : V) :
    ((ambiguitySteps G).S.filter fun a =>
        (ambiguitySteps G).x a = x ∧ (ambiguitySteps G).y a = y).card ≤ 1 := by
  refine le_trans (card_le_card ?_) (card_singleton (x,y)).le
  intro a ha
  obtain ⟨_,hx,hy⟩ := mem_filter.mp ha
  exact mem_singleton.mpr (Prod.ext hx hy)

lemma ambiguity_bounded_costs {D M B : ℕ} (hd : ∀ x, G.degree x ≤ D)
    (hm : 3 ≤ M) (hb : 3 * D + 6 ≤ B) : (ambiguitySteps G).BoundedCosts M B := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro p c
    exact (ambLabel_bound G p c).trans (by have := hd c; omega)
  · exact fun x p => (ambSourceLabel_bound G x p).trans hm
  · intro x c
    exact (ambSourceMark_bound G x c).trans (by have := hd c; omega)
  · exact fun x y => (ambSourceNext_bound G x y).trans (by omega)

omit [Nonempty V] in
theorem ambiguous_step_family_le (q : ℕ) (hq : 10^110 ≤ q)
    (hn : Fintype.card V ≤ q^201) (hd : ∀ x, G.degree x ≤ q^101)
    (hamb : q^399 ≤ (ambiguous G).card) :
    ∃ (I : Type) (L : StepFamily G I), q^398 ≤ L.S.card ∧ L.BoundedCosts (q^48) (q^130) := by
  have hq' : 1 ≤ q := by omega
  have hp : 0 < (ambiguous G).card := lt_of_lt_of_le (pow_pos hq' _) hamb
  obtain ⟨a,_⟩ := card_pos.mp hp
  let : Nonempty V := ⟨a.1⟩
  refine ⟨V × V,ambiguitySteps G,?_,?_⟩
  · change q^398 ≤ (usablePairs G).card
    have h₁ := usablePairs_bound G _ hd
    have h₂ : 6 * Fintype.card V * q^101 ≤ 6 * q^398 := by
      rw [mul_assoc]
      apply Nat.mul_le_mul_left
      exact (Nat.mul_le_mul_right _ hn).trans (by
        rw [← pow_add, show 201+101 = 302 from rfl]
        exact Nat.pow_le_pow_right hq' (by decide))
    have h₃ : 7 * q^398 ≤ q^399 := by
      rw [pow_succ' q 398]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  · apply ambiguity_bounded_costs G hd
    · exact le_trans (show 3 ≤ q by omega) (Nat.le_self_pow (by decide) q)
    · have h₄ : 9 * q^101 ≤ q^102 := by
        rw [pow_succ' q 101]
        exact Nat.mul_le_mul_right _ (by omega)
      have h₅ := Nat.pow_le_pow_right hq' (show 102 ≤ 130 by decide)
      have h₆ := Nat.one_le_pow 101 q hq'
      omega

omit [Nonempty V] in
theorem ambiguous_step_family (q : ℕ) (hq : 10^110 ≤ q)
    (hn : Fintype.card V = q^200) (hd : ∀ x, G.degree x ≤ q^101)
    (hamb : q^399 ≤ (ambiguous G).card) :
    ∃ (I : Type) (L : StepFamily G I), q^398 ≤ L.S.card ∧ L.BoundedCosts (q^48) (q^130) :=
  ambiguous_step_family_le G q hq
    (hn.le.trans (Nat.pow_le_pow_right (by omega) (by decide))) hd hamb

end
end Long713

end

-- ListStep
section

/- Reversible steps from dyadic common-neighbor lists. -/
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace Long713
namespace PolygonLists

abbrev Token (V : Type) := ((V × V) × V) × V × V

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m R : ℕ}
variable (L : PolygonLists G m R)

/-- The key and an ordered off-diagonal pair of its row. -/
def tokens : Finset (Token V) :=
  (L.keys ×ˢ univ).filter fun a => a.2 ∈ (L.rows a.1).offDiag

lemma token_mem {a : Token V} :
    a ∈ L.tokens ↔ a.1 ∈ L.keys ∧ a.2.1 ∈ L.rows a.1 ∧ a.2.2 ∈ L.rows a.1 ∧ a.2.1 ≠ a.2.2 := by
  simp [tokens,mem_offDiag]

def tag (a : Token V) : Finset V := {a.1.1.1, a.1.1.2}

def rev (a : Token V) : Token V := (a.1,a.2.2,a.2.1)

lemma flip {a : Token V} (ha : a ∈ L.tokens) : rev a ∈ L.tokens := by
  obtain ⟨hk,hx,hy,hne⟩ := L.token_mem.mp ha
  exact L.token_mem.mpr ⟨hk,hy,hx,hne.symm⟩

lemma not_tag {a : Token V} {z : V} (hz : z ∈ common G a.1.1.1 a.1.1.2) :
    z ∉ tag a := by
  rw [tag,mem_insert,mem_singleton]
  exact not_or.mpr ⟨(mem_common.mp hz).1.ne.symm,(mem_common.mp hz).2.ne.symm⟩

lemma visible {a : Token V} (ha : a ∈ L.tokens) {p : V}
    (hp : p ∈ common G a.1.1.1 a.1.1.2) :
    SeesSide G a.2.1 p a.2.2 (tag a) := by
  obtain ⟨hk,hx,hy,_⟩ := L.token_mem.mp ha
  obtain ⟨hx₁,hx₂⟩ := mem_common.mp (L.point_mem _ hk _ hx)
  obtain ⟨hy₁,hy₂⟩ := mem_common.mp (L.point_mem _ hk _ hy)
  obtain ⟨hp₁,hp₂⟩ := mem_common.mp hp
  exact ⟨_,_,L.tag_ne _ hk,by simp [tag],by simp [tag],
    hx₁.symm,hp₁.symm,hy₁.symm,hx₂.symm,hp₂.symm,hy₂.symm⟩

def family (hr : 4098 < R) : StepFamily G (Token V) where
  S := L.tokens
  x a := a.2.1
  y a := a.2.2
  p a := a.1.2
  D := tag
  E := tag
  rev := rev
  flip := fun _ => L.flip
  inv := fun _ _ => rfl
  rx := fun _ _ => rfl
  ry := fun _ _ => rfl
  rp := fun _ _ => rfl
  rD := fun _ _ => rfl
  rE := fun _ _ => rfl
  xe := fun _ ha => (L.token_mem.mp ha).2.2.2
  xp := fun _ ha => L.point_ne _ (L.token_mem.mp ha).1 _ (L.token_mem.mp ha).2.1
  yp := fun _ ha => L.point_ne _ (L.token_mem.mp ha).1 _ (L.token_mem.mp ha).2.2.1
  xD := fun _ ha => not_tag (L.point_mem _ (L.token_mem.mp ha).1 _ (L.token_mem.mp ha).2.1)
  yD := fun _ ha => not_tag (L.point_mem _ (L.token_mem.mp ha).1 _ (L.token_mem.mp ha).2.2.1)
  pD := fun _ ha => not_tag (L.label_mem _ (L.token_mem.mp ha).1)
  sub := fun _ _ => Subset.rfl
  sizeD := fun a _ => (card_insert_le _ _).trans (by simp)
  sizeE := fun a _ => (card_insert_le _ _).trans (by simp)
  side := fun _ ha => L.visible ha (L.label_mem _ (L.token_mem.mp ha).1)
  spare := by
    intro a ha F hf
    have hk := (L.token_mem.mp ha).1
    have h₁ := card_insert_le a.2.2 F
    have h₂ := card_insert_le a.2.1 (insert a.2.2 F)
    obtain ⟨z,hz,hne⟩ := exists_mem_notMem_of_card_lt_card
      (show #(insert a.2.1 (insert a.2.2 F)) < (L.rows a.1).card from
        lt_of_lt_of_le (by omega) (L.size_min _ hk))
    exact ⟨z,Or.inr (fun h => hne (mem_insert_of_mem (mem_insert_of_mem h))),
      L.point_ne _ hk _ hz,L.visible ha (L.point_mem _ hk _ hz)⟩

lemma token_count (hr : 2 ≤ R) : L.mass * R ≤ L.tokens.card * 2 := by
  have h : L.tokens.card = ∑ k ∈ L.keys, (L.rows k).offDiag.card := by
    unfold tokens
    rw [card_eq_sum_ones,sum_filter,sum_product]
    apply sum_congr rfl
    intro k _
    change (∑ y : V × V, if y ∈ (L.rows k).offDiag then (1:ℕ) else 0) = _
    simp only [sum_boole,Nat.cast_id, filter_mem_eq_inter, univ_inter]
  rw [h,PolygonLists.mass,sum_mul,sum_mul]
  apply sum_le_sum
  intro k hk
  rw [offDiag_card,← Nat.mul_sub_one, mul_assoc]
  exact Nat.mul_le_mul_left _ (by have := L.size_min _ hk; omega)

lemma project_bound {I J : Type} [DecidableEq J] (S : Finset I) (T : Finset J) (f : I → J) (b : ℕ)
    (h : ∀ a ∈ S, f a ∈ T)
    (hb : ∀ j ∈ T, (S.filter fun a => f a = j).card ≤ b) :
    S.card ≤ T.card*b := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := T) h]
  simpa using sum_le_sum hb

lemma fixed_tag {S : Finset (Token V)} (x p : V)
    (h : ∀ a ∈ S, a ∈ L.tokens ∧ a.2.1 = x ∧ a.1.2 = p)
    (T : Finset (V × V)) (ht : ∀ a ∈ S, a.1.1 ∈ T) : S.card ≤ T.card * (2*R) := by
  refine project_bound S T (fun a => a.1.1) (2*R) ht ?_
  intro t _
  by_cases hkey : (t,p) ∈ L.keys
  · refine le_trans ?_ (L.size_max _ hkey).le
    apply card_le_card_of_injOn (fun a => a.2.2)
    · intro a ha
      obtain ⟨hs,he⟩ := mem_filter.mp ha
      obtain ⟨htok,_,hp⟩ := h a hs
      have he' : a.1 = (t,p) := Prod.ext he hp
      exact he' ▸ (L.token_mem.mp htok).2.2.1
    · intro a ha b hb he
      obtain ⟨hs₁,ht₁⟩ := mem_filter.mp ha
      obtain ⟨hs₂,ht₂⟩ := mem_filter.mp hb
      obtain ⟨_,hx₁,hp₁⟩ := h a hs₁
      obtain ⟨_,hx₂,hp₂⟩ := h b hs₂
      exact Prod.ext (Prod.ext (ht₁.trans ht₂.symm) (hp₁.trans hp₂.symm))
        (Prod.ext (hx₁.trans hx₂.symm) he)
  · have hz : (S.filter fun a => a.1.1 = t) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨hs,he⟩ := mem_filter.mp ha
      obtain ⟨htok,_,hp⟩ := h a hs
      have he' : a.1 = (t,p) := Prod.ext he hp
      exact hkey (he' ▸ (L.token_mem.mp htok).1)
    rw [hz,card_empty]
    exact Nat.zero_le _

lemma tag_info {a : Token V} (ha : a ∈ L.tokens) :
    a.1.1.1 ∈ common G a.2.1 a.1.2 ∧ a.1.1.2 ∈ common G a.2.1 a.1.2 ∧
    (common G a.2.1 a.1.2).card < 2*m := by
  obtain ⟨hk,hx,_⟩ := L.token_mem.mp ha
  obtain ⟨hx₁,hx₂⟩ := mem_common.mp (L.point_mem _ hk _ hx)
  obtain ⟨hp₁,hp₂⟩ := mem_common.mp (L.label_mem _ hk)
  exact ⟨mem_common.mpr ⟨hx₁.symm,hp₁.symm⟩,mem_common.mpr ⟨hx₂.symm,hp₂.symm⟩,
    L.codeg_lt _ hk _ hx⟩

lemma source_label (x p : V) :
    (L.tokens.filter fun a => a.2.1 = x ∧ a.1.2 = p).card ≤ 8*m^2*R := by
  let S := L.tokens.filter fun a => a.2.1 = x ∧ a.1.2 = p
  by_cases h : S.Nonempty
  · obtain ⟨a,ha⟩ := h
    obtain ⟨hm,hx,hp⟩ := mem_filter.mp ha
    have ht := (L.tag_info hm).2.2
    rw [hx,hp] at ht
    have t : ∀ b ∈ S, b.1.1 ∈ common G x p ×ˢ common G x p := by
      intro b hb
      obtain ⟨h₁,he,he'⟩ := mem_filter.mp hb
      rw [← he, ← he']
      exact mem_product.mpr ⟨(L.tag_info h₁).1,(L.tag_info h₁).2.1⟩
    refine (L.fixed_tag x p (fun _ hb => mem_filter.mp hb) _ t).trans ?_
    rw [card_product]
    calc
      _ ≤ 2*m*(2*m)*(2*R) := Nat.mul_le_mul_right _ (Nat.mul_le_mul ht.le ht.le)
      _ = _ := by ring
  · change S.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp h]

lemma mark_pair {S : Finset (Token V)} (x p c : V)
    (h : ∀ a ∈ S, a ∈ L.tokens ∧ a.2.1 = x ∧ a.1.2 = p ∧ c ∈ tag a) :
    S.card ≤ 8*m*R := by
  by_cases hs : S.Nonempty
  · obtain ⟨a,ha⟩ := hs
    obtain ⟨hm,hx,hp,_⟩ := h a ha
    have ht := (L.tag_info hm).2.2
    rw [hx,hp] at ht
    let A := ({c} : Finset V) ×ˢ common G x p
    let B := common G x p ×ˢ ({c} : Finset V)
    have t : ∀ b ∈ S, b.1.1 ∈ A ∪ B := by
      intro b hb
      obtain ⟨h₁,he,he',hc⟩ := h b hb
      unfold A B
      rw [← he, ← he']
      rcases (by simpa [tag] using hc : c = b.1.1.1 ∨ c = b.1.1.2) with rfl|rfl
      · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton_self _, (L.tag_info h₁).2.1⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨(L.tag_info h₁).1,mem_singleton_self _⟩)
    have hs' := L.fixed_tag x p (S := S) (fun b hb =>
      ⟨(h b hb).1,(h b hb).2.1,(h b hb).2.2.1⟩) _ t
    refine (hs'.trans (Nat.mul_le_mul_right _ (card_union_le _ _))).trans ?_
    simp only [A,B,card_product,card_singleton,mul_one,one_mul]
    calc
      _ ≤ (2*m+2*m)*(2*R) := Nat.mul_le_mul_right _ (Nat.add_le_add ht.le ht.le)
      _ = _ := by ring
  · simp [not_nonempty_iff_eq_empty.mp hs]

lemma mark_adj {a : Token V} (ha : a ∈ L.tokens) {c : V} (hc : c ∈ tag a) :
    a.2.1 ∈ G.neighborFinset c ∧ a.1.2 ∈ G.neighborFinset c := by
  have t : c ∈ common G a.2.1 a.1.2 := by
    rcases (by simpa [tag] using hc : c = a.1.1.1 ∨ c = a.1.1.2) with rfl|rfl
    · exact (L.tag_info ha).1
    · exact (L.tag_info ha).2.1
  exact ⟨(G.mem_neighborFinset _ _).mpr (mem_common.mp t).1.symm,
    (G.mem_neighborFinset _ _).mpr (mem_common.mp t).2.symm⟩

variable {q : ℕ}

lemma mark_source (hd : ∀ x, G.degree x ≤ q^101) (x c : V) :
    (L.tokens.filter fun a => a.2.1 = x ∧ c ∈ tag a).card ≤ 8*q^101*m*R := by
  calc
    _ ≤ (G.neighborFinset c).card*(8*m*R) := by
      apply project_bound _ _ (fun a => a.1.2)
      · intro a ha
        obtain ⟨h,_,hc⟩ := mem_filter.mp ha
        exact (L.mark_adj h hc).2
      · intro p _
        apply L.mark_pair x p c
        intro a ha
        obtain ⟨h,hp⟩ := mem_filter.mp ha
        obtain ⟨ha,hx,hc⟩ := mem_filter.mp h
        exact ⟨ha,hx,hp,hc⟩
    _ ≤ q^101*(8*m*R) := Nat.mul_le_mul_right _
      ((G.card_neighborFinset_eq_degree _).le.trans (hd _))
    _ = _ := by ring

lemma mark_label (hd : ∀ x, G.degree x ≤ q^101) (p c : V) :
    (L.tokens.filter fun a => a.1.2 = p ∧ c ∈ tag a).card ≤ 8*q^101*m*R := by
  calc
    _ ≤ (G.neighborFinset c).card*(8*m*R) := by
      apply project_bound _ _ (fun a => a.2.1)
      · intro a ha
        obtain ⟨h,_,hc⟩ := mem_filter.mp ha
        exact (L.mark_adj h hc).1
      · intro x _
        apply L.mark_pair x p c
        intro a ha
        obtain ⟨h,hx⟩ := mem_filter.mp ha
        obtain ⟨ha,hp,hc⟩ := mem_filter.mp h
        exact ⟨ha,hx,hp,hc⟩
    _ ≤ q^101*(8*m*R) := Nat.mul_le_mul_right _
      ((G.card_neighborFinset_eq_degree _).le.trans (hd _))
    _ = _ := by ring

lemma costs (hr : 4098 < R) (hd : ∀ x, G.degree x ≤ q^101) (hm : m ≤ q^101) :
    (L.family hr).Costs (8*m^2*R) (32*q^101*m*R) := by
  constructor
  · intro p c
    let X := L.tokens.filter fun a => a.2.1 = c ∧ a.1.2 = p
    let Y := L.tokens.filter fun a => a.2.2 = c ∧ a.1.2 = p
    let Z := L.tokens.filter fun a => a.1.2 = p ∧ c ∈ tag a
    have hy : Y.card ≤ X.card := by
      apply card_le_card_of_injOn rev
      · intro a ha
        obtain ⟨h,he,hp⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨L.flip h,he,hp⟩
      · exact fun _ _ _ _ he => congrArg rev he
    have hx : X.card ≤ 8*q^101*m*R :=
      (L.source_label c p).trans (by rw [sq,← mul_assoc]; gcongr)
    have hz : Z.card ≤ 8*q^101*m*R := L.mark_label hd p c
    have hu : (X ∪ Y ∪ Z).card ≤ 32*q^101*m*R := by
      have t := card_union_le X Y
      have t' := card_union_le (X ∪ Y) Z
      rw [show 32*q^101*m*R = 4*(8*q^101*m*R) by ring]
      omega
    refine le_trans (card_le_card ?_) hu
    intro a ha
    obtain ⟨h,hp,hc⟩ := mem_filter.mp ha
    change c ∈ insert a.2.1 (insert a.2.2 (tag a)) at hc
    rcases mem_insert.mp hc with e|e
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,e.symm,hp⟩))
    rcases mem_insert.mp e with e|e
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,e.symm,hp⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨h,hp,e⟩)
  · exact L.source_label
  · exact fun x c => (L.mark_source hd x c).trans (by gcongr; decide)

abbrev SArc (V : Type) := Token V × Token V

def support (a : Token V) : Finset V := insert a.2.1 (insert a.2.2 (tag a))

omit [Fintype V] in
lemma support_size (a : Token V) : (support a).card ≤ 4 := by
  have h₀ := card_insert_le a.1.1.1 ({a.1.1.2} : Finset V)
  rw [card_singleton] at h₀
  have ht : (tag a).card ≤ 1+1 := h₀
  have h₁ := card_insert_le a.2.2 (tag a)
  have h₂ := card_insert_le a.2.1 (insert a.2.2 (tag a))
  unfold support
  omega

def outgoing (hr : 4098 < R) (i : V × V) : Finset (SArc V) :=
  ((L.family hr).arcs.filter fun e => (L.family hr).src e = i)

lemma outgoing_mem {hr : 4098 < R} {i : V × V} {e : SArc V} :
    e ∈ L.outgoing hr i ↔
      (e.1 ∈ L.tokens ∧ e.2 ∈ L.tokens) ∧ e.1.1.2 = e.2.1.2 ∧
        Disjoint (support e.1) (support e.2) ∧ (e.1.2.1,e.2.2.1) = i := by
  rw [outgoing,mem_filter,StepFamily.arcs,mem_filter,mem_product]
  simp only [and_assoc]
  rfl

def alternatives (e : SArc V) : Finset V :=
  L.rows e.1.1 \ insert e.1.2.1 (support e.2)

lemma many_alternatives {hr : 4098 < R} {i : V × V} {e : SArc V}
    (he : e ∈ L.outgoing hr i) : R-5 ≤ (L.alternatives e).card := by
  have t := L.size_min _ (L.token_mem.mp (L.outgoing_mem.mp he).1.1).1
  have h₁ := support_size e.2
  have h₂ := card_insert_le e.1.2.1 (support e.2)
  unfold alternatives
  have h₃ := card_le_card (show L.rows e.1.1 ⊆
      (L.rows e.1.1 \ insert e.1.2.1 (support e.2)) ∪ insert e.1.2.1 (support e.2) from by
    intro x hx
    by_cases h : x ∈ insert e.1.2.1 (support e.2)
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩))
  have h₄ := h₃.trans (card_union_le _ _)
  omega

def replace (e : SArc V) (z : V) : SArc V := ((e.1.1,e.1.2.1,z),e.2)

lemma replace_mem {hr : 4098 < R} {i : V × V} {e : SArc V}
    (he : e ∈ L.outgoing hr i) {z : V} (hz : z ∈ L.alternatives e) :
    replace e z ∈ L.outgoing hr i := by
  obtain ⟨⟨ha,hb⟩,hp,hd,hsrc⟩ := L.outgoing_mem.mp he
  obtain ⟨hkey,hx,_,_⟩ := L.token_mem.mp ha
  obtain ⟨hz₁,hz₂⟩ := mem_sdiff.mp hz
  have hne : e.1.2.1 ≠ z := fun ht => hz₂ (mem_insert.mpr (Or.inl ht.symm))
  apply L.outgoing_mem.mpr
  refine ⟨⟨L.token_mem.mpr ⟨hkey,hx,hz₁,hne⟩,hb⟩,hp,?_,hsrc⟩
  apply Finset.disjoint_left.mpr
  intro x h₁ h₂
  change x ∈ insert e.1.2.1 (insert z (tag e.1)) at h₁
  rcases mem_insert.mp h₁ with h|h
  · exact Finset.disjoint_left.mp hd (mem_insert.mpr (.inl h)) h₂
  rcases mem_insert.mp h with rfl|h
  · exact hz₂ (mem_insert_of_mem h₂)
  exact Finset.disjoint_left.mp hd (mem_insert_of_mem (mem_insert_of_mem h)) h₂

def first (hr : 4098 < R) (i : V × V) (c : V) : Finset (SArc V) :=
  (L.outgoing hr i).filter fun e => e.1.2.2 = c

def second (hr : 4098 < R) (i : V × V) (c : V) : Finset (SArc V) :=
  (L.outgoing hr i).filter fun e => e.2.2.2 = c

lemma first_bound (hr : 4098 < R) (i : V × V) (c : V) :
    (R-5) * (L.first hr i c).card ≤ (L.outgoing hr i).card := by
  let F := L.first hr i c
  calc
    _ = ∑ _e ∈ F, (R-5) := by simp [F,mul_comm]
    _ ≤ ∑ e ∈ F, (L.alternatives e).card :=
      sum_le_sum fun _ he => L.many_alternatives (mem_filter.mp he).1
    _ = (F.sigma L.alternatives).card := (card_sigma _ _).symm
    _ ≤ _ := by
      apply card_le_card_of_injOn (fun p => replace p.1 p.2)
      · rintro ⟨e,z⟩ h
        obtain ⟨he,hz⟩ := mem_sigma.mp h
        exact L.replace_mem (mem_filter.mp he).1 hz
      · rintro ⟨e,z⟩ he ⟨e',z'⟩ he' h
        have a := (mem_filter.mp (mem_sigma.mp he).1).2
        have b := (mem_filter.mp (mem_sigma.mp he').1).2
        have eq : e = e' := by
          have h' := congrArg (fun w => replace w c) h
          change ((e.1.1,e.1.2.1,c),e.2) = ((e'.1.1,e'.1.2.1,c),e'.2) at h'
          exact (show e = ((e.1.1,e.1.2.1,c),e.2) from by rw [← a]).trans
            (h'.trans (show ((e'.1.1,e'.1.2.1,c),e'.2) = e' from by rw [← b]))
        have hz : z = z' := congrArg (fun w => w.1.2.2) h
        subst e' z'
        rfl

lemma swap_mem {hr : 4098 < R} {i : V × V} {e : SArc V}
    (he : e ∈ L.outgoing hr i) : e.swap ∈ L.outgoing hr i.swap := by
  obtain ⟨⟨ha,hb⟩,hp,hd,hsrc⟩ := L.outgoing_mem.mp he
  exact L.outgoing_mem.mpr ⟨⟨hb,ha⟩,hp.symm,hd.symm,congrArg Prod.swap hsrc⟩

lemma second_bound (hr : 4098 < R) (i : V × V) (c : V) :
    (R-5) * (L.second hr i c).card ≤ (L.outgoing hr i).card := by
  have h : (L.second hr i c).card ≤ (L.first hr i.swap c).card := by
    apply card_le_card_of_injOn Prod.swap
    · intro a ha
      obtain ⟨ht,hc⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨L.swap_mem ht,hc⟩
    exact fun _ _ _ _ he => congrArg Prod.swap he
  refine ((Nat.mul_le_mul_left _ h).trans (L.first_bound _ _ _)).trans ?_
  apply card_le_card_of_injOn Prod.swap
  · exact fun _ h => L.swap_mem h
  exact fun _ _ _ _ he => congrArg Prod.swap he

theorem light (hr : 4098 < R) (hb : 2*q^5 ≤ R-5) : (L.family hr).LightNext q := by
  intro c i
  let P := L.family hr
  let F := P.arcs.filter fun e => P.src e = i ∧ c ∈ StepFamily.state (P.dst e)
  have sub : F ⊆ L.first hr i c ∪ L.second hr i c := by
    intro e he
    obtain ⟨ha,hs,hc⟩ := mem_filter.mp he
    have h : e ∈ L.outgoing hr i := mem_filter.mpr ⟨ha,hs⟩
    change c ∈ ({e.1.2.2,e.2.2.2} : Finset V) at hc
    rw [mem_insert,mem_singleton] at hc
    rcases hc with e|e
    · exact mem_union_left _ (mem_filter.mpr ⟨h,e.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h,e.symm⟩)
  change q^5 * F.card ≤ (L.outgoing hr i).card
  have t := Nat.mul_le_mul hb ((card_le_card sub).trans (card_union_le _ _))
  rw [mul_assoc,mul_add] at t
  have h₁ := L.first_bound hr i c
  have h₂ := L.second_bound hr i c
  omega

end PolygonLists

theorem list_step_family {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (q m R : ℕ) (hq : 10^110 ≤ q) (hd : ∀ x, G.degree x ≤ q^101)
    (hm : m ≤ q^101) (hr : q^6 ≤ R) (L : PolygonLists G m R) :
    ∃ P : StepFamily G (((V × V) × V) × V × V),
      L.mass * R ≤ P.S.card * 2 ∧
      P.Costs (8*m^2*R) (32*q^101*m*R) ∧ P.LightNext q := by
  have hr' : 4098 < R := by
    have := (Nat.le_self_pow (by decide : 6 ≠ 0) q).trans hr
    omega
  have h : 2*q^5 ≤ R-5 := by
    have ht := Nat.mul_le_mul_right (q^5) (show 3 ≤ q by omega)
    rw [← pow_succ',show 5+1=6 from rfl] at ht
    have := Nat.le_self_pow (by decide : 5 ≠ 0) q
    omega
  exact ⟨L.family hr',L.token_count (by omega),L.costs hr' hd hm,L.light hr' h⟩

end Long713

end
end

-- QuadStep
section

/-
# Reversible steps from clean four-point blocks

Orient each block in all 24 ways, with its two witnesses in both mark
sets and its spare in the larger one. Two prescribed distinct points
determine the block once the witnesses are fixed.
-/

namespace Long713
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (m : ℕ)

abbrev QuadBlock (V : Type) := (V × V) × Finset V
abbrev QuadIndex (V : Type) := QuadBlock V × Equiv.Perm (Fin 4)

def quadBlocks : Finset (QuadBlock V) :=
  (lowQuadPairs G m ×ˢ univ).filter fun b => b.2 ∈ cleanQuads G m b.1.1 b.1.2

lemma mem_quadBlocks {b : QuadBlock V} : b ∈ quadBlocks G m ↔
    b.1 ∈ lowQuadPairs G m ∧ b.2 ∈ cleanQuads G m b.1.1 b.1.2 := by
  simp [quadBlocks]

lemma quadBlocks_card : (quadBlocks G m).card = cleanQuadMass G m := by
  rw [quadBlocks,cleanQuadMass,card_eq_sum_ones,sum_filter,sum_product]
  refine sum_congr rfl fun t _ => ?_
  simp

lemma quadBlocks_points {b : QuadBlock V} (hb : b ∈ quadBlocks G m) :
    b.2 ⊆ common G b.1.1 b.1.2 ∧ b.2.card = 4 :=
  mem_powersetCard.mp ((cleanQuads_spec G m _ _).four ((mem_quadBlocks G m).mp hb).2)

lemma quadBlocks_tag {b : QuadBlock V} (hb : b ∈ quadBlocks G m) :
    b.1.1 ≠ b.1.2 ∧ (common G b.1.1 b.1.2).card < m := by
  obtain ⟨ne,_,lt⟩ := (mem_filter.mp ((mem_quadBlocks G m).mp hb).1).2
  exact ⟨ne,lt⟩

/-- Blocks with two prescribed distinct points. -/
def quadBlocksPair (x y : V) : Finset (QuadBlock V) :=
  (quadBlocks G m).filter fun b => x ∈ b.2 ∧ y ∈ b.2 ∧ x ≠ y

lemma quadBlocks_pair_bound (x y : V) :
    (quadBlocksPair G m x y).card ≤ m^2 := by
  let B := quadBlocksPair G m x y
  by_cases h : B.Nonempty
  · obtain ⟨b,hb⟩ := h
    obtain ⟨h₀,hx,hy,ne⟩ := mem_filter.mp hb
    have hxy : (common G x y).card < m :=
      cleanQuads_low G m ((mem_quadBlocks G m).mp h₀).2 hx hy ne
    let W := common G x y
    calc
      _ ≤ (W ×ˢ W).card := by
        apply card_le_card_of_injOn Prod.fst
        · intro a ha
          obtain ⟨ha,hx',hy',_⟩ := mem_filter.mp ha
          have sub := (quadBlocks_points G m ha).1
          exact mem_product.mpr ((quadOpposite_comm G a.1 (x,y)).mp ⟨sub hx',sub hy'⟩)
        · rintro ⟨t,Q⟩ ha ⟨t',Q'⟩ ha' he
          change t = t' at he
          subst t'
          obtain ⟨a,ax,ay,_⟩ := mem_filter.mp ha
          obtain ⟨a',ax',ay',_⟩ := mem_filter.mp ha'
          exact Prod.ext rfl ((cleanQuads_spec G m t.1 t.2).eq_of_mem
            ((mem_quadBlocks G m).mp a).2 ((mem_quadBlocks G m).mp a').2 ne ax ay ax' ay')
      _ ≤ m^2 := by rw [card_product,pow_two]; exact Nat.mul_le_mul hxy.le hxy.le
  · change B.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

/-- Blocks with a prescribed point and a prescribed witness. -/
def quadBlocksWitness (x c : V) : Finset (QuadBlock V) :=
  (quadBlocks G m).filter fun b => x ∈ b.2 ∧ (c = b.1.1 ∨ c = b.1.2)

lemma quadBlocks_witness_bound (x c : V) :
    (quadBlocksWitness G m x c).card ≤ 2 * G.degree x * m := by
  let B := quadBlocksWitness G m x c
  let T := ({c} ×ˢ G.neighborFinset x) ∪ (G.neighborFinset x ×ˢ {c})
  have tags : T.card ≤ 2 * G.degree x := by
    refine le_trans (card_union_le _ _) ?_
    rw [card_product,card_product,card_singleton,one_mul,mul_one,
      card_neighborFinset_eq_degree,two_mul]
  have map : Set.MapsTo Prod.fst (B : Set (QuadBlock V)) (T : Set (V × V)) := by
    intro b hb
    obtain ⟨a,hx,hc⟩ := mem_filter.mp hb
    obtain ⟨hu,hv⟩ := mem_common.mp ((quadBlocks_points G m a).1 hx)
    rcases hc with h | h
    · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr h.symm,
        (G.mem_neighborFinset _ _).mpr hv.symm⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨(G.mem_neighborFinset _ _).mpr hu.symm,
        mem_singleton.mpr h.symm⟩)
  have fiber (t : V × V) : (B.filter fun b => b.1 = t).card ≤ m := by
    by_cases low : (common G t.1 t.2).card < m
    · refine le_trans ?_ ((cleanQuads_spec G m t.1 t.2).through_point x |>.trans low.le)
      apply card_le_card_of_injOn Prod.snd
      · rintro ⟨t',Q⟩ h
        obtain ⟨h,e⟩ := mem_filter.mp h
        change t' = t at e
        subst t'
        obtain ⟨hb,hx,_⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨((mem_quadBlocks G m).mp hb).2,hx⟩
      · intro b hb b' hb' e
        exact Prod.ext ((mem_filter.mp hb).2.trans (mem_filter.mp hb').2.symm) e
    · have hempty : (B.filter fun b => b.1 = t) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro b hb
        obtain ⟨a,e⟩ := mem_filter.mp hb
        have h := (quadBlocks_tag G m (mem_filter.mp a).1).2
        rw [e] at h
        exact low h
      rw [hempty,card_empty]
      exact Nat.zero_le _
  calc
    _ = ∑ t ∈ T, (B.filter fun b => b.1 = t).card := card_eq_sum_card_fiberwise map
    _ ≤ ∑ _t ∈ T, m := sum_le_sum fun t _ => fiber t
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ tags

/-- All 24 orientations of each retained block. -/
def quadSteps : Finset (QuadIndex V) := quadBlocks G m ×ˢ univ

lemma perm_four_card : (univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by
  rw [card_univ,Fintype.card_perm,Fintype.card_fin]; rfl

lemma quadSteps_card : (quadSteps G m).card = cleanQuadMass G m * 24 := by
  rw [quadSteps,card_product,perm_four_card,quadBlocks_card]

lemma quadStep_block {a : QuadIndex V} (h : a ∈ quadSteps G m) :
    a.1 ∈ quadBlocks G m := (mem_product.mp h).1

def quadVertex (a : QuadIndex V) (i : Fin 4) : V :=
  if h : a.1.2.card = 4 then ((Finset.equivFinOfCardEq h).symm (a.2 i)).val
  else a.1.1.1

lemma quadVertex_mem {a : QuadIndex V} (h : a ∈ quadSteps G m) (i : Fin 4) :
    quadVertex a i ∈ a.1.2 := by
  have hc := (quadBlocks_points G m (quadStep_block G m h)).2
  rw [quadVertex,dif_pos hc]
  exact Subtype.property _

lemma quadVertex_inj {a : QuadIndex V} (h : a ∈ quadSteps G m) :
    Function.Injective (quadVertex a) := by
  have hc := (quadBlocks_points G m (quadStep_block G m h)).2
  intro i j e
  simp only [quadVertex,dif_pos hc] at e
  exact a.2.injective ((Finset.equivFinOfCardEq hc).symm.injective (Subtype.ext e))

def quadReverse (a : QuadIndex V) : QuadIndex V :=
  (a.1,(Equiv.swap (0 : Fin 4) 1).trans a.2)

omit [Fintype V] [DecidableEq V] in
lemma quadReverse_inv (a : QuadIndex V) : quadReverse (quadReverse a) = a := by
  refine Prod.ext ?_ ?_
  · rfl
  ext i
  simp [quadReverse]

omit [Fintype V] [DecidableEq V] in
lemma quadVertex_reverse (a : QuadIndex V) (i : Fin 4) :
    quadVertex (quadReverse a) i = quadVertex a (Equiv.swap 0 1 i) := rfl

def quadWitnesses (a : QuadIndex V) : Finset V := {a.1.1.1,a.1.1.2}
def quadMarks (a : QuadIndex V) : Finset V := insert (quadVertex a 3) (quadWitnesses a)

lemma quadVertex_adj {a : QuadIndex V} (h : a ∈ quadSteps G m) (i : Fin 4) :
    G.Adj (quadVertex a i) a.1.1.1 ∧ G.Adj (quadVertex a i) a.1.1.2 := by
  have sub := (quadBlocks_points G m (quadStep_block G m h)).1
  obtain ⟨u,v⟩ := mem_common.mp (sub (quadVertex_mem G m h i))
  exact ⟨u.symm,v.symm⟩

lemma quadVertex_avoids {a : QuadIndex V} (h : a ∈ quadSteps G m)
    {i : Fin 4} (hi : i ≠ 3) : quadVertex a i ∉ quadMarks a := by
  obtain ⟨u,v⟩ := quadVertex_adj G m h i
  simp [quadMarks,quadWitnesses,(quadVertex_inj G m h).ne hi,u.ne,v.ne]

lemma quadStep_side {a : QuadIndex V} (h : a ∈ quadSteps G m) (i : Fin 4)
    {D : Finset V} (sub : quadWitnesses a ⊆ D) :
    SeesSide G (quadVertex a 0) (quadVertex a i) (quadVertex a 1) D := by
  have ne := (quadBlocks_tag G m (quadStep_block G m h)).1
  obtain ⟨x,x'⟩ := quadVertex_adj G m h 0
  obtain ⟨p,p'⟩ := quadVertex_adj G m h i
  obtain ⟨y,y'⟩ := quadVertex_adj G m h 1
  exact ⟨_,_,ne,sub (by simp [quadWitnesses]),sub (by simp [quadWitnesses]),x,p,y,x',p',y'⟩

omit [Fintype V] in
lemma quadWitnesses_size (a : QuadIndex V) : (quadWitnesses a).card ≤ 2 := by
  exact (card_insert_le _ _).trans (by rw [card_singleton])

/-- Positions 0 and 1 are endpoints, 2 is the label, 3 the spare. -/
def quadFamily : StepFamily G (QuadIndex V) where
  S := quadSteps G m
  x a := quadVertex a 0
  y a := quadVertex a 1
  p a := quadVertex a 2
  D := quadMarks
  E := quadWitnesses
  rev := quadReverse
  flip a h := mem_product.mpr ⟨quadStep_block G m (a := a) h,mem_univ _⟩
  inv a _ := quadReverse_inv a
  rx a _ := by rw [quadVertex_reverse,Equiv.swap_apply_left]
  ry a _ := by rw [quadVertex_reverse,Equiv.swap_apply_right]
  rp a _ := by rw [quadVertex_reverse,Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  rD a _ := by
    unfold quadMarks
    rw [quadVertex_reverse,Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    rfl
  rE _ _ := rfl
  xe _ h := (quadVertex_inj G m h).ne (by decide)
  xp _ h := (quadVertex_inj G m h).ne (by decide)
  yp _ h := (quadVertex_inj G m h).ne (by decide)
  xD _ h := quadVertex_avoids G m h (by decide)
  yD _ h := quadVertex_avoids G m h (by decide)
  pD _ h := quadVertex_avoids G m h (by decide)
  sub _ _ := subset_insert _ _
  sizeD a _ := (card_insert_le _ _).trans (by have := quadWitnesses_size a; omega)
  sizeE a _ := quadWitnesses_size a
  side _ h := quadStep_side G m h 2 (Subset.rfl)
  spare a h _ _ := ⟨quadVertex a 3,Or.inl (mem_insert_self _ _),
    (quadVertex_inj G m h).ne (by decide),quadStep_side G m h 3 (subset_insert _ _)⟩

/-- Prescribing two distinct point roles costs at most 24m² steps. -/
lemma quad_fixed_pair (i j : Fin 4) (ne : i ≠ j) (x y : V) :
    ((quadSteps G m).filter fun a => quadVertex a i = x ∧ quadVertex a j = y).card ≤
      m^2 * 24 := by
  have sub : ((quadSteps G m).filter fun a => quadVertex a i = x ∧ quadVertex a j = y) ⊆
      quadBlocksPair G m x y ×ˢ (univ : Finset (Equiv.Perm (Fin 4))) := by
    intro a ha
    obtain ⟨h,rfl,rfl⟩ := mem_filter.mp ha
    exact mem_product.mpr ⟨mem_filter.mpr ⟨quadStep_block G m h,quadVertex_mem G m h i,
      quadVertex_mem G m h j,(quadVertex_inj G m h).ne ne⟩,mem_univ _⟩
  refine (card_le_card sub).trans ?_
  rw [card_product,perm_four_card]
  exact Nat.mul_le_mul_right _ (quadBlocks_pair_bound G m x y)

/-- The second specified vertex may play a different point role or
either witness role. -/
lemma quad_fixed_other (A : Finset (QuadIndex V)) (x c : V)
    (hA : ∀ a ∈ A, a ∈ quadSteps G m ∧ x ∈ a.1.2 ∧
      ((c ∈ a.1.2 ∧ x ≠ c) ∨ c ∈ quadWitnesses a)) :
    A.card ≤ (m^2 + 2 * G.degree x * m) * 24 := by
  have sub : A ⊆ (quadBlocksPair G m x c ∪ quadBlocksWitness G m x c) ×ˢ
      (univ : Finset (Equiv.Perm (Fin 4))) := by
    intro a ha
    obtain ⟨h,hx,hc⟩ := hA a ha
    refine mem_product.mpr ⟨?_,mem_univ _⟩
    rcases hc with ⟨hc,ne⟩ | hw
    · exact mem_union_left _ (mem_filter.mpr ⟨quadStep_block G m h,hx,hc,ne⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨quadStep_block G m h,hx,
        by simpa only [quadWitnesses,mem_insert,mem_singleton] using hw⟩)
  refine (card_le_card sub).trans ?_
  rw [card_product,perm_four_card]
  exact Nat.mul_le_mul_right _ ((card_union_le _ _).trans
    (Nat.add_le_add (quadBlocks_pair_bound G m x c) (quadBlocks_witness_bound G m x c)))

theorem quad_costs (M B : ℕ) (hM : m^2 * 24 ≤ M) (hMB : M ≤ B)
    (hB : ∀ x, (m^2 + 2 * G.degree x * m) * 24 ≤ B) :
    (quadFamily G m).BoundedCosts M B := by
  constructor
  · constructor
    · intro p c
      refine le_trans (quad_fixed_other G m _ p c ?_) (hB p)
      intro a ha
      obtain ⟨h,hp,hc⟩ := mem_filter.mp ha
      change a ∈ quadSteps G m at h
      change quadVertex a 2 = p at hp
      change c ∈ insert (quadVertex a 0) (insert (quadVertex a 1) (quadWitnesses a)) at hc
      subst p
      refine ⟨h,quadVertex_mem G m h 2,?_⟩
      simp only [mem_insert] at hc
      rcases hc with rfl | rfl | hw
      · exact Or.inl ⟨quadVertex_mem G m h 0,(quadVertex_inj G m h).ne (by decide)⟩
      · exact Or.inl ⟨quadVertex_mem G m h 1,(quadVertex_inj G m h).ne (by decide)⟩
      · exact Or.inr hw
    · intro x p
      exact (quad_fixed_pair G m 0 2 (by decide) x p).trans hM
    · intro x c
      refine le_trans (quad_fixed_other G m _ x c ?_) (hB x)
      intro a ha
      obtain ⟨h,hx,hc⟩ := mem_filter.mp ha
      change a ∈ quadSteps G m at h
      change quadVertex a 0 = x at hx
      change c ∈ insert (quadVertex a 3) (quadWitnesses a) at hc
      subst x
      refine ⟨h,quadVertex_mem G m h 0,?_⟩
      rcases mem_insert.mp hc with rfl | hw
      · exact Or.inl ⟨quadVertex_mem G m h 3,(quadVertex_inj G m h).ne (by decide)⟩
      · exact Or.inr hw
  · intro x y
    exact (quad_fixed_pair G m 0 1 (by decide) x y).trans (hM.trans hMB)

/-- The clean block alternative gives reversible steps and all four
incidence estimates with the powers used in the synchronized walk. -/
theorem quad_step_family (q : ℕ) (hq : 10^110 ≤ q) (_hn : Fintype.card V = q^200)
    (hd : ∀ x, G.degree x ≤ q^101) (hc : q^398 ≤ cleanQuadMass G (q^24)) :
    ∃ (I : Type) (L : StepFamily G I), q^398 ≤ L.S.card ∧ L.BoundedCosts (q^49) (q^130) := by
  have large : 72 ≤ q := le_trans (by decide) hq
  have hp : 0 < q := by omega
  refine ⟨QuadIndex V,quadFamily G (q^24),?_,?_⟩
  · change q^398 ≤ (quadSteps G (q^24)).card
    rw [quadSteps_card]
    exact hc.trans (Nat.le_mul_of_pos_right _ (by decide))
  apply quad_costs
  · rw [← pow_mul]
    exact (Nat.mul_le_mul_left (q^48) (by omega : 24 ≤ q)).trans_eq (pow_succ q 48).symm
  · exact Nat.pow_le_pow_right hp (by decide)
  intro x
  calc
    _ ≤ (q^125 + 2 * q^101 * q^24) * 24 := by
      apply Nat.mul_le_mul_right
      apply Nat.add_le_add
      · rw [← pow_mul]
        exact Nat.pow_le_pow_right hp (by decide)
      · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hd x))
    _ = q^125 * 72 := by
      rw [mul_assoc 2,← pow_add,show 101+24=125 from rfl]
      omega
    _ ≤ q^125 * q := Nat.mul_le_mul_left _ large
    _ ≤ q^130 := by rw [← pow_succ]; exact Nat.pow_le_pow_right hp (by decide)

end
end Long713

end

-- StepNumbers
section

/- # Numerical estimates for the three synchronized step families -/

namespace Long713

lemma step_power_margin {q c a b : ℕ} (hq : 0 < q) (hc : c ≤ q) (hab : a < b) :
    c * q^a ≤ q^b := by
  apply le_trans (Nat.mul_le_mul_right _ hc)
  rw [← pow_succ']
  exact Nat.pow_le_pow_right hq hab

theorem step_numbers_high (q m R t : ℕ) (hq : 10^110 ≤ q)
    (hm : q^23 ≤ m) (hu : m ≤ q^58) (hr : q^6 ≤ R) (ht : m*q^387*R ≤ t*2) :
    0 < t ∧ 14*q^200*(32*q^101*m*R) ≤ t ∧
      6*q^5*(q^200)^3*(8*m^2*R)*(32*q^101*m*R) ≤ t^2 := by
  have hp : 0 < q := by omega
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hr
  have hM : 0 < m := lt_of_lt_of_le (by positivity) hm
  refine ⟨?_, ?_, ?_⟩
  · have : 0 < m*q^387*R := by positivity
    omega
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 by decide)
    calc
      _ = 896*q^301*(m*R) := by ring
      _ ≤ q^387*(m*R) :=
        Nat.mul_le_mul_right _ (step_power_margin hp (by omega) (by decide))
      _ = m*q^387*R := by ring
      _ ≤ _ := ht
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    calc
      _ = (6144*q^706*m)*(m^2*R^2) := by ring
      _ ≤ (6144*q^706*q^58)*(m^2*R^2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
      _ = 6144*q^764*(m^2*R^2) := by ring
      _ ≤ q^774*(m^2*R^2) :=
        Nat.mul_le_mul_right _ (step_power_margin hp (by omega) (by decide))
      _ = (m*q^387*R)^2 := by ring
      _ ≤ (t*2)^2 := Nat.pow_le_pow_left ht 2
      _ = _ := by ring

theorem step_numbers_cross (q R t : ℕ) (hq : 10^110 ≤ q)
    (hr : q^6 ≤ R) (ht : q^397*R ≤ t*2) :
    0 < t ∧ 14*q^200*(32*q^101*q^24*R) ≤ t ∧
      6*q^5*(q^200)^3*(8*(q^24)^2*R)*(32*q^101*q^24*R) ≤ t^2 := by
  have hp : 0 < q := by omega
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hr
  refine ⟨?_, ?_, ?_⟩
  · have : 0 < q^397*R := by positivity
    omega
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 by decide)
    calc
      _ = 896*q^325*R := by ring
      _ ≤ q^397*R := Nat.mul_le_mul_right _ (step_power_margin hp (by omega) (by decide))
      _ ≤ _ := ht
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    calc
      _ = 6144*q^778*R^2 := by ring
      _ ≤ q^794*R^2 := Nat.mul_le_mul_right _ (step_power_margin hp (by omega) (by decide))
      _ = (q^397*R)^2 := by ring
      _ ≤ (t*2)^2 := Nat.pow_le_pow_left ht 2
      _ = _ := by ring

theorem step_numbers_small (q t : ℕ) (hq : 10^110 ≤ q) (ht : q^398 ≤ t) :
    0 < t ∧ 14*q^200*q^130 ≤ t ∧ 6*q^5*(q^200)^3*q^49*q^130 ≤ t^2 := by
  have hp : 0 < q := by omega
  refine ⟨lt_of_lt_of_le (by positivity) ht, ?_, ?_⟩
  · calc
      _ = 14*q^330 := by ring
      _ ≤ q^398 := step_power_margin hp (by omega) (by decide)
      _ ≤ _ := ht
  · calc
      _ = 6*q^784 := by ring
      _ ≤ q^796 := step_power_margin hp (by omega) (by decide)
      _ = (q^398)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left ht 2

end Long713

end

-- Reversal
section

/-
# Concentration of a product of involutions and associativity

All averages below are uniform finite means.  The family `T : W → Equiv.Perm V`
stands for the internal part of a product of rows.  Only the two outside
factors need to be independent uniform rows.  This allows an arbitrary
distribution on the internal products, represented by uniform sampling from W.
-/

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Long713

variable {V W : Type*}

/-- The total rows record a permutation on all inputs, while `good` records
where the original partial operation was defined. -/
structure RevRows (V : Type*) where
  M : V → Equiv.Perm V
  good : V → V → Prop
  inv : ∀ a z, M a (M a z) = z
  symm : ∀ x y, good x y → good y x
  swap : ∀ x y, good x y → M x y = M y x
  rev : ∀ x y, good x y → good x (M x y)

/-- Complete any symmetric, reversible partial triple system by fixing holes. -/
def revOfPartial (s : V → V → Option V)
    (hs : ∀ x y, s x y = s y x)
    (hr : ∀ x y z, s x y = some z → s x z = some y) : RevRows V := by
  let f (x y : V) := (s x y).getD y
  have hi (x y : V) : f x (f x y) = y := by
    cases e : s x y with
    | none => simp [f, e]
    | some z => simp [f, e, hr x y z e]
  refine ⟨fun x => ⟨f x, f x, hi x, hi x⟩,
    fun x y => ∃ z, s x y = some z, hi, ?_, ?_, ?_⟩
  · rintro x y ⟨z, hz⟩
    exact ⟨z, (hs y x).trans hz⟩
  · rintro x y ⟨z, hz⟩
    change f x y = f y x
    simp [f, hs y x, hz]
  · rintro x y ⟨z, hz⟩
    refine ⟨y, ?_⟩
    change s x (f x y) = some y
    simpa [f, hz] using hr x y z hz

def revFail (p : Prop) : ℝ := if p then 0 else 1

lemma revFail_nn (p : Prop) : 0 ≤ revFail p := by unfold revFail; split <;> simp

lemma revFail_le (p : Prop) : revFail p ≤ 1 := by unfold revFail; split <;> simp

lemma revFail_union {p q r : Prop} (h : p → q → r) :
    revFail r ≤ revFail p + revFail q := by
  by_cases hp : p
  · by_cases hq : q
    · simp [revFail, h hp hq, hp, hq]
    · simpa [show revFail p = 0 by simp [revFail, hp],
        show revFail q = 1 by simp [revFail, hq]] using revFail_le r
  · rw [show revFail p = 1 by simp [revFail, hp]]
    exact (revFail_le r).trans (le_add_of_nonneg_right (revFail_nn _))

lemma revMean_perm [Fintype V] (p : Equiv.Perm V) (f : V → ℝ) :
    (𝔼 x, f (p x)) = 𝔼 x, f x :=
  Fintype.expect_equiv p _ _ fun _ => rfl

variable (S : RevRows V)

/-- A successful closure test with proposed output u. -/
def revHit (P : Equiv.Perm V) (u z : V) : Prop :=
  S.good z (P z) ∧ S.M z (P z) = u

lemma revHit_eval {P : Equiv.Perm V} {u z : V} (h : revHit S P u z) :
    S.M u z = P z := by
  rw [← h.2, ← S.swap _ _ (S.rev _ _ h.1), S.inv]

variable [Fintype V]

def revRowLoss (a : V) : ℝ := 𝔼 z, revFail (S.good a z)
def revMissing : ℝ := 𝔼 a, revRowLoss S a

/-- Failure probability when the closing label at y predicts the one at z.
Only the latter closure needs to be genuine in this definition. -/
def revTwoStarts (P : Equiv.Perm V) : ℝ :=
  𝔼 y, 𝔼 z, revFail (revHit S P (S.M y (P y)) z)

def revConcentration [Fintype W] (T : W → Equiv.Perm V) : ℝ :=
  𝔼 w, 𝔼 c, 𝔼 b, revTwoStarts S (S.M b * (T w * S.M c))

/-- Normalized Hamming distance between the product and its reversal. -/
def revDistance (b a u : V) : ℝ :=
  𝔼 x, revFail (S.M a (S.M b (S.M u x)) = S.M u (S.M b (S.M a x)))

lemma revDistance_nn (b a u : V) : 0 ≤ revDistance S b a u :=
  expect_nonneg fun _ _ => revFail_nn _

variable [Nonempty V]

lemma revDistance_le (b a u : V) : revDistance S b a u ≤ 1 :=
  expect_le univ_nonempty fun _ _ => revFail_le _

lemma revPredict_exists (P : Equiv.Perm V) :
    ∃ u, (𝔼 z, revFail (revHit S P u z)) ≤ revTwoStarts S P := by
  obtain ⟨y, _, hy⟩ := exists_le_of_expect_le univ_nonempty
    (show (𝔼 y, 𝔼 z, revFail (revHit S P (S.M y (P y)) z)) ≤ revTwoStarts S P from le_rfl)
  exact ⟨_, hy⟩

def revPredict (P : Equiv.Perm V) : V := Classical.choose (revPredict_exists S P)

lemma revPredict_bound (P : Equiv.Perm V) :
    (𝔼 z, revFail (revHit S P (revPredict S P) z)) ≤ revTwoStarts S P :=
  Classical.choose_spec (revPredict_exists S P)

/-- For fixed internal product P, compare the triple to the predicted row
for the long product starting with a.  The reversed triple is the inverse,
so the second comparison costs exactly the same amount. -/
lemma revDistance_predict (P : Equiv.Perm V) (a b : V) :
    revDistance S b a (revPredict S (S.M b * P)) ≤
      2 * (revTwoStarts S (S.M b * P) + revTwoStarts S (S.M a * P)) := by
  let u := revPredict S (S.M b * P)
  let v := revPredict S (S.M a * P)
  let f := S.M a * S.M b * S.M u
  let g := S.M u * S.M b * S.M a
  let err (x : V) := revFail (f x = S.M v x)
  have bound : (𝔼 x, err x) ≤
      revTwoStarts S (S.M b * P) + revTwoStarts S (S.M a * P) := by
    calc
      _ ≤ 𝔼 x, (revFail (revHit S (S.M b * P) u x) +
          revFail (revHit S (S.M a * P) v x)) := by
        apply expect_le_expect
        intro x _
        apply revFail_union
        intro hb ha
        simp only [f, Equiv.Perm.mul_apply, revHit_eval S hb, revHit_eval S ha, S.inv]
      _ ≤ _ := by
        rw [expect_add_distrib]
        exact add_le_add (revPredict_bound S _) (revPredict_bound S _)
  calc
    _ ≤ 𝔼 x, (err x + err (g x)) := by
      apply expect_le_expect
      intro x _
      change revFail (f x = g x) ≤ _
      apply revFail_union
      intro hx hy
      have hfg : f (g x) = x := by
        simp only [f, g, Equiv.Perm.mul_apply, S.inv]
      rw [hfg] at hy
      exact hx.trans ((congrArg (S.M v) hy).trans (S.inv _ _))
    _ = 2 * (𝔼 x, err x) := by
      rw [expect_add_distrib, revMean_perm g err, two_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (by norm_num)

lemma revCompare {p q : Prop} {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b)
    (h : p → q → a = b) : a ≤ b + revFail p + revFail q := by
  rw [add_assoc]
  by_cases he : a = b
  · exact he.le.trans (le_add_of_nonneg_right (add_nonneg (revFail_nn _) (revFail_nn _)))
  have hh := revFail_union h
  rw [show revFail (a = b) = 1 by simp [revFail, he]] at hh
  exact (ha.trans hh).trans (le_add_of_nonneg_left hb)

/-- Conditional on b,P,z, the surrogate output
`M z (M b (P (M z c)))` is an exact permutation of the uniform label c.
It differs from the prediction only at a hole or a failed closure test. -/
lemma revCouple (P : Equiv.Perm V) (b : V) (r : V → ℝ)
    (hn : ∀ v, 0 ≤ r v) (hl : ∀ v, r v ≤ 1) :
    (𝔼 v, r v) ≤
      (𝔼 c, (r (revPredict S (S.M b * (P * S.M c))) +
        revTwoStarts S (S.M b * (P * S.M c)))) + revMissing S := by
  let Q (c : V) := S.M b * (P * S.M c)
  let u (c : V) := revPredict S (Q c)
  let D (z : V) := S.M z * (S.M b * (P * S.M z))
  let loss (c z : V) := r (u c) + revFail (revHit S (Q c) (u c) z) +
    revFail (S.good c z)
  have pointwise (z c : V) : r (D z c) ≤ loss c z := by
    apply revCompare (hl _) (hn _)
    intro hh hg
    apply congrArg r
    change S.M z (S.M b (P (S.M z c))) = u c
    rw [← S.swap c z hg]
    exact hh.2
  calc
    _ ≤ 𝔼 z, 𝔼 c, loss c z := by
      apply le_expect univ_nonempty
      intro z _
      rw [← revMean_perm (D z) r]
      exact expect_le_expect fun c _ => pointwise z c
    _ = 𝔼 c, 𝔼 z, loss c z := expect_comm _ _ _
    _ ≤ 𝔼 c, (r (u c) + revTwoStarts S (Q c) + revRowLoss S c) := by
      apply expect_le_expect
      intro c _
      unfold loss
      rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const]
      exact add_le_add_left (add_le_add_right (revPredict_bound S (Q c)) _) _
    _ = _ := by rw [expect_add_distrib]; rfl

/-- Average triple reversal error with the middle row fixed. -/
def revAt (b : V) : ℝ := 𝔼 u, 𝔼 a, revDistance S b a u

lemma revPredict_mean (P : Equiv.Perm V) :
    (𝔼 b, ((𝔼 a, revDistance S b a (revPredict S (S.M b * P))) +
      revTwoStarts S (S.M b * P))) ≤ 5 * (𝔼 b, revTwoStarts S (S.M b * P)) := by
  calc
    _ ≤ 𝔼 b, ((𝔼 a, 2 * (revTwoStarts S (S.M b * P) +
        revTwoStarts S (S.M a * P))) + revTwoStarts S (S.M b * P)) := by
      apply expect_le_expect
      intro b _
      exact add_le_add (expect_le_expect fun a _ => revDistance_predict S P a b) le_rfl
    _ = _ := by
      simp only [← mul_expect, expect_add_distrib, Fintype.expect_const]
      ring

lemma revOuter_bound (P : Equiv.Perm V) :
    (𝔼 b, revAt S b) ≤
      5 * (𝔼 c, 𝔼 b, revTwoStarts S (S.M b * (P * S.M c))) + revMissing S := by
  let loss (b c : V) := (𝔼 a, revDistance S b a (revPredict S (S.M b * (P * S.M c)))) +
    revTwoStarts S (S.M b * (P * S.M c))
  calc
    _ ≤ 𝔼 b, ((𝔼 c, loss b c) + revMissing S) := by
      apply expect_le_expect
      intro b _
      exact revCouple S P b (fun u => 𝔼 a, revDistance S b a u)
        (fun _ => expect_nonneg fun _ _ => revDistance_nn S _ _ _)
        (fun _ => expect_le univ_nonempty fun _ _ => revDistance_le S _ _ _)
    _ = (𝔼 c, 𝔼 b, loss b c) + revMissing S := by
      rw [expect_add_distrib, Fintype.expect_const, expect_comm]
    _ ≤ _ := by
      rw [mul_expect]
      exact add_le_add (expect_le_expect fun c _ => revPredict_mean S (P * S.M c)) le_rfl

/-- Quantitative three-row reversal.  Errors are normalized frequencies. -/
theorem rev_triple_bound [Fintype W] [Nonempty W] (T : W → Equiv.Perm V) :
    (𝔼 b, revAt S b) ≤ 5 * revConcentration S T + revMissing S := by
  calc
    _ ≤ 𝔼 w, (5 * (𝔼 c, 𝔼 b, revTwoStarts S (S.M b * (T w * S.M c))) +
        revMissing S) := le_expect univ_nonempty fun w _ => revOuter_bound S (T w)
    _ = _ := by
      rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
      rfl

omit [Fintype V] [Nonempty V] in
def revTwist (h a x : V) : V := S.M h (S.M a x)

omit [Fintype V] [Nonempty V] in
def revTwistGood (h a x : V) : Prop :=
  S.good a x ∧ S.good h (S.M a x)

omit [Fintype V] [Nonempty V] in
lemma revTwist_symm (h a x : V) (hg : revTwistGood S h a x) :
    revTwistGood S h x a ∧ revTwist S h a x = revTwist S h x a := by
  have hs := S.swap a x hg.1
  exact ⟨⟨S.symm _ _ hg.1, hs ▸ hg.2⟩, congrArg (S.M h) hs⟩

omit [Fintype V] [Nonempty V] in
lemma revTwist_inj (h a : V) : Function.Injective (revTwist S h a) :=
  fun _ _ he => (S.M a).injective ((S.M h).injective he)

omit [Fintype V] [Nonempty V] in
def revChain (h a x c : V) : Prop :=
  revTwistGood S h a x ∧ revTwistGood S h c (revTwist S h a x)

omit [Fintype V] [Nonempty V] in
/-- The full test includes definedness of each of the four partial products. -/
def revAssoc (h a x c : V) : Prop :=
  revTwistGood S h a x ∧ revTwistGood S h (revTwist S h a x) c ∧
  revTwistGood S h x c ∧ revTwistGood S h a (revTwist S h x c) ∧
  revTwist S h (revTwist S h a x) c = revTwist S h a (revTwist S h x c)

omit [Fintype V] [Nonempty V] in
lemma revAssoc_of_chains (h a x c : V) (h₁ : revChain S h a x c)
    (h₂ : revChain S h c x a)
    (he : S.M a (S.M h (S.M c x)) = S.M c (S.M h (S.M a x))) :
    revAssoc S h a x c := by
  obtain ⟨hl, el⟩ := revTwist_symm S _ _ _ h₁.2
  obtain ⟨hr, er⟩ := revTwist_symm S _ _ _ h₂.1
  refine ⟨h₁.1, hl, hr, ?_, ?_⟩
  · rw [← er]
    exact h₂.2
  · rw [← el, ← er]
    exact congrArg (S.M h) he.symm

def revTwistLoss (h : V) : ℝ :=
  𝔼 a, 𝔼 x, revFail (revTwistGood S h a x)

def revAssocLoss (h : V) : ℝ :=
  𝔼 c, 𝔼 a, 𝔼 x, revFail (revAssoc S h a x c)

omit [Nonempty V] in
lemma revTwist_row (h a : V) :
    (𝔼 x, revFail (revTwistGood S h a x)) ≤ revRowLoss S a + revRowLoss S h := by
  calc
    _ ≤ 𝔼 x, (revFail (S.good a x) + revFail (S.good h (S.M a x))) :=
      expect_le_expect fun _ _ => revFail_union fun h₁ h₂ => ⟨h₁, h₂⟩
    _ = _ := by
      rw [expect_add_distrib, revMean_perm (S.M a) (fun x => revFail (S.good h x))]
      rfl

lemma revTwist_loss (h : V) : revTwistLoss S h ≤ revMissing S + revRowLoss S h := by
  calc
    _ ≤ 𝔼 a, (revRowLoss S a + revRowLoss S h) :=
      expect_le_expect fun a _ => revTwist_row S h a
    _ = _ := by rw [expect_add_distrib, Fintype.expect_const]; rfl

omit [Nonempty V] in
lemma revChain_loss (h a c : V) :
    (𝔼 x, revFail (revChain S h a x c)) ≤
      revRowLoss S a + revRowLoss S h + (revRowLoss S c + revRowLoss S h) := by
  calc
    _ ≤ 𝔼 x, (revFail (revTwistGood S h a x) +
        revFail (revTwistGood S h c ((S.M h * S.M a) x))) :=
      expect_le_expect fun _ _ => revFail_union fun h₁ h₂ => ⟨h₁,h₂⟩
    _ ≤ _ := by
      rw [expect_add_distrib, revMean_perm (S.M h * S.M a) (fun x =>
        revFail (revTwistGood S h c x))]
      exact add_le_add (revTwist_row S h a) (revTwist_row S h c)

omit [Nonempty V] in
lemma revAssoc_row (h a c : V) :
    (𝔼 x, revFail (revAssoc S h a x c)) ≤
      (revRowLoss S a + revRowLoss S h + (revRowLoss S c + revRowLoss S h)) +
      (revRowLoss S c + revRowLoss S h + (revRowLoss S a + revRowLoss S h)) +
      revDistance S h a c := by
  calc
    _ ≤ 𝔼 x, (revFail (revChain S h a x c) + revFail (revChain S h c x a) +
        revFail (S.M a (S.M h (S.M c x)) = S.M c (S.M h (S.M a x)))) := by
      apply expect_le_expect
      intro x _
      refine (revFail_union (p := revChain S h a x c ∧ revChain S h c x a)
        (q := S.M a (S.M h (S.M c x)) = S.M c (S.M h (S.M a x)))
        (fun hc => revAssoc_of_chains S _ _ _ _ hc.1 hc.2)).trans ?_
      exact add_le_add (revFail_union And.intro) le_rfl
    _ ≤ _ := by
      rw [expect_add_distrib, expect_add_distrib]
      exact add_le_add (add_le_add (revChain_loss S h a c) (revChain_loss S h c a)) le_rfl

lemma revAssoc_loss (h : V) :
    revAssocLoss S h ≤ 4 * revMissing S + 4 * revRowLoss S h + revAt S h := by
  apply (expect_le_expect (s := univ) (fun c _ =>
    expect_le_expect (s := univ) fun a _ => revAssoc_row S h a c)).trans
  simp only [expect_add_distrib, Fintype.expect_const, revMissing, revAt]
  exact le_of_eq (by ring)

/-- A single middle label gives a symmetric partial operation with injective
rows, small missing-pair frequency and few failed associativity tests.
The errors added here include *all* undefined intermediate evaluations. -/
theorem rev_twist_bound [Fintype W] [Nonempty W] (T : W → Equiv.Perm V) :
    ∃ h : V, revTwistLoss S h + revAssocLoss S h ≤
      5 * revConcentration S T + 11 * revMissing S := by
  have avg : (𝔼 h, (revTwistLoss S h + revAssocLoss S h)) ≤
      5 * revConcentration S T + 11 * revMissing S := by
    calc
      _ ≤ 𝔼 h, (revMissing S + revRowLoss S h +
          (4 * revMissing S + 4 * revRowLoss S h + revAt S h)) :=
        expect_le_expect fun h _ => add_le_add (revTwist_loss S h) (revAssoc_loss S h)
      _ ≤ _ := by
        simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect]
        have hh : (𝔼 h, revRowLoss S h) = revMissing S := rfl
        rw [hh]
        linarith only [rev_triple_bound S T]
  obtain ⟨h, _, hh⟩ := exists_le_of_expect_le univ_nonempty avg
  exact ⟨h, hh⟩

end Long713
end

namespace Long713

variable {V W : Type*} [Fintype V]

lemma revFail_sum (p : V → Prop) :
    (∑ a, revFail (p a)) = (↑(#{a | ¬ p a}) : ℝ) := by
  rw [natCast_card_filter]
  exact sum_congr rfl fun i _ => by by_cases h : p i <;> simp [revFail, h]

lemma revMean₂_sum (p : V → V → Prop) :
    (𝔼 a, 𝔼 b, revFail (p a b)) =
      (↑(∑ a, #{b | ¬ p a b}) : ℝ) / (Fintype.card V : ℝ)^2 := by
  simp only [Fintype.expect_eq_sum_div_card, revFail_sum, ← sum_div, div_div,
    Nat.cast_sum, pow_two]

lemma revMean₂_card (p : V → V → Prop) :
    (𝔼 a, 𝔼 b, revFail (p a b)) =
      (↑(Nat.card {z : V × V // ¬ p z.1 z.2}) : ℝ) / (Fintype.card V : ℝ)^2 := by
  rw [revMean₂_sum, Nat.card_eq_fintype_card, Fintype.card_subtype,
    natCast_card_filter, Fintype.sum_prod_type]
  simp only [Nat.cast_sum, natCast_card_filter]

lemma revMean₃_sum (p : V → V → V → Prop) :
    (𝔼 c, 𝔼 a, 𝔼 b, revFail (p a b c)) =
      (↑(∑ a, ∑ b, #{c | ¬ p a b c}) : ℝ) / (Fintype.card V : ℝ)^3 := by
  rw [expect_comm]
  have inner (a : V) : (𝔼 c, 𝔼 b, revFail (p a b c)) =
      (↑(∑ b, #{c | ¬ p a b c}) : ℝ) / (Fintype.card V : ℝ)^2 := by
    rw [expect_comm, revMean₂_sum]
  simp_rw [inner, Fintype.expect_eq_sum_div_card, ← sum_div, div_div]
  rw [← pow_succ, Nat.cast_sum]

lemma revMissing_nn (S : RevRows V) : 0 ≤ revMissing S :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => revFail_nn _

lemma revConcentration_nn (S : RevRows V) [Fintype W] (T : W → Equiv.Perm V) :
    0 ≤ revConcentration S T :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => revFail_nn _

/-- Integer failure counts for the recovery step.  The middle label h
is fixed for all ordered triples. -/
theorem rev_recovery_input (S : RevRows V) [Nonempty V] [Fintype W] [Nonempty W]
    (T : W → Equiv.Perm V) (s : ℕ) (hs : 0 < s) (hsmall : 400 * s < Fintype.card V)
    (herror : 5 * revConcentration S T + 11 * revMissing S ≤
      ((s : ℝ) / Fintype.card V)^3) :
    ∃ h, (∑ a, ∑ b, #{x | ¬ revAssoc S h a b x}) ≤ s^3 ∧
      (∑ a, #{b | ¬ S.good a b}) ≤ s * Fintype.card V := by
  obtain ⟨h, hh⟩ := rev_twist_bound S T
  have hn : 0 < (Fintype.card V : ℝ) := by positivity
  refine ⟨h, ?_, ?_⟩
  · have hg : 0 ≤ revTwistLoss S h :=
      expect_nonneg fun _ _ => expect_nonneg fun _ _ => revFail_nn _
    have ha := (le_add_of_nonneg_left hg).trans (hh.trans herror)
    unfold revAssocLoss at ha
    rw [revMean₃_sum (revAssoc S h), div_pow] at ha
    exact_mod_cast (div_le_div_iff_of_pos_right (pow_pos hn 3)).mp ha
  · have hlo : 0 ≤ (s : ℝ) / Fintype.card V := by positivity
    have hhi : (s : ℝ) / Fintype.card V ≤ 1 := by
      rw [div_le_iff₀ hn, one_mul]
      exact_mod_cast (show s ≤ Fintype.card V by omega)
    have hpow : ((s : ℝ) / Fintype.card V)^3 ≤ (s : ℝ) / Fintype.card V := by
      rw [pow_succ, pow_two]
      exact mul_le_of_le_one_left hlo ((mul_le_of_le_one_left hlo hhi).trans hhi)
    have hm : revMissing S ≤ (s : ℝ) / Fintype.card V := by
      linarith only [herror, hpow, revMissing_nn S, revConcentration_nn S T]
    unfold revMissing revRowLoss at hm
    rw [revMean₂_sum, div_le_iff₀ (pow_pos hn 2)] at hm
    rw [show (s : ℝ) / Fintype.card V * (Fintype.card V : ℝ)^2 =
      (s : ℝ) * Fintype.card V by field_simp] at hm
    exact_mod_cast hm

end Long713

end

-- ReversalPath
section

/-
# Uniform tuples and paths with prescribed labels

To bound the error of a single path, encode *good vertex tuples* into
(label lists, start). This map has a left inverse on the good tuples.
The two ambient spaces have equal cardinality, so no extra error factor
is required for the path steps. Every path position, even on failed
inputs, is a permutation of the start conditional on the label list.
-/

open Finset Function
open scoped Classical BigOperators
noncomputable section
namespace Long713

variable {V W I : Type*}

lemma revMean_prod [Fintype V] [Fintype W] (f : V × W → ℝ) :
    (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (x,y) :=
  expect_product univ univ f

lemma revMean_mono [Fintype V] {p q : V → Prop} (h : ∀ x, p x → q x) :
    (𝔼 x, revFail (q x)) ≤ 𝔼 x, revFail (p x) := by
  apply expect_le_expect
  intro x _
  by_cases hp : p x
  · simp [revFail, hp, h _ hp]
  · rw [show revFail (p x) = 1 by simp [revFail, hp]]
    exact revFail_le _

lemma revMean_union [Fintype V] {p q r : V → Prop} (h : ∀ x, p x → q x → r x) :
    (𝔼 x, revFail (r x)) ≤ (𝔼 x, revFail (p x)) + (𝔼 x, revFail (q x)) := by
  rw [← expect_add_distrib]
  exact expect_le_expect fun x _ => revFail_union (h x)

lemma revMean_forall [Fintype I] [Fintype V] {p : I → V → Prop} {k : ℝ}
    (h : ∀ i, (𝔼 x, revFail (p i x)) ≤ k) :
    (𝔼 x, revFail (∀ i, p i x)) ≤ (Fintype.card I : ℝ) * k := by
  calc
    _ ≤ 𝔼 x, ∑ i, revFail (p i x) := by
      apply expect_le_expect
      intro x _
      by_cases hp : ∀ i, p i x
      · rw [show revFail (∀ i, p i x) = 0 by simp [revFail, hp]]
        exact sum_nonneg fun _ _ => revFail_nn _
      · obtain ⟨i,hi⟩ := not_forall.mp hp
        apply (revFail_le _).trans
        rw [← show revFail (p i x) = 1 by simp [revFail, hi]]
        exact single_le_sum (f := fun j => revFail (p j x))
          (fun j _ => revFail_nn _) (mem_univ i)
    _ ≤ ∑ _ : I, k := by
      rw [expect_sum_comm]
      exact sum_le_sum fun i _ => h i
    _ = _ := by simp

lemma revMean_count [Fintype V] (p : V → Prop) :
    (𝔼 x, revFail (p x)) = (↑(#{x | ¬ p x}) : ℝ) / Fintype.card V := by
  rw [Fintype.expect_eq_sum_div_card, revFail_sum]

/-- Replace a single coordinate by a fresh uniform value. -/
lemma revMean_update [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (i : I) (f : (I → V) → ℝ) :
    (𝔼 a, f a) = 𝔼 a, 𝔼 x, f (update a i x) := by
  let swap : ((I → V) × V) → ((I → V) × V) := fun p => (update p.1 i p.2, p.1 i)
  have hi : Involutive swap := by
    rintro ⟨a,x⟩
    simp [swap, update_idem]
  have h := revMean_perm hi.toPerm (fun p => f p.1)
  rw [revMean_prod, revMean_prod] at h
  simp only [Fintype.expect_const] at h
  exact h.symm

lemma revMean_pair [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (i j : I) (hij : i ≠ j) (f : V → V → ℝ) :
    (𝔼 a : I → V, f (a i) (a j)) = 𝔼 x, 𝔼 y, f x y := by
  rw [revMean_update i, revMean_update j]
  simp only [update_self, update_of_ne hij.symm, Fintype.expect_const]
  exact expect_comm _ _ _

lemma revMean_transfer [Fintype V] [Fintype W] (p : V → Prop) (q : W → Prop)
    (hc : Fintype.card V = Fintype.card W)
    (f : V → W) (g : W → V) (hinv : ∀ x, p x → g (f x) = x)
    (hgood : ∀ x, p x → q (f x)) :
    (𝔼 y, revFail (q y)) ≤ 𝔼 x, revFail (p x) := by
  have good : (univ.filter p).card ≤ (univ.filter q).card := by
    apply card_le_card_of_injOn f
    · exact fun x hx => mem_filter.mpr ⟨mem_univ _, hgood x (mem_filter.mp hx).2⟩
    · intro x hx y hy he
      rw [← hinv x (mem_filter.mp hx).2, ← hinv y (mem_filter.mp hy).2, he]
  have bad : #{y | ¬ q y} ≤ #{x | ¬ p x} := by
    have hp := card_filter_add_card_filter_not (s := univ) p
    have hq := card_filter_add_card_filter_not (s := univ) q
    rw [card_univ] at hp hq
    omega
  rw [revMean_count, revMean_count, hc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast bad) (by positivity)

abbrev RevIndex (V : Type*) := (Fin 253 → V) × V × V

def revPack (f : Fin 256 → V) : RevIndex V :=
  (fun i => f ⟨i.val+1,by omega⟩, f 0, f 254)

def revUnpack (p : RevIndex V) (i : Fin 256) : V :=
  if i.val = 0 then p.2.1 else
  if h : i.val < 254 then p.1 ⟨i.val-1,by omega⟩ else p.2.2

lemma revUnpack_pack (f : Fin 256 → V) (i : Fin 256) (hi : i.val < 255) :
    revUnpack (revPack f) i = f i := by
  unfold revUnpack revPack
  split
  · apply congrArg f; apply Fin.ext; simp; omega
  · split <;> apply congrArg f <;> apply Fin.ext <;> simp <;> omega

variable (S : RevRows V)

def revSteps (w : Fin 253 → V) : ℕ → Equiv.Perm V
  | 0 => 1
  | n+1 =>
    if h : n < 253 then S.M (w ⟨n,h⟩) * revSteps w n else revSteps w n

def revInternal (w : Fin 253 → V) : Equiv.Perm V := revSteps S w 253

def revPath (p : RevIndex V) (i : Fin 256) : Equiv.Perm V :=
  if i.val = 0 then 1 else
  if i.val = 255 then S.M p.2.2 * (revInternal S p.1 * S.M p.2.1) else
    revSteps S p.1 (i.val-1) * S.M p.2.1

lemma revPath_start (p : RevIndex V) : revPath S p 0 = 1 := by simp [revPath]

lemma revPath_end (p : RevIndex V) :
    revPath S p 255 = S.M p.2.2 * (revInternal S p.1 * S.M p.2.1) := by simp [revPath]

lemma revPath_step (p : RevIndex V) (i : Fin 256) (hi : i.val < 255) :
    revPath S p (i+1) = S.M (revUnpack p i) * revPath S p i := by
  have hi' : (i+1).val = i.val+1 := by
    rw [Fin.val_add, Nat.mod_eq_of_lt (by simp; omega)]
    rfl
  unfold revPath revUnpack
  rw [hi', if_neg (by omega : i.val+1 ≠ 0)]
  by_cases h : i.val = 0
  · simp [h, revSteps]
  by_cases ht : i.val < 254
  · rw [if_neg (by omega : i.val + 1 ≠ 255), if_neg h, dif_pos ht, if_neg h,
      if_neg (by omega : i.val ≠ 255), Nat.add_sub_cancel]
    have e := revSteps.eq_2 S p.1 (i.val-1)
    rw [dif_pos (by omega : i.val-1 < 253), show (i.val - 1).succ = i.val by omega] at e
    rw [e, mul_assoc]
  · rw [if_pos (by omega : i.val+1 = 255), if_neg h, dif_neg ht, if_neg h,
      if_neg (by omega : i.val ≠ 255), show i.val-1 = 253 by omega]
    rfl

def revVertex (p : RevIndex V) (x : V) (i : Fin 256) : V := revPath S p i x
def revLabel (a : Fin 256 → V) (i : Fin 256) : V := S.M (a i) (a (i+1))
def revValid (a : Fin 256 → V) : Prop := ∀ i, S.good (a i) (a (i+1))

lemma revPath_inverse (a : Fin 256 → V) (ha : revValid S a) :
    revVertex S (revPack (revLabel S a)) (a 0) = a := by
  funext i
  induction i using Fin.induction with
  | zero => simp [revVertex, revPath_start]
  | succ i ih =>
    have hi : i.castSucc.val < 255 := i.isLt
    have he : i.succ = i.castSucc + 1 := by
      ext
      rw [Fin.val_add, Nat.mod_eq_of_lt (by simp; omega)]
      rfl
    unfold revVertex at *
    rw [he, revPath_step S _ _ hi, Equiv.Perm.mul_apply, ih, revUnpack_pack _ _ hi,
      revLabel, ← S.swap _ _ (S.rev _ _ (ha i.castSucc)), S.inv]

def revEncoded (ok : (Fin 256 → V) → Prop) (p : RevIndex V) (x : V) : Prop :=
  ok (revVertex S p x) ∧
  ∀ i : Fin 256, i.val < 255 → revLabel S (revVertex S p x) i = revUnpack p i

lemma revPath_transfer [Fintype V] (ok : (Fin 256 → V) → Prop)
    (hok : ∀ a, ok a → revValid S a) :
    (𝔼 p, 𝔼 x, revFail (revEncoded S ok p x)) ≤ 𝔼 a, revFail (ok a) := by
  rw [← revMean_prod (fun t : RevIndex V × V => revFail (revEncoded S ok t.1 t.2))]
  apply revMean_transfer ok (fun t : RevIndex V × V => revEncoded S ok t.1 t.2) _
    (fun a => (revPack (revLabel S a), a 0)) (fun t => revVertex S t.1 t.2)
  · exact fun a ha => revPath_inverse S a (hok _ ha)
  · intro a ha
    change revEncoded S ok (revPack (revLabel S a)) (a 0)
    unfold revEncoded
    rw [revPath_inverse S a (hok _ ha)]
    exact ⟨ha, fun i hi => (revUnpack_pack _ _ hi).symm⟩
  · simp only [RevIndex, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [show 256 = 253+1+1+1 by decide, pow_succ, pow_succ, pow_succ]
    simp only [mul_assoc]

lemma revClosing (p : RevIndex V) (x : V) (ha : revValid S (revVertex S p x)) :
    S.good x (revPath S p 255 x) ∧
      S.M x (revPath S p 255 x) = revLabel S (revVertex S p x) 255 := by
  have e : (255 : Fin 256) + 1 = 0 := by decide
  have h := ha 255
  simp only [revVertex, e, revPath_start, Equiv.Perm.one_apply] at h
  simp only [revLabel, revVertex, e, revPath_start, Equiv.Perm.one_apply]
  exact ⟨S.symm _ _ h, (S.swap _ _ h).symm⟩

end Long713
end

end

-- Rings
section

/-
# Embedding two synchronized polygons

Each side owns its initial point, a label and two witnesses. The final
labels must differ, and all previous labels match between the polygons.
-/

open SimpleGraph Finset
open scoped Classical
namespace Long713

variable {V : Type*}

def sideSymbol (x p : Fin 256 → V) (u : Fin 256 → Fin 2 → V)
    (i : Fin 256) (r : Fin 4) : V :=
  ![x i, p i, u i 0, u i 1] r

structure RingInjective (x p : Fin 2 → Fin 256 → V) (u : Fin 2 → Fin 256 → Fin 2 → V) : Prop where
  points : ∀ j i j' i', x j i = x j' i' → j = j' ∧ i = i'
  labels : ∀ j i j' i', p j i = p j' i' ↔ i = i' ∧ (i.val < 255 ∨ j = j')
  witnesses : ∀ j i k j' i' k', u j i k = u j' i' k' → j = j' ∧ i = i' ∧ k = k'
  point_label : ∀ j i j' i', x j i ≠ p j' i'
  point_wit : ∀ j i j' i' k', x j i ≠ u j' i' k'
  label_wit : ∀ j i j' i' k', p j i ≠ u j' i' k'

/-- Before the matching labels have been identified, the two polygons
give three kinds of slots. -/
inductive RingSlot where
  | vertex (j : Fin 2) (i : Fin 256)
  | tag (j : Fin 2) (i : Fin 256)
  | witness (j : Fin 2) (i : Fin 256) (k : Fin 2)

def ringEval (x p : Fin 2 → Fin 256 → V) (u : Fin 2 → Fin 256 → Fin 2 → V) :
    RingSlot → V
  | .vertex j i => x j i
  | .tag j i => p j i
  | .witness j i k => u j i k

lemma RingInjective.transfer {W : Type*}
    {x p : Fin 2 → Fin 256 → V} {u : Fin 2 → Fin 256 → Fin 2 → V}
    {a b : Fin 2 → Fin 256 → W} {c : Fin 2 → Fin 256 → Fin 2 → W}
    (h : RingInjective x p u) (h' : RingInjective a b c) {s t : RingSlot}
    (e : ringEval x p u s = ringEval x p u t) : ringEval a b c s = ringEval a b c t := by
  cases s <;> cases t <;> simp only [ringEval] at e ⊢
  · obtain ⟨rfl,rfl⟩ := h.points _ _ _ _ e
    rfl
  · exact False.elim (h.point_label _ _ _ _ e)
  · exact False.elim (h.point_wit _ _ _ _ _ e)
  · exact False.elim (h.point_label _ _ _ _ e.symm)
  · exact (h'.labels _ _ _ _).mpr ((h.labels _ _ _ _).mp e)
  · exact False.elim (h.label_wit _ _ _ _ _ e)
  · exact False.elim (h.point_wit _ _ _ _ _ e.symm)
  · exact False.elim (h.label_wit _ _ _ _ _ e.symm)
  · obtain ⟨rfl,rfl,rfl⟩ := h.witnesses _ _ _ _ _ _ e
    rfl

def ringPoint (j : Fin 2) (i : Fin 256) := point j i.val
def ringLabel (j : Fin 2) (i : Fin 256) := label j i.val
def ringIndex := ringEval ringPoint ringLabel wit

lemma ringIndex_injective : RingInjective ringPoint ringLabel wit := by
  constructor
  · intro j i j' i' e
    have h := congrArg Fin.val e
    simp only [ringPoint,point,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt i'.isLt] at h
    omega
  · intro j i j' i'
    simp only [Fin.ext_iff,ringLabel,label,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt i'.isLt]
    split_ifs <;> omega
  · intro j i k j' i' k' e
    have h := congrArg Fin.val e
    simp only [wit] at h
    omega
  · intro j i jj ii e
    have h := point_lt j i.val
    change (ringPoint j i).val < 512 at h
    rw [e] at h
    simp only [ringLabel,label] at h
    omega
  · intro j i j' i' k' e
    have h := point_lt j i.val
    rw [← show ringPoint j i = point j i.val from rfl,e] at h
    exact wit_ge _ _ _ (lt_trans h (by decide))
  · intro j i j' i' k' e
    have h := triple_lt (j := j) (i := i) (v := ringLabel j i) (Or.inr (Or.inr rfl))
    rw [e] at h
    exact wit_ge _ _ _ h

lemma ringIndex_surjective : Function.Surjective ringIndex := by
  intro v
  by_cases h : v.val < 512
  · let j : Fin 2 := ⟨v.val / 256, by omega⟩
    let i : Fin 256 := ⟨v.val % 256, by omega⟩
    refine ⟨.vertex j i, ?_⟩
    apply Fin.ext
    simp only [ringIndex,ringEval,ringPoint,point,Nat.mod_eq_of_lt i.isLt,j,i]
    omega
  by_cases hl : v.val < 768
  · let i : Fin 256 := ⟨v.val - 512, by omega⟩
    refine ⟨.tag 0 i, ?_⟩
    apply Fin.ext
    simp only [ringIndex,ringEval,ringLabel,label,Nat.mod_eq_of_lt i.isLt,i,Fin.val_zero,ite_self]
    omega
  by_cases hl' : v.val = 768
  · exact ⟨.tag 1 255,Fin.ext (show 768 = v.val from hl'.symm)⟩
  let j : Fin 2 := ⟨(v.val - 769) / 512, by omega⟩
  let i : Fin 256 := ⟨(v.val - 769) % 512 / 2, by omega⟩
  let k : Fin 2 := ⟨(v.val - 769) % 2, by omega⟩
  refine ⟨.witness j i k, ?_⟩
  apply Fin.ext
  simp only [ringIndex,ringEval,wit,j,i,k]
  omega

lemma point_succ_ring (j : Fin 2) (i : Fin 256) :
    point j (i.val + 1) = ringPoint j (i + 1) := by
  apply Fin.ext
  simp [ringPoint, point, Fin.val_add]

/-- A pair of rings with the prescribed incidences embeds the actual
forbidden graph on Fin 1793, using its original numbering. -/
theorem rings_copy (G : SimpleGraph V) (x p : Fin 2 → Fin 256 → V)
    (u : Fin 2 → Fin 256 → Fin 2 → V) (h : RingInjective x p u)
    (hadj : ∀ j i k, G.Adj (x j i) (u j i k) ∧ G.Adj (x j (i+1)) (u j i k) ∧
      G.Adj (p j i) (u j i k)) : Nonempty (H.Copy G) := by
  let f : Fin 1793 → V := ringEval x p u ∘ Function.surjInv ringIndex_surjective
  have hf (s : RingSlot) : f (ringIndex s) = ringEval x p u s :=
    ringIndex_injective.transfer h (Function.surjInv_eq ringIndex_surjective _)
  have hi : Function.Injective f := by
    intro a b e
    have he := h.transfer ringIndex_injective
      (s := Function.surjInv ringIndex_surjective a)
      (t := Function.surjInv ringIndex_surjective b) e
    exact (Function.surjInv_eq ringIndex_surjective a).symm.trans
      (he.trans (Function.surjInv_eq ringIndex_surjective b))
  have ha {v : Fin 1793} {j : Fin 2} {i : Fin 256} {k : Fin 2} (hv : InTriple j i v) :
      G.Adj (f v) (f (wit j i k)) := by
    have hx (i : Fin 256) : f (point j i.val) = x j i := hf (.vertex j i)
    have hp : f (label j i.val) = p j i := hf (.tag j i)
    have hw : f (wit j i k) = u j i k := hf (.witness j i k)
    rw [hw]
    rcases hv with rfl | rfl | rfl
    · rw [hx]
      exact (hadj j i k).1
    · rw [point_succ_ring,ringPoint,hx]
      exact (hadj j i k).2.1
    · rw [hp]
      exact (hadj j i k).2.2
  refine ⟨⟨⟨f,?_⟩,hi⟩⟩
  intro v w hvw
  rcases ((fromRel_adj _ _ _).mp hvw).2 with
    ⟨j,i,k,hv,rfl⟩ | ⟨j,i,k,hw,rfl⟩
  · exact ha hv
  · exact (ha hw).symm

/-- On a single ring all labels are distinct. The prescribed matches at
equal indices then rule out every unintended match between the rings. -/
lemma label_matches (p : Fin 2 → Fin 256 → V) (inj : ∀ j, Function.Injective (p j))
    (share : ∀ i, p 0 i = p 1 i ↔ i.val < 255) (j : Fin 2) (i : Fin 256)
    (j' : Fin 2) (i' : Fin 256) :
    p j i = p j' i' ↔ i = i' ∧ (i.val < 255 ∨ j = j') := by
  have he (a b : Fin 2) (k : Fin 256) : p a k = p b k ↔ k.val < 255 ∨ a = b := by
    have ha : a = 0 ∨ a = 1 := by omega
    have hb : b = 0 ∨ b = 1 := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp
    · simpa using share k
    · simpa [eq_comm] using share k
    · simp
  constructor
  · intro e
    have eq : i = i' := by
      by_cases hi : i.val < 255
      · exact inj j' (((he j j' i).mpr (Or.inl hi)).symm.trans e)
      by_cases hi' : i'.val < 255
      · exact inj j (e.trans ((he j' j i').mpr (Or.inl hi')))
      omega
    subst i'
    exact ⟨rfl, (he j j' i).mp e⟩
  · rintro ⟨rfl,hh⟩
    exact (he j j' i).mpr hh

/-- The two witness positions in the four symbols of one side. -/
def witSlot (k : Fin 2) : Fin 4 := ⟨k.val + 2, by omega⟩

lemma sideSymbol_wit (x p : Fin 256 → V) (u : Fin 256 → Fin 2 → V)
    (i : Fin 256) (k : Fin 2) : sideSymbol x p u i (witSlot k) = u i k := by
  have h : k = 0 ∨ k = 1 := by omega
  rcases h with rfl | rfl <;> rfl

/-- Combine within-ring cleanliness, cross-ring disjointness away from
labels, and agreement of the first 255 labels. -/
lemma ringInjective_of_symbols (x p : Fin 2 → Fin 256 → V) (u : Fin 2 → Fin 256 → Fin 2 → V)
    (inside : ∀ j, Function.Injective
      (fun t : Fin 256 × Fin 4 => sideSymbol (x j) (p j) (u j) t.1 t.2))
    (apart : ∀ j j', j ≠ j' → ∀ i r i' r', r' ≠ 1 →
      sideSymbol (x j) (p j) (u j) i r ≠ sideSymbol (x j') (p j') (u j') i' r')
    (share : ∀ i, p 0 i = p 1 i ↔ i.val < 255) : RingInjective x p u := by
  have matchSlots (j j' : Fin 2) (i : Fin 256) (r : Fin 4) (i' : Fin 256) (r' : Fin 4)
      (hr : r' ≠ 1) (e : sideSymbol (x j) (p j) (u j) i r =
        sideSymbol (x j') (p j') (u j') i' r') : j = j' ∧ i = i' ∧ r = r' := by
    by_cases hj : j = j'
    · subst j'
      exact ⟨rfl, Prod.mk.inj (inside j (a₁ := (i,r)) (a₂ := (i',r')) e)⟩
    · exact False.elim (apart j j' hj i r i' r' hr e)
  have hs (k : Fin 2) : witSlot k ≠ 1 := by simp only [ne_eq, Fin.ext_iff, witSlot, Fin.val_one]; omega
  have h0 (k : Fin 2) : (0 : Fin 4) ≠ witSlot k := by simp only [ne_eq, Fin.ext_iff, witSlot, Fin.val_zero]; omega
  constructor
  · intro j i j' i' e
    have hh := matchSlots j j' i 0 i' 0 (by decide) e
    exact ⟨hh.1,hh.2.1⟩
  · apply label_matches p _ share
    intro j i i' e
    exact (Prod.mk.inj (inside j (a₁ := (i,1)) (a₂ := (i',1)) e)).1
  · intro j i k j' i' k' e
    obtain ⟨hj,hi,hk⟩ := matchSlots j j' i (witSlot k) i' (witSlot k') (hs k')
      (by rw [sideSymbol_wit,sideSymbol_wit]; exact e)
    refine ⟨hj,hi,?_⟩
    exact Fin.ext (Nat.add_right_cancel (show k.val + 2 = k'.val + 2 from congrArg Fin.val hk))
  · intro j i j' i' e
    exact (show (1:Fin 4) ≠ 0 by decide) (matchSlots j' j i' 1 i 0 (by decide) e.symm).2.2
  · intro j i j' i' k' e
    exact h0 k' (matchSlots j j' i 0 i' (witSlot k') (hs k')
      (by rw [sideSymbol_wit]; exact e)).2.2
  · intro j i j' i' k' e
    exact hs k' (matchSlots j j' i 1 i' (witSlot k') (hs k')
      (by rw [sideSymbol_wit]; exact e)).2.2.symm

/-- A walk using no repeated symbols across positions is clean. The
cross-disjointness premise comes from separating the two classes of marks.
The label on the second closing side may be a spare point. -/
lemma ringInjective_of_marks (x p : Fin 2 → Fin 256 → V) (u : Fin 2 → Fin 256 → Fin 2 → V)
    {σ : Type*} (w : Fin 256 → σ) (edgeMark stateMark : V → σ → Prop)
    (ec : ∀ i j, i ≠ j → ∀ v, edgeMark v (w i) → ¬ edgeMark v (w j))
    (sc : ∀ i j, i ≠ j → ∀ v, stateMark v (w i) → ¬ stateMark v (w j))
    (cross : ∀ v s t, edgeMark v s → ¬ stateMark v t)
    (hx : ∀ j i, stateMark (x j i) (w i)) (hp : ∀ j i, edgeMark (p j i) (w i))
    (hu : ∀ j i k, edgeMark (u j i k) (w i))
    (xi : ∀ i, Function.Injective (fun j => x j i))
    (ui : ∀ i, Function.Injective (fun t : Fin 2 × Fin 2 => u t.1 i t.2))
    (pu : ∀ i j j' k, p j i ≠ u j' i k)
    (share : ∀ i, p 0 i = p 1 i ↔ i.val < 255) : RingInjective x p u := by
  have detect {i i' : Fin 256} {a b : V} (ha : edgeMark a (w i))
      (hb : edgeMark b (w i')) (e : a = b) : i = i' :=
    Classical.byContradiction fun h => ec i i' h _ ha (e.symm ▸ hb)
  constructor
  · intro j i j' i' e
    have eq : i = i' := Classical.byContradiction fun h => sc i i' h _ (hx j i) (e.symm ▸ hx j' i')
    subst i'
    exact ⟨xi i e,rfl⟩
  · exact label_matches p (fun j _ _ e => detect (hp j _) (hp j _) e) share
  · intro j i k j' i' k' e
    have eq := detect (hu j i k) (hu j' i' k') e
    subst i'
    obtain ⟨hj,hk⟩ := Prod.mk.inj (ui i (a₁ := (j,k)) (a₂ := (j',k')) e)
    exact ⟨hj,rfl,hk⟩
  · intro j i j' i' e
    exact cross _ (w i') (w i) (hp j' i') (e ▸ hx j i)
  · intro j i j' i' k' e
    exact cross _ (w i') (w i) (hu j' i' k') (e ▸ hx j i)
  · intro j i j' i' k' e
    have eq := detect (hp j i) (hu j' i' k') e
    subst i'
    exact pu i j j' k' e

end Long713

end

-- ReversalPolygon
section

/- Uniform estimates for a single decorated cycle. -/

open SimpleGraph Finset Function
open scoped Classical BigOperators
noncomputable section
namespace Long713

variable {V : Type*} {S : RevRows V} {G : SimpleGraph V}

structure RevDecoration (S : RevRows V) (G : SimpleGraph V) where
  wit : V → V → Fin 2 → V
  ne : ∀ x y, S.good x y → x ≠ y
  sep : ∀ x y, S.good x y → wit x y 0 ≠ wit x y 1
  adj : ∀ x y, S.good x y → ∀ k, G.Adj x (wit x y k) ∧ G.Adj y (wit x y k) ∧
    G.Adj (S.M x y) (wit x y k)

variable (D : RevDecoration S G)

abbrev RevSlot := Fin 256 × Fin 4

def revWits (a : Fin 256 → V) (i : Fin 256) : Fin 2 → V := D.wit (a i) (a (i+1))

def revSymb (a : Fin 256 → V) (t : RevSlot) : V :=
  sideSymbol a (revLabel S a) (revWits D a) t.1 t.2

def revSlot (x y : V) (k : Fin 4) : V :=
  ![x, S.M x y, D.wit x y 0, D.wit x y 1] k

lemma revSymb_eq (a : Fin 256 → V) (i : Fin 256) (k : Fin 4) :
    revSymb D a (i,k) = revSlot D (a i) (a (i+1)) k := rfl

def revClean (a : Fin 256 → V) : Prop := revValid S a ∧ Injective (revSymb D a)

lemma revSlot_inj (x y : V) (h : S.good x y) : Injective (revSlot D x y) := by
  have h₁ := D.ne _ _ (S.rev _ _ h)
  have h₂ := (D.adj _ _ h 0).1.ne
  have h₃ := (D.adj _ _ h 1).1.ne
  have h₄ := (D.adj _ _ h 0).2.2.ne
  have h₅ := (D.adj _ _ h 1).2.2.ne
  have h₆ := D.sep _ _ h
  intro r s
  fin_cases r <;> fin_cases s <;>
    simp [revSlot,h₁,h₂,h₃,h₄,h₅,h₆,h₁.symm,h₂.symm,h₃.symm,h₄.symm,h₅.symm,h₆.symm]

lemma revSlot_ne_end (x y : V) (h : S.good x y) (r : Fin 4) : revSlot D x y r ≠ y := by
  have he : S.good y (S.M x y) := by
    rw [S.swap _ _ h]
    exact S.rev _ _ (S.symm _ _ h)
  fin_cases r
  · exact D.ne _ _ h
  · exact (D.ne _ _ he).symm
  · exact (D.adj _ _ h 0).2.1.ne.symm
  · exact (D.adj _ _ h 1).2.1.ne.symm

variable [Fintype V] [DecidableEq V]

/-- Once one endpoint y is fixed, a specified symbol t restricts the
other endpoint to at most the degree of t plus two choices. -/
def revCandidates (S : RevRows V) (G : SimpleGraph V) (y t : V) : Finset V :=
  insert t (insert (S.M y t) (G.neighborFinset t))

lemma revCandidate_left (x y : V) (h : S.good x y) (r : Fin 4) :
    x ∈ revCandidates S G y (revSlot D x y r) := by
  fin_cases r
  · exact mem_insert_self _ _
  · change x ∈ revCandidates S G y (S.M x y)
    rw [revCandidates, S.swap _ _ h, S.inv]
    exact mem_insert_of_mem (mem_insert_self _ _)
  · exact mem_insert_of_mem (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr
      (D.adj _ _ h 0).1.symm))
  · exact mem_insert_of_mem (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr
      (D.adj _ _ h 1).1.symm))

lemma revCandidate_right (x y : V) (h : S.good x y) (r : Fin 4) (hr : r ≠ 0) :
    y ∈ revCandidates S G x (revSlot D x y r) := by
  fin_cases r
  · exact False.elim (hr rfl)
  · change y ∈ revCandidates S G x (S.M x y)
    rw [revCandidates, S.inv]
    exact mem_insert_of_mem (mem_insert_self _ _)
  · exact mem_insert_of_mem (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr
      (D.adj _ _ h 0).2.1.symm))
  · exact mem_insert_of_mem (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr
      (D.adj _ _ h 1).2.1.symm))

def revCrowd (V : Type*) [Fintype V] (d : ℕ) : ℝ :=
  ((d:ℝ) + 2) / Fintype.card V

lemma revCandidate_bound (S : RevRows V) (G : SimpleGraph V) (d : ℕ)
    (hd : ∀ t, G.degree t ≤ d) (y t : V) (p : V → Prop)
    (hp : ∀ x, ¬ p x → x ∈ revCandidates S G y t) :
    (𝔼 x, revFail (p x)) ≤ revCrowd V d := by
  have hc : (revCandidates S G y t).card ≤ d+2 := by
    unfold revCandidates
    have h₁ := card_insert_le t (insert (S.M y t) (G.neighborFinset t))
    have h₂ := card_insert_le (S.M y t) (G.neighborFinset t)
    have h₃ := hd t
    rw [← card_neighborFinset_eq_degree] at h₃
    omega
  have hh : #{x | ¬ p x} ≤ d+2 :=
    (card_le_card (show (univ.filter fun x => ¬p x) ⊆ revCandidates S G y t from
      fun x hx => hp x (mem_filter.mp hx).2)).trans hc
  rw [revMean_count, revCrowd]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)

omit [Fintype V] [DecidableEq V] in
lemma revSymb_update (a : Fin 256 → V) (i j : Fin 256) (r : Fin 4)
    (x : V) (hi : i ≠ j) (hi' : i+1 ≠ j) :
    revSymb D (update a j x) (i,r) = revSymb D a (i,r) := by
  rw [revSymb_eq, update_of_ne hi, update_of_ne hi', revSymb_eq]

variable [Nonempty V]

/-- Charge a collision to a free coordinate of the second side. For a
shared starting point, the new endpoint is free, and the shared point
itself cannot equal any symbol of the preceding side. -/
lemma revPair_collision (d : ℕ) (hd : ∀ t, G.degree t ≤ d) (u v : RevSlot) :
    (𝔼 a, revFail (revValid S a → revSymb D a u = revSymb D a v → u = v)) ≤
      revCrowd V d := by
  have hp : 0 ≤ revCrowd V d := by unfold revCrowd; positivity
  obtain ⟨i,r⟩ := u
  obtain ⟨j,s⟩ := v
  by_cases hij : i = j
  · subst j
    apply expect_le univ_nonempty
    intro a _
    have he : revValid S a → revSymb D a (i,r) = revSymb D a (i,s) → (i,r) = (i,s) := by
      intro h eq
      exact Prod.ext rfl (revSlot_inj D _ _ (h i) eq)
    simpa only [revFail, if_pos he] using hp
  have hnext (k : Fin 256) : k+1 ≠ k := by
    intro he
    have := add_right_inj (a := k) |>.mp (he.trans (add_zero k).symm)
    exact (by decide : (1 : Fin 256) ≠ 0) this
  by_cases h : i+1 = j
  · subst j
    by_cases hs : s = 0
    · subst s
      apply expect_le univ_nonempty
      intro a _
      have he : revValid S a → revSymb D a (i,r) = revSymb D a (i+1,0) →
          (i,r) = (i+1,(0 : Fin 4)) := by
        intro hv eq
        exact False.elim (revSlot_ne_end D _ _ (hv i) r eq)
      simpa only [revFail, if_pos he] using hp
    have hi' : i ≠ i+1+1 := by
      intro he
      have e : i + (0 : Fin 256) = i + (1+1) := by rw [add_zero, ← add_assoc]; exact he
      exact (by decide : (0 : Fin 256) ≠ 1+1) (add_left_cancel e)
    rw [revMean_update (i+1+1)]
    apply expect_le univ_nonempty
    intro a _
    apply revCandidate_bound S G d hd (a (i+1)) (revSymb D a (i,r))
    intro x hx
    simp only [Classical.not_imp] at hx
    obtain ⟨hv,eq,_⟩ := hx
    rw [revSymb_update D a i _ r x hi' (hnext _).symm] at eq
    rw [eq, revSymb_eq]
    have hc := revCandidate_right D _ _ (hv (i+1)) s hs
    rw [update_of_ne (hnext _).symm, update_self] at hc
    rw [update_of_ne (hnext _).symm, update_self]
    exact hc
  · rw [revMean_update j]
    apply expect_le univ_nonempty
    intro a _
    apply revCandidate_bound S G d hd (a (j+1)) (revSymb D a (i,r))
    intro x hx
    simp only [Classical.not_imp] at hx
    obtain ⟨hv,eq,_⟩ := hx
    rw [revSymb_update D a i _ r x hij h] at eq
    rw [eq, revSymb_eq, update_self, update_of_ne (hnext j)]
    have hc := revCandidate_left D _ _ (hv j) s
    rw [update_self, update_of_ne (hnext j)] at hc
    exact hc


omit [DecidableEq V] in
lemma revValid_bound (S : RevRows V) :
    (𝔼 a, revFail (revValid S a)) ≤ 256 * revMissing S := by
  have h (i : Fin 256) : (𝔼 a : Fin 256 → V, revFail (S.good (a i) (a (i+1)))) ≤
      revMissing S := by
    have hi : i ≠ i+1 := by
      intro he
      exact (by decide : (0 : Fin 256) ≠ 1)
        (add_left_cancel ((add_zero i).trans he))
    rw [revMean_pair i (i+1) hi (fun x y => revFail (S.good x y))]
    exact le_rfl
  simpa [revValid] using revMean_forall (p := fun (i : Fin 256) (a : Fin 256 → V) =>
    S.good (a i) (a (i+1))) h

lemma revClean_bound (d : ℕ) (hd : ∀ t, G.degree t ≤ d) :
    (𝔼 a, revFail (revClean D a)) ≤
      256 * revMissing S + 1048576 * revCrowd V d := by
  let p (t : RevSlot × RevSlot) (a : Fin 256 → V) :=
    revValid S a → revSymb D a t.1 = revSymb D a t.2 → t.1 = t.2
  have hc := revMean_forall (p := p) (k := revCrowd V d)
    fun t => revPair_collision D d hd t.1 t.2
  rw [show (Fintype.card (RevSlot × RevSlot) : ℝ) = 1048576 by norm_num [RevSlot]] at hc
  refine (revMean_union (p := revValid S) (q := fun a => ∀ t, p t a)
    (fun a ha hx => ?_)).trans (add_le_add (revValid_bound S) hc)
  exact ⟨ha, fun u v => hx (u,v) ha⟩

/-- All non-label symbols on the other cycle avoid the first cycle. -/
def revApart (a b : Fin 256 → V) : Prop :=
  ∀ t : RevSlot × RevSlot, t.2.2 ≠ 1 → revSymb D a t.1 ≠ revSymb D b t.2

omit [Nonempty V] in
lemma revOther_collision (d : ℕ) (hd : ∀ t, G.degree t ≤ d) (p : RevIndex V)
    (t : V) (j : Fin 256) (s : Fin 4) :
    (𝔼 y, revFail (revValid S (revVertex S p y) → s ≠ 1 →
      t ≠ revSymb D (revVertex S p y) (j,s))) ≤ revCrowd V d := by
  let Q (y : V) := revValid S (revVertex S p y) → s ≠ 1 →
    t ≠ revSymb D (revVertex S p y) (j,s)
  have hc : ∀ y, ¬Q y → revPath S p j y ∈ revCandidates S G t t := by
    intro y hy
    simp only [Q, Classical.not_imp, not_not, ne_eq] at hy
    obtain ⟨hv,hs,he⟩ := hy
    have hc : revVertex S p y j ∈ revCandidates S G t t := by
      fin_cases s
      · exact mem_insert.mpr (Or.inl he.symm)
      · exact False.elim (hs rfl)
      · rw [he]
        exact mem_insert_of_mem (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr
          (D.adj _ _ (hv j) 0).1.symm))
      · rw [he]
        exact mem_insert_of_mem (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr
          (D.adj _ _ (hv j) 1).1.symm))
    exact hc
  change (𝔼 y, revFail (Q y)) ≤ _
  rw [← revMean_perm (revPath S p j).symm (fun y => revFail (Q y))]
  apply revCandidate_bound S G d hd t t
  intro x hx
  simpa using hc ((revPath S p j).symm x) hx

omit [Nonempty V] in
lemma revApart_bound (d : ℕ) (hd : ∀ t, G.degree t ≤ d) (p : RevIndex V) (a : Fin 256 → V) :
    (𝔼 y, revFail (revValid S (revVertex S p y) → revApart D a (revVertex S p y))) ≤
      1048576 * revCrowd V d := by
  let q (t : RevSlot × RevSlot) (y : V) :=
    revValid S (revVertex S p y) → t.2.2 ≠ 1 →
      revSymb D a t.1 ≠ revSymb D (revVertex S p y) t.2
  have hc := revMean_forall (p := q) (k := revCrowd V d)
    fun t => revOther_collision D d hd p (revSymb D a t.1) t.2.1 t.2.2
  rw [show (Fintype.card (RevSlot × RevSlot) : ℝ) = 1048576 by norm_num [RevSlot]] at hc
  exact (revMean_mono (p := fun y => ∀ t, q t y)
    fun _ h hv t => h t hv).trans hc

end Long713
end

end

-- SteinerRows
section

/- The involutive rows obtained from a finite simple graph. -/
open SimpleGraph Finset
open scoped Classical
namespace Long713

noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def steinerRows : RevRows V where
  M := steinerRow G
  good x y := ∃ z, Genuine G x y z
  inv := steinerRow_involutive G
  symm := by
    rintro x y ⟨z,h⟩
    exact ⟨z,h.symm⟩
  swap := by
    rintro x y ⟨z,h⟩
    exact h.row.trans h.symm.row.symm
  rev := by
    rintro x y ⟨z,h⟩
    rw [h.row]
    exact ⟨y,h.rev⟩

lemma steinerRows_good {x y : V} :
    (steinerRows G).good x y ↔ Genuine G x y ((steinerRows G).M x y) := by
  constructor
  · rintro ⟨z,h⟩
    change Genuine G x y (steinerRow G x y)
    rwa [h.row]
  · exact fun h => ⟨_,h⟩

lemma steinerRows_missing :
    revMissing (steinerRows G) = ((holes G).card : ℝ) / (Fintype.card V : ℝ)^2 := by
  unfold revMissing revRowLoss
  rw [revMean₂_card (steinerRows G).good, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have he : (univ.filter (fun p : V × V => ¬ (steinerRows G).good p.1 p.2)) = holes G := by
    ext p
    simp [holes,steinerRows]
  rw [he]

theorem steinerRows_missing_bound (m : ℕ) (hm : 3 < m) :
    revMissing (steinerRows G) ≤
      ((Fintype.card V + 10 * (5 * pairError G + lowOppositeMass G m + mediumMass G m) +
        (ambiguous G).card : ℕ) : ℝ) / (Fintype.card V : ℝ)^2 := by
  rw [steinerRows_missing]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (holes_bound G m hm)) (sq_nonneg _)

end
end Long713

end

-- ReversalGraph
section

/-
# Two polygons force concentration

All estimates use the maximum degree and the number of holes in the
partial Steiner operation. Two independent starts use the same labels.
One may condition on the entire first polygon while bounding the chance
that the second meets it in a cycle point or a witness. The reverse bound
handles collisions with the second closing label.
-/

open SimpleGraph Finset Function
open scoped Classical BigOperators
noncomputable section
namespace Long713

variable {V : Type*} {S : RevRows V} {G : SimpleGraph V} (D : RevDecoration S G)

lemma revPair_equal (hf : H.Free G) (p : RevIndex V) (x y : V)
    (hx : revEncoded S (revClean D) p x) (hy : revEncoded S (revClean D) p y)
    (hxy : revApart D (revVertex S p x) (revVertex S p y))
    (hyx : revApart D (revVertex S p y) (revVertex S p x)) :
    revLabel S (revVertex S p x) 255 = revLabel S (revVertex S p y) 255 := by
  by_contra hne
  let a : Fin 2 → Fin 256 → V := ![revVertex S p x, revVertex S p y]
  let f (j : Fin 2) := revLabel S (a j)
  let u (j : Fin 2) := revWits D (a j)
  have hc (j : Fin 2) : revClean D (a j) := by
    fin_cases j
    · exact hx.1
    · exact hy.1
  have hi : RingInjective a f u := by
    apply ringInjective_of_symbols
    · exact fun j => (hc j).2
    · intro j j' hj i r i' r' hr
      fin_cases j <;> fin_cases j'
      · exact False.elim (hj rfl)
      · exact hxy ((i,r),(i',r')) hr
      · exact hyx ((i,r),(i',r')) hr
      · exact False.elim (hj rfl)
    · intro i
      constructor
      · intro he
        by_contra hh
        have hi : i = 255 := Fin.ext (by change i.val = 255; omega)
        subst i
        exact hne he
      · intro hi
        exact (hx.2 i hi).trans (hy.2 i hi).symm
  exact hf (rings_copy G a f u hi fun j i k => D.adj _ _ ((hc j).1 i) k)

lemma revPair_hit (hf : H.Free G) (p : RevIndex V) (x y : V)
    (hx : revEncoded S (revClean D) p x) (hy : revEncoded S (revClean D) p y)
    (hxy : revApart D (revVertex S p x) (revVertex S p y))
    (hyx : revApart D (revVertex S p y) (revVertex S p x)) :
    revHit S (revPath S p 255) (S.M x (revPath S p 255 x)) y := by
  obtain ⟨_,ex⟩ := revClosing S p x hx.1.1
  obtain ⟨hv,ey⟩ := revClosing S p y hy.1.1
  exact ⟨hv, ey.trans ((revPair_equal D hf p x y hx hy hxy hyx).symm.trans ex.symm)⟩

variable [Fintype V] [DecidableEq V] [Nonempty V]

omit [DecidableEq V] [Nonempty V] in
lemma revTwoStarts_prod (P : Equiv.Perm V) :
    revTwoStarts S P = 𝔼 t : V × V, revFail (revHit S P (S.M t.1 (P t.1)) t.2) := by
  rw [revMean_prod]
  rfl

lemma revTwoStarts_bound (hf : H.Free G) (d : ℕ) (hd : ∀ t, G.degree t ≤ d)
    (p : RevIndex V) :
    revTwoStarts S (revPath S p 255) ≤
      2 * (𝔼 x, revFail (revEncoded S (revClean D) p x)) + 2097152 * revCrowd V d := by
  let ok := revEncoded S (revClean D) p
  let safe (x y : V) := revValid S (revVertex S p y) →
    revApart D (revVertex S p x) (revVertex S p y)
  have alone : (𝔼 t : V × V, revFail (ok t.1 ∧ ok t.2)) ≤ 2 * (𝔼 x, revFail (ok x)) := by
    apply (revMean_union (p := fun t : V × V => ok t.1) (q := fun t => ok t.2)
      (fun _ => And.intro)).trans
    simp only [revMean_prod, Fintype.expect_const, two_mul]
    exact le_rfl
  have side : (𝔼 x, 𝔼 y, revFail (safe x y)) ≤ 1048576 * revCrowd V d :=
    expect_le univ_nonempty fun x _ => revApart_bound D d hd p (revVertex S p x)
  have both : (𝔼 t : V × V, revFail (safe t.1 t.2 ∧ safe t.2 t.1)) ≤
      2097152 * revCrowd V d := by
    apply (revMean_union (p := fun t : V × V => safe t.1 t.2)
      (q := fun t => safe t.2 t.1) (fun _ => And.intro)).trans
    rw [revMean_prod, revMean_prod, expect_comm _ _ (fun x y => revFail (safe y x))]
    linarith only [side]
  rw [revTwoStarts_prod]
  refine (revMean_union (p := fun t : V × V => ok t.1 ∧ ok t.2)
    (q := fun t => safe t.1 t.2 ∧ safe t.2 t.1) (fun t ht hu => ?_)).trans
    (add_le_add alone both)
  exact revPair_hit D hf p _ _ ht.1 ht.2 (hu.1 ht.2.1.1) (hu.2 ht.1.1.1)

omit [DecidableEq V] [Nonempty V] in
lemma revMean_paths :
    revConcentration S (revInternal S) = 𝔼 p, revTwoStarts S (revPath S p 255) := by
  unfold revConcentration
  rw [revMean_prod]
  apply expect_congr rfl
  intro w _
  rw [revMean_prod]
  apply expect_congr rfl
  intro c _
  apply expect_congr rfl
  intro b _
  rw [revPath_end]

include D in
theorem revDecoration_bound (hf : H.Free G) (d : ℕ) (hd : ∀ t, G.degree t ≤ d) :
    revConcentration S (revInternal S) ≤
      512 * revMissing S + 4194304 * revCrowd V d := by
  have hc := (revPath_transfer S (revClean D) (fun _ ha => ha.1)).trans
    (revClean_bound D d hd)
  rw [revMean_paths]
  apply (expect_le_expect (s := univ) (fun p _ => revTwoStarts_bound D hf d hd p)).trans
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
  linarith only [hc]

section Graph
variable {X : Type} [Fintype X] [DecidableEq X] (F : SimpleGraph X)

lemma revWitness_exists (x y : X) :
    ∃ w : Fin 2 → X, (steinerRows F).good x y →
      w 0 ≠ w 1 ∧ ∀ k, F.Adj x (w k) ∧ F.Adj y (w k) ∧
        F.Adj ((steinerRows F).M x y) (w k) := by
  by_cases h : (steinerRows F).good x y
  · have hg := (steinerRows_good F).mp h
    obtain ⟨u,v,ho⟩ := hg.allowed.first.exists_opposite
    refine ⟨![u,v], fun _ => ⟨ho.uv, ?_⟩⟩
    intro k
    have he : (![u,v] : Fin 2 → X) k ∈ common F x y := by
      fin_cases k
      · exact ho.left
      · exact ho.right
    obtain ⟨hx,hy⟩ := mem_common.mp he
    exact ⟨hx,hy,hg.sees hx hy⟩
  · exact ⟨fun _ => x, fun e => False.elim (h e)⟩

def revSteinerDecoration : RevDecoration (steinerRows F) F := by
  choose w hw using revWitness_exists F
  exact ⟨w, fun _ _ h => ((steinerRows_good F).mp h).xy,
    fun x y h => (hw x y h).1, fun x y h => (hw x y h).2⟩

/-- Explicit finite concentration estimate from freeness of the one graph. -/
theorem revConcentration_bound [Nonempty X] (hf : H.Free F)
    (d : ℕ) (hd : ∀ t, F.degree t ≤ d) :
    revConcentration (steinerRows F) (revInternal (steinerRows F)) ≤
      512 * revMissing (steinerRows F) + 4194304 * revCrowd X d :=
  revDecoration_bound (revSteinerDecoration F) hf d hd

end Graph
end Long713
end

end

-- Coset
section

/-
# Recovering a near coset from a ternary operation

Quantitative version of Wang and Zhao, Lemma 5.1, and the reflection
argument in Proposition 5.2. Here k is the reciprocal error scale.
All inequalities below involve only natural numbers.
-/

namespace Long713
open Finset
open scoped Classical

section
variable {A : Type*} [DecidableEq A]

private def cosetLoss (X Y : Finset A) (f : A → A) : ℕ :=
  (X.filter fun x => f x ∉ Y).card

private lemma cosetLoss_comp (X Y Z : Finset A) (f g : A → A)
    (hf : Function.Injective f) :
    cosetLoss X Z (fun x => g (f x)) ≤ cosetLoss X Y f + cosetLoss Y Z g := by
  let W := X.filter fun x => g (f x) ∉ Z
  have h₁ : (W.filter fun x => f x ∈ Y).card ≤ cosetLoss Y Z g := by
    apply card_le_card_of_injOn f _ hf.injOn
    intro x hx
    obtain ⟨hw, hy⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hy, (mem_filter.mp hw).2⟩
  have h₂ : (W.filter fun x => f x ∉ Y).card ≤ cosetLoss X Y f :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have h₃ := card_filter_add_card_filter_not (s := W) (fun x => f x ∈ Y)
  change W.card ≤ _
  omega

private lemma cosetLoss_id (X Y : Finset A) :
    cosetLoss X Y id = (X \ Y).card := by
  rw [sdiff_eq_filter]
  rfl

variable [AddCommGroup A]

private lemma cosetLoss_rows (B : Finset A) (g : A) :
    ((B ×ˢ B).filter fun p => g - p.1 - p.2 ∉ B).card =
      ∑ a ∈ B, cosetLoss B B (fun x => g - a - x) := by
  simp only [cosetLoss, card_filter, sum_product]

/-- Discard the rows with more than |B|/k exceptions. -/
private lemma coset_good_rows (B : Finset A) (g : A) (k : ℕ) (hB : B.Nonempty)
    (hbad : k^2 * ((B ×ˢ B).filter fun p => g - p.1 - p.2 ∉ B).card ≤ B.card^2) :
    ∃ T : Finset A, T ⊆ B ∧ k * (B \ T).card ≤ B.card ∧
      ∀ a ∈ T, k * cosetLoss B B (fun x => g - a - x) ≤ B.card := by
  let r := fun a => cosetLoss B B (fun x => g - a - x)
  let T := B.filter fun a => k * r a ≤ B.card
  refine ⟨T, filter_subset _ _, ?_, fun _ ha => (mem_filter.mp ha).2⟩
  have hs : (B \ T).card * B.card ≤ k * ∑ a ∈ B, r a := by
    calc
      _ = ∑ _a ∈ B \ T, B.card := by simp
      _ ≤ ∑ a ∈ B \ T, k * r a := by
        apply sum_le_sum
        intro a ha
        obtain ⟨hb, ht⟩ := mem_sdiff.mp ha
        exact le_of_not_ge fun he => ht (mem_filter.mpr ⟨hb, he⟩)
      _ ≤ ∑ a ∈ B, k * r a := sum_le_sum_of_subset sdiff_subset
      _ = _ := (mul_sum _ _ _).symm
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hB)
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left k hs).trans
  rw [cosetLoss_rows, pow_two, pow_two, mul_assoc] at hbad
  exact hbad

/-- The product of two good reflections is an almost invariant translation. -/
private lemma coset_difference_loss (B T : Finset A) (g : A) (k : ℕ)
    (good : ∀ a ∈ T, k * cosetLoss B B (fun x => g - a - x) ≤ B.card)
    {a b : A} (ha : a ∈ T) (hb : b ∈ T) :
    k * cosetLoss B B (fun x => x + (a - b)) ≤ 2 * B.card := by
  have h := cosetLoss_comp B B B (fun x => g - a - x) (fun x => g - b - x)
    sub_right_injective
  rw [show (fun x => g - b - (g - a - x)) = fun x => x + (a - b) by
    funext x; abel] at h
  apply (Nat.mul_le_mul_left k h).trans
  rw [mul_add, two_mul]
  exact Nat.add_le_add (good _ ha) (good _ hb)

/-- An almost invariant translation of B represents a difference of good rows. -/
private lemma coset_shift_difference (B T : Finset A) (k : ℕ)
    (hB : B.Nonempty) (hk : 7 ≤ k) (hT : T ⊆ B)
    (loss : k * (B \ T).card ≤ B.card) (j : A)
    (hj : k * cosetLoss B B (fun x => x + j) ≤ 4 * B.card) :
    ∃ a ∈ T, ∃ b ∈ T, j = a - b := by
  have h := cosetLoss_comp B B T (fun x => x + j) id (add_left_injective _)
  rw [cosetLoss_id] at h
  have hh := Nat.mul_le_mul_left k h
  rw [mul_add] at hh
  by_contra! hn
  have ht : T.card ≤ cosetLoss B T (fun x => id (x + j)) := by
    apply card_le_card
    intro x hx
    refine mem_filter.mpr ⟨hT hx, fun hy => ?_⟩
    exact hn (x + j) hy x hx (by abel)
  have he := congrArg (fun m : ℕ => k * m) (card_sdiff_add_card_eq_card hT)
  simp only [mul_add] at he
  have := Nat.mul_le_mul_left k ht
  have := Nat.mul_le_mul_right B.card hk
  have := card_pos.mpr hB
  omega

/-- The set of differences of good rows is closed under addition. -/
private lemma coset_differences (B T : Finset A) (g : A) (k : ℕ)
    (hB : B.Nonempty) (hk : 7 ≤ k) (hT : T ⊆ B)
    (loss : k * (B \ T).card ≤ B.card)
    (good : ∀ a ∈ T, k * cosetLoss B B (fun x => g - a - x) ≤ B.card)
    {a₀ : A} (h₀ : a₀ ∈ T) :
    ∃ (J : AddSubgroup A) (U : Finset A), (∀ j, j ∈ U ↔ j ∈ J) ∧
      Nat.card J = U.card ∧ (∀ a ∈ T, a - a₀ ∈ U) ∧
      ∀ j ∈ U, k * cosetLoss B B (fun x => x + j) ≤ 2 * B.card := by
  let U := (T ×ˢ T).image fun p => p.1 - p.2
  have mem (j : A) : j ∈ U ↔ ∃ a ∈ T, ∃ b ∈ T, j = a - b := by
    constructor
    · intro h
      obtain ⟨⟨a,b⟩, ht, he⟩ := mem_image.mp h
      exact ⟨a, (mem_product.mp ht).1, b, (mem_product.mp ht).2, he.symm⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, rfl⟩
  have small (i : A) (hi : i ∈ U) :
      k * cosetLoss B B (fun x => x + i) ≤ 2 * B.card := by
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem i).mp hi
    exact coset_difference_loss B T g k good ha hb
  have closed (i j : A) (hi : i ∈ U) (hj : j ∈ U) : i+j ∈ U := by
    apply (mem _).mpr
    apply coset_shift_difference B T k hB hk hT loss
    have h := cosetLoss_comp B B B (fun x => x + i) (fun x => x + j)
      (add_left_injective i)
    simp only [add_assoc] at h
    apply (Nat.mul_le_mul_left k h).trans
    rw [mul_add]
    have := small i hi
    have := small j hj
    omega
  let J : AddSubgroup A :=
    { carrier := ↑U
      zero_mem' := (mem 0).mpr ⟨a₀,h₀,a₀,h₀,(sub_self a₀).symm⟩
      add_mem' := fun {i j} hi hj => closed i j hi hj
      neg_mem' := by
        intro i hi
        obtain ⟨a, ha, b, hb, rfl⟩ := (mem i).mp hi
        exact (mem _).mpr ⟨b,hb,a,ha,by abel⟩ }
  exact ⟨J, U, fun _ => Iff.rfl, Nat.card_eq_finsetCard U,
    fun a ha => (mem _).mpr ⟨a,ha,a₀,h₀,rfl⟩, small⟩

/-- Count pairs (x+j,x) in B × B. Each pair determines its shift j. -/
private lemma coset_shifts_upper (B U : Finset A) (k : ℕ) (hB : B.Nonempty)
    (small : ∀ j ∈ U, k * cosetLoss B B (fun x => x + j) ≤ 2 * B.card) :
    (k-2) * U.card ≤ k * B.card := by
  let P := (U ×ˢ B).filter fun p => p.2 + p.1 ∈ B
  have hP : P.card ≤ (B ×ˢ B).card := by
    apply card_le_card_of_injOn (fun p => (p.2 + p.1, p.2))
    · intro p hp
      obtain ⟨h, hh⟩ := mem_filter.mp hp
      exact mem_product.mpr ⟨hh, (mem_product.mp h).2⟩
    · rintro ⟨a,x⟩ _ ⟨b,y⟩ _ he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      change x = y at h₂
      subst y
      exact Prod.ext (add_left_cancel h₁) rfl
  have hq : P.card = ∑ j ∈ U, (B.filter fun x => x + j ∈ B).card := by
    simp only [P, card_filter, sum_product]
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hB)
  calc
    _ = ∑ _j ∈ U, (k-2) * B.card := by rw [sum_const, smul_eq_mul]; ring
    _ ≤ ∑ j ∈ U, k * (B.filter fun x => x + j ∈ B).card := by
      apply sum_le_sum
      intro j hj
      have h := small j hj
      simp only [cosetLoss] at h
      have he := congrArg (fun m => k * m)
        (card_filter_add_card_filter_not (s := B) (fun x => x + j ∈ B))
      simp only [mul_add] at he
      rw [Nat.sub_mul]
      omega
    _ = k * P.card := by rw [← mul_sum, hq]
    _ ≤ k * (B ×ˢ B).card := Nat.mul_le_mul_left _ hP
    _ = _ := by rw [card_product, mul_assoc]

omit [AddCommGroup A] in
private lemma coset_sdiff_bound (B C : Finset A) (k : ℕ) (hk : 7 ≤ k)
    (out : k * (B \ C).card ≤ B.card) (upper : (k-2) * C.card ≤ k * B.card) :
    k * ((B \ C).card + (C \ B).card) ≤ 5 * B.card := by
  have he (n : ℕ) : (k-2) * n + 2*n = k*n := by
    rw [← add_mul, Nat.sub_add_cancel (show 2 ≤ k by omega)]
  have hu : 2 * C.card ≤ 3 * B.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k-2 by omega)
    calc
      _ = 2 * ((k-2) * C.card) := by ring
      _ ≤ 2 * (k * B.card) := Nat.mul_le_mul_left 2 upper
      _ ≤ 3 * ((k-2) * B.card) := by
        have := Nat.mul_le_mul_right B.card hk
        have := he B.card
        omega
      _ = _ := by ring
  have hbc : (B \ C).card + C.card = (C \ B).card + B.card := by
    rw [card_sdiff_add_card, card_sdiff_add_card, union_comm]
  have h := congrArg (fun n => k * n) hbc
  simp only [mul_add] at h
  have := he C.card
  rw [mul_add]
  omega

/-- Wang–Zhao Lemma 5.1 with error parameter 1/k², written without division.
The finite set C is the coset a + J. -/
theorem coset_approximation (B : Finset A) (g : A) (k : ℕ)
    (hB : B.Nonempty) (hk : 7 ≤ k)
    (hbad : k^2 * ((B ×ˢ B).filter fun p => g - p.1 - p.2 ∉ B).card ≤ B.card^2) :
    ∃ (J : AddSubgroup A) (a : A) (C : Finset A), (∀ x, x ∈ C ↔ x - a ∈ J) ∧
      C.card = Nat.card J ∧
      (k-1) * B.card ≤ k * Nat.card J ∧ (k-2) * Nat.card J ≤ k * B.card ∧
      k * (B \ C).card ≤ B.card ∧
      k * ((B \ C).card + (C \ B).card) ≤ 5 * B.card := by
  obtain ⟨T,hT,loss,good⟩ := coset_good_rows B g k hB hbad
  have nonempty : T.Nonempty := by
    rw [← card_pos]
    by_contra! hn
    have he := card_sdiff_add_card_eq_card hT
    rw [show T.card = 0 by omega, add_zero] at he
    rw [he] at loss
    have := Nat.mul_le_mul_right B.card hk
    have := card_pos.mpr hB
    omega
  obtain ⟨a, ha⟩ := nonempty
  obtain ⟨J,U,hU,hJ,sub,small⟩ := coset_differences B T g k hB hk hT loss good ha
  let C := U.image (fun x => x + a)
  have card : C.card = Nat.card J := (card_image_of_injective U
    (add_left_injective a)).trans hJ.symm
  have mem (x : A) : x ∈ C ↔ x - a ∈ J := by
    rw [← hU]
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      simpa using hj
    · intro hx
      exact mem_image.mpr ⟨x-a,hx,sub_add_cancel x a⟩
  have out : k * (B \ C).card ≤ B.card := by
    apply le_trans _ loss
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro x hx
    obtain ⟨hb,hc⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hb, fun ht => hc ((mem x).mpr ((hU _).mp (sub _ ht)))⟩
  have upper : (k-2) * C.card ≤ k * B.card := by
    rw [card,hJ]
    exact coset_shifts_upper B U k hB small
  have lower : (k-1) * B.card ≤ k * C.card := by
    have hs : B.card ≤ (B \ C).card + C.card := by
      rw [card_sdiff_add_card]
      exact card_le_card subset_union_left
    have hh := Nat.mul_le_mul_left k hs
    rw [mul_add] at hh
    rw [Nat.sub_mul, one_mul]
    omega
  exact ⟨J,a,C,mem,card,card ▸ lower,card ▸ upper,out,coset_sdiff_bound B C k hk out upper⟩

/-- For y in the coset, x ↦ 2y − x sends it into itself injectively. -/
private lemma coset_reflection_row (B C : Finset A) (J : AddSubgroup A) (a y : A)
    (mem : ∀ x, x ∈ C ↔ x - a ∈ J) (hy : y ∈ C) :
    cosetLoss B B (fun x => (2 : ℕ) • y - x) ≤ (B \ C).card + (C \ B).card := by
  let f := fun x => (2 : ℕ) • y - x
  have hm : cosetLoss C B f ≤ (C \ B).card := by
    apply card_le_card_of_injOn f _ sub_right_injective.injOn
    intro x hx
    obtain ⟨hc, hb⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨(mem _).mpr ?_, hb⟩
    have uy := (mem y).mp hy
    have ux := (mem x).mp hc
    change (2 : ℕ) • y - x - a ∈ J
    rw [two_nsmul, show y + y - x - a = ((y-a)+(y-a))-(x-a) by abel]
    exact J.sub_mem (J.add_mem uy uy) ux
  have h := cosetLoss_comp B C B id f Function.injective_id
  rw [cosetLoss_id] at h
  exact h.trans (Nat.add_le_add_left hm _)

/-- The resulting bound for the number of ordered pairs whose reflection
does not lie in B, as used in Wang–Zhao Proposition 5.2. -/
theorem coset_reflections (B C : Finset A) (J : AddSubgroup A) (a : A) (k : ℕ)
    (mem : ∀ x, x ∈ C ↔ x - a ∈ J)
    (out : k * (B \ C).card ≤ B.card)
    (close : k * ((B \ C).card + (C \ B).card) ≤ 5 * B.card) :
    k * ((B ×ˢ B).filter fun p => (2 : ℕ) • p.2 - p.1 ∉ B).card ≤ 6 * B.card^2 := by
  let r := fun y => cosetLoss B B (fun x => (2 : ℕ) • y - x)
  have rows : ((B ×ˢ B).filter fun p => (2 : ℕ) • p.2 - p.1 ∉ B).card =
      ∑ y ∈ B, r y := by
    simp only [r, cosetLoss, card_filter, sum_product_right]
  rw [rows,mul_sum]
  calc
    _ ≤ ∑ y ∈ B, (5 * B.card + if y ∉ C then k * B.card else 0) := by
      apply sum_le_sum
      intro y _
      by_cases hy : y ∈ C
      · rw [if_neg (not_not.mpr hy), add_zero]
        exact (Nat.mul_le_mul_left _ (coset_reflection_row B C J a y mem hy)).trans close
      · rw [if_pos hy]
        have h : r y ≤ B.card := card_filter_le _ _
        exact (Nat.mul_le_mul_left k h).trans (Nat.le_add_left _ _)
    _ = 5 * B.card^2 + (k * (B \ C).card) * B.card := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul,
        smul_eq_mul, sdiff_eq_filter]
      ring
    _ ≤ 5 * B.card^2 + B.card * B.card := Nat.add_le_add_left
      (Nat.mul_le_mul_right B.card out) _
    _ = _ := by ring

/-- A subgroup of the right size and few failed reflections follow from
a dense ternary law in B. This form requires no chosen coset in its conclusion. -/
theorem coset_recovery (B : Finset A) (g : A) (k : ℕ) (hB : B.Nonempty) (hk : 7 ≤ k)
    (hbad : k^2 * ((B ×ˢ B).filter fun p => g - p.1 - p.2 ∉ B).card ≤ B.card^2) :
    ∃ J : AddSubgroup A, (k-1) * B.card ≤ k * Nat.card J ∧
      (k-2) * Nat.card J ≤ k * B.card ∧
      k * ((B ×ˢ B).filter fun p => (2 : ℕ) • p.2 - p.1 ∉ B).card ≤ 6 * B.card^2 := by
  obtain ⟨J,a,C,mem,_,low,high,out,close⟩ := coset_approximation B g k hB hk hbad
  exact ⟨J, low, high, coset_reflections B C J a k mem out close⟩

end
end Long713

end

-- Flags
section

/- Finite estimates for the last incidence count. -/
namespace Long713
open Finset
open scoped Classical
variable {A V : Type} [AddCommGroup A] [Fintype A] [Fintype V]

noncomputable def missSum (B : Finset A) (g : A) : ℕ :=
  ((B ×ˢ B).filter fun p => g - p.1 - p.2 ∉ B).card

noncomputable def missedReflection (B : Finset A) : Finset (A × A) :=
  (B ×ˢ B).filter fun p => (2 : ℕ) • p.2 - p.1 ∉ B

def sqDeviation (B : Finset A) : ℕ :=
  (B.card ^ 2 - 3 * Fintype.card A) + (3 * Fintype.card A - B.card ^ 2)

def typicalSet (B : Finset A) (g : A) : Prop :=
  (11 * Fintype.card A ≤ 4 * B.card ^ 2) ∧
  (4 * B.card ^ 2 ≤ 13 * Fintype.card A) ∧
  1000000 * missSum B g ≤ B.card ^ 2

def exactTriple (B : V → Finset A) (g x y : A) : Prop :=
  ∀ t : A, (∀ w, x ∈ B w → y ∈ B w → t ∈ B w) →
      t = x ∨ t = y ∨ t = g - x - y

noncomputable def failures (B : V → Finset A) (g : A) :=
  (univ : Finset (A × A)).filter fun p => ¬ exactTriple B g p.1 p.2

lemma exception_cover (B : V → Finset A) (g : A) :
    univ.filter (OrderException g) ⊆
    failures B g ∪ univ.biUnion (fun w => missedReflection (B w)) := by
  intro p hp
  obtain ⟨_,h2,h3⟩ := mem_filter.mp hp
  by_cases he : exactTriple B g p.1 p.2
  · apply mem_union_right
    by_contra h
    have hcov : ∀ w, p.1 ∈ B w → p.2 ∈ B w → (2:ℕ) • p.2 - p.1 ∈ B w := by
      intro w hx hy
      by_contra ht
      exact h <| mem_biUnion.mpr ⟨w, mem_univ _, mem_filter.mpr
        ⟨mem_product.mpr ⟨hx, hy⟩,ht⟩⟩
    rcases he _ hcov with hr|hr|hr
    · apply h2
      rw [smul_sub, sub_eq_iff_eq_add.mp hr, two_nsmul, sub_self]
    · apply h2
      have hs := sub_eq_iff_eq_add.mp hr
      rw [two_nsmul] at hs
      rw [add_left_cancel hs, sub_self, smul_zero]
    · apply h3
      have hs := sub_eq_iff_eq_add.mp hr
      calc
        (3:ℕ) • p.2 = (2:ℕ) • p.2 + p.2 := by rw [show 3 = 2 + 1 from rfl, add_smul, one_smul]
        _ = g := by rw [hs]; abel
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩)

lemma orderException_count (B : V → Finset A) (g : A) :
    Nat.card {xy : A × A // OrderException g xy} ≤
        (failures B g).card + ∑ w, (missedReflection (B w)).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact (card_le_card (exception_cover B g)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

lemma notTypical_bound (B : Finset A) (g : A) (h : ¬typicalSet B g) :
    3 * Fintype.card A + B.card ^ 2 ≤
       26 * sqDeviation B + 2000000 * missSum B g := by
  unfold typicalSet at h
  unfold sqDeviation
  omega

lemma some_typical (B : V → Finset A) (g : A)
    (hs : Fintype.card A ≤ 2 * Fintype.card V)
    (he : 1000 * (∑ w, sqDeviation (B w)) ≤ Fintype.card A ^ 2)
    (hm : 100000000 * (∑ w, missSum (B w) g) ≤ Fintype.card A ^ 2) :
    ∃ w, typicalSet (B w) g := by
  by_contra! h
  have hx := Finset.sum_le_sum (s := univ) (fun w _ => notTypical_bound (B w) g (h w))
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at hx
  have ha := Nat.mul_le_mul_left (Fintype.card A) hs
  rw [← sq, mul_left_comm, mul_comm (Fintype.card A)] at ha
  have hpos := pow_pos (Fintype.card_pos (α := A)) 2
  rw [mul_left_comm (Fintype.card V)] at hx
  omega

lemma coset_ratio {B : Finset A} {g : A} (ht : typicalSet B g)
    (J : AddSubgroup A)
    (lo : 999 * B.card ≤ 1000 * Nat.card J)
    (hi : 998 * Nat.card J ≤ 1000 * B.card) :
    5 * Nat.card A < 2 * Nat.card J ^ 2 ∧ 2 * Nat.card J ^ 2 < 7 * Nat.card A := by
  have hl := Nat.pow_le_pow_left lo 2
  have hh := Nat.pow_le_pow_left hi 2
  simp only [mul_pow] at hl hh
  obtain ⟨ha,hb,_⟩ := ht
  have := Fintype.card_pos (α := A)
  rw [Nat.card_eq_fintype_card (α := A)]
  omega

end Long713

end

-- Lift
section

/- Transport a reversible partial operation to a family of labeled neighborhoods. -/
namespace Long713
open Finset SimpleGraph
open scoped Classical
variable {A V : Type} [AddCommGroup A] [Fintype A] [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) (U : Finset V) (φ : V → A) (g : A)

noncomputable def labelN (w : V) : Finset A :=
  (U ∩ G.neighborFinset w).image φ

def coherent (x y : V) : Prop :=
  x ∈ U ∧ y ∈ U ∧ ∃ z ∈ U, Genuine G x y z ∧ φ z = g - φ x - φ y

noncomputable def defects :=
  (univ : Finset (V × V)).filter fun p => ¬ coherent G U φ g p.1 p.2

noncomputable def excessMass :=
  ∑ p : V × V, ((common G p.1 p.2).card - 3)

omit [AddCommGroup A] [Fintype A] in
lemma mem_labelN {w : V} {t : A} : t ∈ labelN G U φ w ↔ ∃ x ∈ U, G.Adj x w ∧ φ x = t := by
  simp only [labelN, mem_image,mem_inter, mem_neighborFinset, SimpleGraph.adj_comm (u := w),
    and_assoc]

omit [AddCommGroup A] [Fintype A] in
lemma labelN_iff (hi : Set.InjOn φ (U : Set V)) {w x : V} (hx : x ∈ U) :
    φ x ∈ labelN G U φ w ↔ G.Adj x w := by
  rw [mem_labelN]
  constructor
  · rintro ⟨x',hx',hw,hp⟩
    exact (hi hx' hx hp) ▸ hw
  · exact fun h => ⟨x,hx,h,rfl⟩

omit [Fintype A] in
lemma coherent.exactTriple (hi : Set.InjOn φ (U : Set V))
    {x y : V} (hc : coherent G U φ g x y) :
    Long713.exactTriple (labelN G U φ) g (φ x) (φ y) := by
  obtain ⟨hx,hy,z,_,hz,he⟩ := hc
  intro t ht
  obtain ⟨u,v,ho⟩ := hz.allowed.first.exists_opposite
  have hu := mem_common.mp ho.left
  obtain ⟨a,ha,_,eq⟩ := (mem_labelN _ _ _).mp
    (ht u ((labelN_iff G U φ hi hx).mpr hu.1) ((labelN_iff G U φ hi hy).mpr hu.2))
  subst t
  have hh : ∀ w, G.Adj x w → G.Adj y w → G.Adj a w := fun w h₁ h₂ =>
    (labelN_iff G U φ hi ha).mp (ht w ((labelN_iff G U φ hi hx).mpr h₁)
      ((labelN_iff G U φ hi hy).mpr h₂))
  rcases hz.closure hh with rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr he)

lemma failures_le (hi : Set.InjOn φ (U : Set V)) :
    (failures (labelN G U φ) g).card + (Fintype.card V)^2 ≤
      (Fintype.card A)^2 + (defects G U φ g).card := by
  let D := defects G U φ g
  let S := (univ : Finset (V × V)) \ D
  let f := fun p : V × V => (φ p.1, φ p.2)
  have hc : ∀ p ∈ S, coherent G U φ g p.1 p.2 := by
    intro p hp
    by_contra h
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hin : Set.InjOn f S := by
    intro p hp q hq e
    have p' := hc p hp
    have q' := hc q hq
    exact Prod.ext (hi p'.1 q'.1 (congrArg Prod.fst e)) (hi p'.2.1 q'.2.1 (congrArg Prod.snd e))
  have hdis : Disjoint (failures (labelN G U φ) g) (S.image f) := by
    apply Finset.disjoint_left.mpr
    intro p hp hs
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hs
    exact (mem_filter.mp hp).2 (coherent.exactTriple G U φ g hi (hc q hq))
  have hk := card_le_univ ((failures (labelN G U φ) g) ∪ S.image f)
  rw [card_union_of_disjoint hdis, card_image_of_injOn hin, Fintype.card_prod, ← sq] at hk
  have he : S.card + (defects G U φ g).card = Fintype.card V ^ 2 := by
    simpa only [card_univ, Fintype.card_prod, sq] using
      card_sdiff_add_card_eq_card (subset_univ D)
  omega

omit [Fintype A] in
lemma missSum_le (w : V) :
    missSum (labelN G U φ w) g ≤
       ((defects G U φ g).filter fun p => w ∈ common G p.1 p.2).card := by
  let F := (defects G U φ g).filter fun p => w ∈ common G p.1 p.2
  let f := fun p : V × V => (φ p.1, φ p.2)
  unfold missSum
  refine le_trans (b := (F.image f).card) (card_le_card ?_) card_image_le
  rintro ⟨s,t⟩ hp
  obtain ⟨hm,hbad⟩ := mem_filter.mp hp
  obtain ⟨hs,ht⟩ := mem_product.mp hm
  obtain ⟨x,hx,hxw,xe⟩ := (mem_labelN _ _ _).mp hs
  obtain ⟨y,hy,hyw,ye⟩ := (mem_labelN _ _ _).mp ht
  change φ x = s at xe
  change φ y = t at ye
  subst s t
  refine mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,
    mem_common.mpr ⟨hxw,hyw⟩⟩,rfl⟩
  rintro ⟨_,_,z,hz,hxyz,he⟩
  exact hbad ((mem_labelN G U φ).mpr ⟨z,hz,hxyz.sees hxw hyw,he⟩)

omit [Fintype A] in
lemma sum_missSum_le :
    ∑ w, missSum (labelN G U φ w) g ≤ 3 * (defects G U φ g).card + excessMass G := by
  let F := defects G U φ g
  calc
    _ ≤ ∑ w, (F.filter fun p => w ∈ common G p.1 p.2).card := by
      exact sum_le_sum fun w _ => missSum_le G U φ g w
    _ = ∑ p ∈ F, (common G p.1 p.2).card := by
      simp only [card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun p _ => by simp only [← card_filter, filter_mem_eq_inter, univ_inter]
    _ ≤ ∑ p ∈ F, (3 + ((common G p.1 p.2).card - 3)) := by
      exact sum_le_sum fun _ _ => by omega
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
      exact Nat.add_le_add_left (sum_le_sum_of_subset (subset_univ F)) _

end Long713

end

-- Certificate
section

/- A finite form of the neighborhood argument, with constants. -/
namespace Long713
open Finset SimpleGraph
open scoped Classical
variable {A V : Type} [AddCommGroup A] [Fintype A] [Fintype V]

lemma typical_coset {B : Finset A} {g : A} (ht : typicalSet B g) :
    ∃ J : AddSubgroup A,
      (5 * Nat.card A < 2 * Nat.card J ^ 2 ∧ 2 * Nat.card J ^ 2 < 7 * Nat.card A) ∧
      1000 * (missedReflection B).card ≤ 6 * B.card^2 := by
  have hn : B.Nonempty := by
    apply card_pos.mp
    have h := ht.1
    have hp := Fintype.card_pos (α := A)
    by_contra! he
    rw [show B.card = 0 by omega] at h
    omega
  obtain ⟨J,h₁,h₂,h₃⟩ := coset_recovery B g 1000 hn (by decide) ht.2.2
  exact ⟨J,coset_ratio ht J h₁ h₂,h₃⟩

lemma missed_bound (B : Finset A) (g : A) :
    1000 * (missedReflection B).card ≤
      18 * Fintype.card A + 26000 * sqDeviation B + 2000000000 * missSum B g := by
  by_cases ht : typicalSet B g
  · obtain ⟨J,_,hr⟩ := typical_coset ht
    unfold sqDeviation
    omega
  · have ht' := notTypical_bound B g ht
    have hm : (missedReflection B).card ≤ B.card^2 := by
      unfold missedReflection
      exact (card_filter_le _ _).trans (by rw [card_product, sq])
    omega

theorem certificate_of_blocks (B : V → Finset A) (g : A)
    (ha : Fintype.card A ≤ 2 * Fintype.card V) (hv : Fintype.card V ≤ 2 * Fintype.card A)
    (he : 1000 * (∑ w, sqDeviation (B w)) ≤ Fintype.card A ^ 2)
    (hm : 100000000 * (∑ w, missSum (B w) g) ≤ Fintype.card A ^ 2)
    (hf : 100 * (failures B g).card ≤ Fintype.card A ^ 2) :
    GroupCertificate (Fintype.card V) := by
  obtain ⟨w,hw⟩ := some_typical B g ha he hm
  obtain ⟨J,⟨hl,hu⟩,_⟩ := typical_coset hw
  refine ⟨A,inferInstance,inferInstance,J,g,?_,?_,hl,hu,?_⟩
  · exact (Nat.card_eq_fintype_card (α := A)).symm ▸ ha
  · simpa only [Nat.card_eq_fintype_card] using hv
  have ho := orderException_count B g
  have hr := sum_le_sum (s := univ) fun w _ => missed_bound (B w) g
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at hr
  rw [mul_left_comm (Fintype.card V)] at hr
  have hv' := Nat.mul_le_mul_right (Fintype.card A) hv
  rw [mul_assoc, ← sq] at hv'
  have hp := pow_pos (Fintype.card_pos (α := A)) 2
  rw [Nat.card_eq_fintype_card (α := A)]
  omega

/-- It suffices to recover coherent labels on the trimmed graph.
The missing diagonal codegrees are accounted for in the excess mass. -/
theorem certificate_of_coherence [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (φ : V → A) (g : A) (hi : Set.InjOn φ (U : Set V))
    (ha : Fintype.card A ≤ 2 * Fintype.card V) (hv : Fintype.card V ≤ 2 * Fintype.card A)
    (hsize : 1000 * Fintype.card A ≤ 1001 * Fintype.card V)
    (he : 1000 * (∑ w, sqDeviation (labelN G U φ w)) ≤ Fintype.card A ^ 2)
    (hm : 10000000000 * excessMass G ≤ Fintype.card V ^ 2)
    (hf : 10000000000 * (defects G U φ g).card ≤ Fintype.card V ^ 2) :
    GroupCertificate (Fintype.card V) := by
  have hv' := Nat.pow_le_pow_left hv 2
  rw [mul_pow] at hv'
  apply certificate_of_blocks (labelN G U φ) g ha hv he
  · have h := sum_missSum_le G U φ g
    omega
  · have h := failures_le G U φ g hi
    have h' := Nat.pow_le_pow_left hsize 2
    rw [mul_pow, mul_pow] at h'
    omega

end Long713

end

-- Tail
section

/- Explicit error budget from the group model to the order obstruction. -/
namespace Long713
open Finset SimpleGraph
open scoped Classical

lemma recovered_order_bounds {a n s : ℕ}
    (hs : 0 < s) (hsmall : 10^23 * s ≤ n)
    (hlo : n ≤ a + s) (hhi : (n - 8*s)*a ≤ n^2) :
    10^20 * Nat.dist a n ≤ n ∧ 1000 * a ≤ 1001 * n ∧ a ≤ 2*n ∧ n ≤ 2*a := by
  have hn : 0 < n := by omega
  have h1 : 10^20 * a ≤ (10^20+1)*n := by
    apply le_of_mul_le_mul_left _ (show 0 < n - 8*s by omega)
    rw [mul_left_comm, mul_left_comm (n-8*s), ← mul_assoc (10^20+1)]
    have ha : 10^20*n ≤ (10^20+1)*(n-8*s) := by omega
    calc
      _ ≤ 10^20 * n^2 := Nat.mul_le_mul_left _ hhi
      _ = 10^20 * n * n := by rw [sq, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right n ha
  unfold Nat.dist
  omega

lemma recovered_defect_bound {n s : ℕ} (h : 10^23*s ≤ n) :
    10000000000 * (18*s*n) ≤ n^2 := by
  rw [← mul_assoc, sq]
  exact Nat.mul_le_mul_right n (by omega)

variable {V : Type} [Fintype V] [DecidableEq V] {A : Type} [AddCommGroup A] [Fintype A]

theorem label_model_certificate (G : SimpleGraph V) (U : Finset V) (φ : V → A) (g : A)
    (s : ℕ) (hs : 0 < s) (hsmall : 10^23 * s ≤ Fintype.card V)
    (hi : Set.InjOn φ (U : Set V))
    (hU : #{x | x ∉ U} ≤ s)
    (hA : (Fintype.card V - 8*s)*Fintype.card A ≤ Fintype.card V ^ 2)
    (hbad : (∑ x, #{y | ¬coherent G U φ g x y}) ≤ 18 * s * Fintype.card V)
    (hE : 10^20 * excessMass G ≤ Fintype.card V ^ 2)
    (hvar : 10^20 * Nat.dist (Fintype.card A) (Fintype.card V) ≤ Fintype.card V →
      10^20 * (Fintype.card V - U.card) ≤ Fintype.card V →
      1000 * (∑ w, sqDeviation (labelN G U φ w)) ≤ Fintype.card A ^ 2) :
    GroupCertificate (Fintype.card V) := by
  have hcard := card_image_of_injOn hi
  have hx := card_le_univ (U.image φ)
  rw [hcard] at hx
  have he : #{x | x ∉ U} = Fintype.card V - U.card := by
    rw [← sdiff_eq_filter, card_sdiff_of_subset (subset_univ _), card_univ]
  rw [he] at hU
  obtain ⟨h₀,h₁,h₂,h₃⟩ := recovered_order_bounds hs hsmall (by omega) hA
  apply certificate_of_coherence G U φ g hi h₂ h₃ h₁ (hvar h₀ (by omega)) (by omega)
  have hq : (defects G U φ g).card = ∑ x, #{y | ¬coherent G U φ g x y} := by
    unfold defects
    simp only [card_filter, Fintype.sum_prod_type]
  rw [hq]
  exact (Nat.mul_le_mul_left _ hbad).trans (recovered_defect_bound hsmall)

omit [DecidableEq V] in
lemma recovery_input_budget {S : RevRows V} {W : Type} [Fintype W] {T : W → Equiv.Perm V}
    (hn : 10^23 ≤ Fintype.card V)
    (he : 10^75 * (revConcentration S T + revMissing S) ≤ 1) :
    5 * revConcentration S T + 11 * revMissing S ≤
      (((Fintype.card V / 10^23 : ℕ) : ℝ) / Fintype.card V)^3 := by
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card V by omega)
  have h₁ : 1 / (2 * 10^23 : ℝ) ≤
      ((Fintype.card V / 10^23 : ℕ) : ℝ) / Fintype.card V := by
    rw [div_le_div_iff₀ (by positivity) hpos, one_mul, mul_comm]
    exact_mod_cast (show Fintype.card V ≤ 2 * 10^23 * (Fintype.card V / 10^23) by omega)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h₁ 3)
  linarith only [revConcentration_nn S T,revMissing_nn S,he]

end Long713

end

-- Variance
section

/-
# Concentration of labelled neighborhood sizes

Everything is expressed in natural numbers. Comparing n times a row size to
the sum of all row sizes lets us estimate the absolute error of its square
without introducing a square root.
-/

namespace Long713
open Finset SimpleGraph
open scoped Classical

variable {A V : Type} [Fintype V]

section
variable [DecidableEq V] (G : SimpleGraph V) (U : Finset V) (φ : V → A)

/-- Each ordered pair of neighbors of w contributes one to the sum of
codegrees. This count includes the diagonal. -/
lemma degree_sq_eq_codegrees :
    (∑ v, G.degree v ^ 2) = ∑ p : V × V, (common G p.1 p.2).card := by
  let R := fun (w : V) (p : V × V) => G.Adj p.1 w ∧ G.Adj p.2 w
  have row (w : V) : univ.bipartiteAbove R w = G.neighborFinset w ×ˢ G.neighborFinset w := by
    ext p
    simp only [mem_bipartiteAbove,mem_product,mem_univ,true_and,mem_neighborFinset,R,
      SimpleGraph.adj_comm G w]
  have col (p : V × V) : univ.bipartiteBelow R p = common G p.1 p.2 := by
    ext w
    simp [R]
  simpa only [row,col,card_product,card_neighborFinset_eq_degree,pow_two] using
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R (s := univ) (t := univ))

lemma degree_sq_le_excess :
    (∑ v, G.degree v ^ 2) ≤ 3 * Fintype.card V ^ 2 + excessMass G := by
  rw [degree_sq_eq_codegrees]
  calc
    _ ≤ ∑ p : V × V, (3 + ((common G p.1 p.2).card - 3)) := by
      exact sum_le_sum fun _ _ => by omega
    _ = _ := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_prod,
        ← pow_two, mul_comm]
      rfl

/-- The total number of retained labels is exactly the degree mass on U. -/
lemma labelN_sum_eq (hi : Set.InjOn φ (U : Set V)) :
    (∑ w, (labelN G U φ w).card) = ∑ v ∈ U, G.degree v := by
  let R := fun (w v : V) => G.Adj w v
  have row (w : V) : (labelN G U φ w).card = (U.bipartiteAbove R w).card := by
    have inj : Set.InjOn φ ↑(U ∩ G.neighborFinset w) :=
      hi.mono (Finset.coe_subset.mpr inter_subset_left)
    unfold labelN
    rw [card_image_of_injOn inj]
    congr 1
    ext x
    simp [R]
  have col (x : V) : univ.bipartiteBelow R x = G.neighborFinset x := by
    ext w
    simp [R,SimpleGraph.adj_comm G w]
  simp_rw [row]
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R]
  simp_rw [col,card_neighborFinset_eq_degree]

lemma labelN_sq_le_degree_sq :
    (∑ w, (labelN G U φ w).card ^ 2) ≤ ∑ v, G.degree v ^ 2 := by
  apply sum_le_sum
  intro w _
  apply Nat.pow_le_pow_left
  calc
    _ ≤ (U ∩ G.neighborFinset w).card := card_image_le
    _ ≤ (G.neighborFinset w).card := card_le_card inter_subset_right
    _ = _ := card_neighborFinset_eq_degree _ _

end

/-- If we discard at most one part in 10²⁰ of the vertices, the squared
sum of retained degrees is within 9 parts in 10¹⁰ of 3n³. -/
private lemma variance_mass_lower (n D X R S m : ℕ)
    (hD : R + X = D) (hsize : 10^20 * m ≤ n)
    (hm : 10^20 * S ≤ (3 * 10^20 + 1) * n^2)
    (hd : (3 * 10^20 - 1) * n^3 ≤ 10^20 * D^2)
    (hcs : D^2 ≤ n * S) (hcs' : R^2 ≤ m * S) :
    29999999991 * n^3 ≤ 10000000000 * X^2 := by
  have hS : S ≤ 4 * n^2 := by omega
  have hnS : n * S ≤ 4 * n^3 := by
    calc
      _ ≤ n * (4 * n^2) := Nat.mul_le_mul_left _ hS
      _ = _ := by ring
  have hD2 := hcs.trans hnS
  have hR : 100000000000000000000 * R^2 ≤ 4 * n^3 := by
    calc
      _ ≤ 10^20 * (m * S) := Nat.mul_le_mul_left _ hcs'
      _ = (10^20 * m) * S := (mul_assoc _ _ _).symm
      _ ≤ n * S := Nat.mul_le_mul_right _ hsize
      _ ≤ _ := hnS
  have he : 10000000000 * D^2 ≤
      10000000000 * X^2 + D^2 + 100000000000000000000 * R^2 := by
    rw [← hD]
    linarith only [two_mul_le_add_sq (R+X) (10000000000 * R), Nat.zero_le (R^2)]
  omega

/-- Apply twice the product bound to the scalings 99999 and 100001.
The two choices account for the two signs of the difference of squares. -/
private lemma variance_weight (x y : ℕ) :
    200000 * Nat.dist (x^2) (y^2) + 19999999998 * (x*y) ≤ 10000000001 * (x^2 + y^2) := by
  have h₁ := two_mul_le_add_sq (99999 * x) (100001 * y)
  have h₂ := two_mul_le_add_sq (100001 * x) (99999 * y)
  rw [show 2 * (99999 * x) * (100001 * y) = 19999999998 * (x*y) by ring,
    mul_pow, mul_pow] at h₁
  rw [show 2 * (100001 * x) * (99999 * y) = 19999999998 * (x*y) by ring,
    mul_pow, mul_pow] at h₂
  unfold Nat.dist
  omega

/-- Compare n times each retained degree with their total X, then sum. -/
private lemma variance_scaled (b : V → ℕ) (a n X : ℕ) (hn : Fintype.card V = n)
    (hX : (∑ v, b v) = X) :
    200000 * (n^2 * ∑ v, Nat.dist ((b v)^2) (3*a)) + 19999999998 * (n * X^2) ≤
      10000000001 * (n^2 * (∑ v, b v ^ 2) + n * X^2) +
      n * (200000 * Nat.dist (X^2) (n^2 * (3*a))) := by
  have row (v : V) :
      200000 * (n^2 * Nat.dist ((b v)^2) (3*a)) + 19999999998 * (n * (b v * X)) ≤
        10000000001 * (n^2 * (b v)^2 + X^2) +
        200000 * Nat.dist (X^2) (n^2 * (3*a)) := by
    have h := variance_weight (n*b v) X
    rw [mul_pow,mul_assoc n] at h
    rw [← Nat.dist_mul_left]
    have := Nat.dist.triangle_inequality (n^2 * (b v)^2) (X^2) (n^2 * (3*a))
    omega
  have h := sum_le_sum (s := univ) (fun v _ => row v)
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, smul_eq_mul,
    card_univ, hn, hX] at h
  rw [mul_left_comm n 200000]
  simpa only [pow_two] using h

private lemma variance_finish (n a X S P : ℕ) (hp : 0 < n)
    (ha : 10^20 * Nat.dist a n ≤ n)
    (lower : 29999999991 * n^3 ≤ 10000000000 * X^2)
    (upper : 10^20 * (n * S) ≤ (3 * 10^20 + 1) * n^3)
    (cs : X^2 ≤ n * S)
    (weight : 200000 * (n^2 * P) + 19999999998 * (n * X^2) ≤
      10000000001 * (n^2 * S + n * X^2) + n * (200000 * Nat.dist (X^2) (n^2 * (3*a)))) :
    1000 * P ≤ a^2 := by
  have hd : 10^20 * Nat.dist (n^2 * (3*a)) (3 * n^3) ≤ 3 * n^3 := by
    calc
      _ = 3 * n^2 * (10^20 * Nat.dist a n) := by
        rw [show n^2 * (3*a) = 3*n^2*a by ring, show 3*n^3 = 3*n^2*n by ring,
          Nat.dist_mul_left]
        ring
      _ ≤ 3 * n^2 * n := Nat.mul_le_mul_left _ ha
      _ = _ := by ring
  have scalar : 10000000001 * (n * S + X^2) + 200000 * Nat.dist (X^2) (n^2 * (3*a)) ≤
      19999999998 * X^2 + 30 * n^3 := by
    unfold Nat.dist at hd ⊢
    omega
  have hp' : 200000 * P ≤ 30 * n^2 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hp 2)
    linarith only [Nat.mul_le_mul_left n scalar, weight]
  have hn : n ≤ 2 * a := by unfold Nat.dist at ha; omega
  have hsq := Nat.pow_le_pow_left hn 2
  rw [mul_pow] at hsq
  omega

/-- Under the near-extremal degree lower bound and small excess mass, an
injection on almost all vertices produces concentrated neighborhood sizes. -/
theorem label_variance [AddCommGroup A] [Fintype A] [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) (φ : V → A) (hi : Set.InjOn φ (U : Set V))
    (ha : 10^20 * Nat.dist (Fintype.card A) (Fintype.card V) ≤ Fintype.card V)
    (hu : 10^20 * (Fintype.card V - U.card) ≤ Fintype.card V)
    (hm : 10^20 * excessMass G ≤ Fintype.card V ^ 2)
    (hd : (3 * 10^20 - 1) * Fintype.card V ^ 3 ≤ 10^20 * (∑ v, G.degree v)^2) :
    1000 * (∑ w, sqDeviation (labelN G U φ w)) ≤ Fintype.card A ^ 2 := by
  let n := Fintype.card V
  let b := fun w => (labelN G U φ w).card
  let D := ∑ v, G.degree v
  let S := ∑ v, G.degree v ^ 2
  let R := ∑ v ∈ univ \ U, G.degree v
  let X := ∑ v, b v
  have hp : 0 < n := by
    have := Fintype.card_pos (α := A)
    unfold n
    unfold Nat.dist at ha
    omega
  have hS : 10^20 * S ≤ (3 * 10^20 + 1) * n^2 := by
    have h : S ≤ 3 * n^2 + excessMass G := degree_sq_le_excess G
    change 10^20 * excessMass G ≤ n^2 at hm
    omega
  have hcs : D^2 ≤ n * S := by
    simpa only [card_univ, Nat.cast_id] using
      (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v : V => G.degree v))
  have hcs' : R^2 ≤ (n - U.card) * S := by
    have h := sq_sum_le_card_mul_sum_sq (s := univ \ U) (f := fun v : V => G.degree v)
    rw [Nat.cast_id, card_sdiff_of_subset (subset_univ U), card_univ] at h
    exact h.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _)))
  have hD : R + X = D := by
    have hx : X = ∑ v ∈ U, G.degree v := labelN_sum_eq G U φ hi
    rw [hx]
    exact sum_sdiff (subset_univ U)
  have lower := variance_mass_lower n D X R S (n - U.card) hD hu hS hd hcs hcs'
  have upper : 10^20 * (n * ∑ v, b v ^ 2) ≤ (3 * 10^20 + 1) * n^3 := by
    calc
      _ = n * (10^20 * ∑ v, b v ^ 2) := by ring
      _ ≤ n * (10^20 * S) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (labelN_sq_le_degree_sq G U φ))
      _ ≤ n * ((3 * 10^20 + 1) * n^2) := Nat.mul_le_mul_left _ hS
      _ = _ := by ring
  have cs : X^2 ≤ n * ∑ v, b v ^ 2 := by
    simpa only [card_univ, Nat.cast_id] using
      (sq_sum_le_card_mul_sum_sq (s := univ) (f := b))
  exact variance_finish n (Fintype.card A) X _ _ hp ha lower upper cs
    (variance_scaled b _ n X rfl rfl)

end Long713

end

-- Recovery
section

/-
A quantitative form of Wang and Zhao, Lemma 4.1. We work with completed
permutation rows on the original set. The partial Steiner application supplies
such rows as products of the involutions obtained by fixing missing entries.
-/
open Finset Equiv
open scoped Classical
noncomputable section
namespace Long713.Recovery
variable {S : Type} [Fintype S]

/-- Count the failures of a test. -/
def bad (P : S → Prop) : ℕ := #{x | ¬ P x}

lemma mono {P Q : S → Prop} (h : ∀ x, P x → Q x) : bad Q ≤ bad P := by
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ x, fun hp => (mem_filter.mp hx).2 (h x hp)⟩

lemma both (P Q : S → Prop) :
    bad (fun x => P x ∧ Q x) ≤ bad P + bad Q := by
  refine le_trans ?_ (card_union_le _ _)
  apply card_le_card
  intro x hx
  simp only [mem_filter, mem_union, mem_univ, true_and] at *
  by_cases h : P x
  · exact Or.inr fun hq => hx ⟨h,hq⟩
  · exact Or.inl h

lemma perm (p : Perm S) (P : S → Prop) : bad (fun x => P (p x)) = bad P := by
  unfold bad
  rw [card_filter, card_filter]
  exact Equiv.sum_comp p (fun x => if ¬P x then (1:ℕ) else 0)

lemma witness {P : S → Prop} (h : bad P < Fintype.card S) : ∃ x, P x := by
  by_contra! h'
  simp [bad,h'] at h

/-- Unnormalized Hamming distance. -/
def d (p q : Perm S) : ℕ := bad fun x => p x = q x

lemma symm (p q : Perm S) : d p q = d q p := by
  unfold d
  simp only [eq_comm]

lemma triangle (p q w : Perm S) : d p w ≤ d p q + d q w :=
  le_trans (mono fun _ h => h.1.trans h.2) (both _ _)

lemma left (a p q : Perm S) : d (a*p) (a*q) = d p q := by
  simp [d,Perm.mul_apply]

lemma right (p q a : Perm S) : d (p*a) (q*a) = d p q :=
  perm a (fun x => p x = q x)

lemma product (p q v w : Perm S) :
    d (p*q) (v*w) ≤ d p v + d q w := by
  simpa only [left,right] using triangle (p*q) (v*q) (v*w)

lemma self (p : Perm S) : d p p = 0 := by simp [d,bad]

/-- Both orders of the associativity test pass, up to r exceptions. -/
def cell (A : S → Perm S) (r : ℕ) (a b : S) : Prop :=
  A a b = A b a ∧ d (A a * A b) (A (A a b)) ≤ r ∧ d (A b * A a) (A (A a b)) ≤ r

/-- Rows passing a uniform test on most inputs. -/
structure Data (S : Type) [Fintype S] where
  A : S → Perm S
  r : ℕ
  U : Finset S
  small : 100*r < Fintype.card S
  miss : bad (fun x => x ∈ U) ≤ r
  row : ∀ a ∈ U, bad (fun b => b ∈ U ∧ A a b ∈ U ∧ cell A r a b) ≤ r

namespace Data
variable (D : Data S)

/-- A good evaluation slot for the permutation p. -/
def slot (k : ℕ) (p : Perm S) (x : S) : Prop :=
  x ∈ D.U ∧ p x ∈ D.U ∧ d (p * D.A x) (D.A (p x)) ≤ k

def valid (k : ℕ) (p : Perm S) : Prop := bad (D.slot k p) ≤ k

lemma widen {p : Perm S} {k l : ℕ} (hp : D.valid k p) (h : k ≤ l) : D.valid l p :=
  (mono (P := D.slot k p) fun _ hs => ⟨hs.1,hs.2.1,hs.2.2.trans h⟩).trans
    (hp.trans h)

lemma unit : D.valid D.r 1 := by
  refine le_trans (mono ?_) D.miss
  intro x hx
  simp [slot,hx,self]

lemma row_valid (a : S) (ha : a ∈ D.U) : D.valid D.r (D.A a) := by
  refine le_trans (mono ?_) (D.row a ha)
  exact fun _ hs => ⟨hs.1,hs.2.1,hs.2.2.2.1⟩

lemma inverse {p : Perm S} {k : ℕ} (hp : D.valid k p) : D.valid k p⁻¹ := by
  unfold valid
  rw [← perm p]
  refine le_trans (mono ?_) hp
  intro x hx
  have hx' : p⁻¹ (p x) = x := p.symm_apply_apply x
  rw [slot,hx']
  refine ⟨hx.2.1,hx.1,?_⟩
  rw [← left p,mul_inv_cancel_left,symm]
  exact hx.2.2

lemma compose {p q : Perm S} {k l : ℕ} (hp : D.valid k p) (hq : D.valid l q) :
    D.valid (k+l) (p*q) := by
  have a := both (fun x => D.slot k p (q x)) (D.slot l q)
  rw [perm] at a
  refine le_trans (mono ?_) (a.trans (Nat.add_le_add hp hq))
  rintro x ⟨u,v⟩
  refine ⟨v.1,u.2.1,?_⟩
  rw [Perm.mul_apply,mul_assoc]
  have b := triangle (p * (q * D.A x)) (p * D.A (q x)) (D.A (p (q x)))
  rw [left] at b
  exact b.trans ((Nat.add_le_add v.2.2 u.2.2).trans (Nat.add_comm _ _).le)

/-- Two good evaluation slots with the same value control distance globally. -/
lemma agree {p q : Perm S} {x : S}
    (hp : D.slot (2*D.r) p x) (hq : D.slot (2*D.r) q x) (h : p x = q x) :
    d p q ≤ 4*D.r := by
  have a := hp.2.2
  rw [h] at a
  have b := triangle (p * D.A x) (D.A (q x)) (q * D.A x)
  rw [right, symm (D.A (q x))] at b
  have c := hq.2.2
  omega

abbrev Word := {p : Perm S // D.valid (2*D.r) p}

lemma shrink (p q : D.Word) (h : d p.val q.val ≤ 90*D.r) : d p.val q.val ≤ 4*D.r := by
  have a := both (D.slot (2*D.r) p.val) (D.slot (2*D.r) q.val)
  have b := both (fun x => D.slot (2*D.r) p.val x ∧ D.slot (2*D.r) q.val x)
    (fun x => p.val x = q.val x)
  have c := p.property
  have e := q.property
  unfold valid at c e
  unfold d at h
  obtain ⟨x,⟨hp,hq⟩,he⟩ := witness (b.trans_lt (by have := D.small; omega))
  exact D.agree hp hq he

def rel : Setoid D.Word where
  r p q := d p.val q.val ≤ 4*D.r
  iseqv := by
    refine ⟨fun p => by simp [self], ?_, ?_⟩
    · intro p q h
      rwa [symm]
    · intro p q w h h'
      apply D.shrink
      have := triangle p.val q.val w.val
      omega

abbrev K := Quotient D.rel

def rep (a : D.K) : Perm S := a.out.val

lemma rep_valid (a : D.K) : D.valid (2*D.r) (D.rep a) := a.out.property

def cls (w : D.Word) : D.K := Quotient.mk D.rel w

lemma rep_cls (w : D.Word) : d (D.rep (D.cls w)) w.val ≤ 4*D.r :=
  @Quotient.exact _ D.rel _ _ (Quotient.out_eq (D.cls w))

lemma eq_of_close {a b : D.K} (h : d (D.rep a) (D.rep b) ≤ 90*D.r) : a = b := by
  have t : D.cls a.out = D.cls b.out := @Quotient.sound _ D.rel _ _ (D.shrink _ _ h)
  simpa only [cls,Quotient.out_eq] using t

def rowWord (a : S) (ha : a ∈ D.U) : D.Word :=
  ⟨D.A a, D.widen (D.row_valid a ha) (by omega)⟩

lemma approx (w : Perm S) (hw : D.valid (2*D.r+2*D.r) w) :
    ∃ c : D.K, d (D.rep c) w ≤ 8*D.r := by
  obtain ⟨x,hx⟩ := witness (lt_of_le_of_lt hw (by have := D.small; omega))
  let t : D.Word := ⟨D.A (w x) * (D.A x)⁻¹, D.widen
    (D.compose (D.row_valid _ hx.2.1) (D.inverse (D.row_valid _ hx.1))) (by omega)⟩
  have c : d t.val w ≤ 2*D.r+2*D.r := by
    rw [symm]
    change d w (D.A (w x) * (D.A x)⁻¹) ≤ _
    rw [← right _ _ (D.A x),mul_assoc,inv_mul_cancel, mul_one]
    exact hx.2.2
  refine ⟨D.cls t, (triangle _ t.val _).trans ?_⟩
  have := D.rep_cls t
  omega

def plus (a b : D.K) : D.K :=
  (D.approx _ (D.compose (D.rep_valid a) (D.rep_valid b))).choose

lemma add_bound (a b : D.K) :
    d (D.rep (D.plus a b)) (D.rep a * D.rep b) ≤ 8*D.r :=
  (D.approx _ (D.compose (D.rep_valid a) (D.rep_valid b))).choose_spec

def zeroK : D.K := D.cls ⟨1, D.widen D.unit (by omega)⟩

lemma zero_bound : d (D.rep D.zeroK) 1 ≤ 4*D.r :=
  D.rep_cls ⟨1, D.widen D.unit (by omega)⟩

def negK (a : D.K) : D.K := D.cls ⟨(D.rep a)⁻¹, D.inverse (D.rep_valid a)⟩

lemma neg_bound (a : D.K) : d (D.rep (D.negK a)) (D.rep a)⁻¹ ≤ 4*D.r :=
  D.rep_cls ⟨(D.rep a)⁻¹, D.inverse (D.rep_valid a)⟩

lemma assoc (a b c : D.K) :
    D.plus (D.plus a b) c = D.plus a (D.plus b c) := by
  apply D.eq_of_close
  have t := triangle (D.rep (D.plus (D.plus a b) c)) (D.rep (D.plus a b) * D.rep c)
    (D.rep a * D.rep b * D.rep c)
  rw [right, mul_assoc] at t
  have u := triangle (D.rep (D.plus a (D.plus b c))) (D.rep a * D.rep (D.plus b c))
    (D.rep a * (D.rep b * D.rep c))
  rw [left] at u
  have h₁ := D.add_bound (D.plus a b) c
  have h₂ := D.add_bound a b
  have h₃ := D.add_bound a (D.plus b c)
  have h₄ := D.add_bound b c
  refine (triangle _ (D.rep a * (D.rep b * D.rep c)) _).trans ?_
  rw [symm (D.rep a * (D.rep b * D.rep c))]
  omega

lemma zero_left (a : D.K) : D.plus D.zeroK a = a := by
  apply D.eq_of_close
  have h := D.add_bound D.zeroK a
  have h' := D.zero_bound
  rw [← right _ _ (D.rep a), one_mul] at h'
  refine (triangle _ (D.rep D.zeroK * D.rep a) _).trans ?_
  omega

lemma neg_left (a : D.K) : D.plus (D.negK a) a = D.zeroK := by
  apply D.eq_of_close
  have h := D.add_bound (D.negK a) a
  have h' := D.neg_bound a
  rw [← right _ _ (D.rep a),inv_mul_cancel] at h'
  have t := triangle (D.rep (D.plus (D.negK a) a)) (D.rep (D.negK a) * D.rep a) 1
  have z := D.zero_bound
  refine (triangle _ 1 _).trans ?_
  rw [symm 1]
  omega

/-- Transfer approximate commutation from two rows to their quotient. -/
lemma commute_aux {p q : Perm S} {x : S} {m : ℕ} (hq : D.slot (2*D.r) q x)
    (hx : d (p * D.A x) (D.A x * p) ≤ m)
    (hy : d (p * D.A (q x)) (D.A (q x) * p) ≤ m) :
    d (p*q) (q*p) ≤ 4*D.r+2*m := by
  have h := hq.2.2
  let a := D.A x
  let b := D.A (q x)
  have c₁ := triangle (p * (q * a)) (p * b) (b * p)
  rw [left] at c₁
  have c₂ := triangle (q * (p * a)) (q * (a * p)) (b * p)
  rw [left, ← mul_assoc q a p, right] at c₂
  rw [← right _ _ a, mul_assoc, mul_assoc]
  refine (triangle _ (b*p) _).trans ?_
  rw [symm (b*p)]
  unfold a b at *
  omega

lemma commute_cell {a b : S} (hc : cell D.A D.r a b) :
    d (D.A a * D.A b) (D.A b * D.A a) ≤ 2*D.r := by
  refine (triangle _ (D.A (D.A a b)) _).trans ?_
  rw [symm (D.A (D.A a b))]
  have := hc.2.1
  have := hc.2.2
  omega

lemma commute_row (a : S) (ha : a ∈ D.U) (q : D.K) :
    d (D.A a * D.rep q) (D.rep q * D.A a) ≤ 8*D.r := by
  let P := fun b => b ∈ D.U ∧ D.A a b ∈ D.U ∧ cell D.A D.r a b
  have h : bad P ≤ D.r := D.row a ha
  have t := both P (fun x => P (D.rep q x))
  rw [perm] at t
  have u := both (D.slot (2*D.r) (D.rep q)) (fun x => P x ∧ P (D.rep q x))
  have v := D.rep_valid q
  unfold valid at v
  obtain ⟨x,hx,h₁,h₂⟩ := witness (u.trans_lt (by have := D.small; omega))
  exact (D.commute_aux hx (D.commute_cell h₁.2.2) (D.commute_cell h₂.2.2)).trans (by omega)

lemma comm (a b : D.K) : D.plus a b = D.plus b a := by
  apply D.eq_of_close
  obtain ⟨x,hx⟩ := witness (lt_of_le_of_lt (D.rep_valid b) (by have := D.small; omega))
  have ca := D.commute_row _ hx.1 a
  have cb := D.commute_row _ hx.2.1 a
  rw [symm] at ca cb
  have h := D.commute_aux hx ca cb
  have u := D.add_bound a b
  have v := D.add_bound b a
  have t := triangle (D.rep (D.plus a b)) (D.rep a * D.rep b) (D.rep b * D.rep a)
  refine (triangle _ (D.rep b * D.rep a) _).trans ?_
  rw [symm (D.rep b * D.rep a)]
  omega

/-- For sufficiently small error the approximate product gives an exact abelian group. -/
abbrev group : AddCommGroup D.K := by
  letI : Zero D.K := ⟨D.zeroK⟩
  letI : Add D.K := ⟨D.plus⟩
  letI : Neg D.K := ⟨D.negK⟩
  exact {
    add := D.plus
    add_assoc := D.assoc
    add_comm := D.comm
    zero := D.zeroK
    zero_add := D.zero_left
    add_zero := fun a => (D.comm _ _).trans (D.zero_left a)
    neg := D.negK
    neg_add_cancel := D.neg_left
    nsmul := nsmulRec
    zsmul := zsmulRec }

def φ (a : S) : D.K := if ha : a ∈ D.U then D.cls (D.rowWord a ha) else D.zeroK

lemma φ_bound {a : S} (ha : a ∈ D.U) : d (D.rep (D.φ a)) (D.A a) ≤ 4*D.r := by
  rw [φ,dif_pos ha]
  exact D.rep_cls (D.rowWord a ha)

lemma injective : Set.InjOn D.φ (↑D.U : Set S) := by
  intro a ha b hb he
  have t : d (D.A a) (D.A b) ≤ 8*D.r := by
    have h₁ := D.φ_bound ha
    have h₂ := D.φ_bound hb
    rw [he,symm] at h₁
    refine (triangle _ (D.rep (D.φ b)) _).trans ?_
    omega
  let P := fun a x => x ∈ D.U ∧ D.A a x ∈ D.U ∧ cell D.A D.r a x
  have h : bad (fun x => P a x ∧ P b x) ≤ D.r + D.r :=
    (both _ _).trans (Nat.add_le_add (D.row a ha) (D.row b hb))
  obtain ⟨x,⟨u,v⟩,hx⟩ := witness ((both _ _).trans_lt
    ((Nat.add_le_add h t).trans_lt (by have := D.small; omega)))
  exact (D.A x).injective (u.2.2.1.symm.trans (hx.trans v.2.2.1))

lemma preserves {a b : S} (ha : a ∈ D.U) (hb : b ∈ D.U)
    (ho : D.A a b ∈ D.U) (h : cell D.A D.r a b) :
    D.φ (D.A a b) = D.plus (D.φ a) (D.φ b) := by
  symm
  apply D.eq_of_close
  have h₁ := D.add_bound (D.φ a) (D.φ b)
  have h₂ := (product _ _ _ _).trans (Nat.add_le_add (D.φ_bound ha) (D.φ_bound hb))
  have h₃ := h.2.1
  have h₄ := D.φ_bound ho
  rw [symm] at h₄
  have t := (triangle _ _ _).trans (Nat.add_le_add h₃ h₄)
  have u := (triangle _ _ _).trans (Nat.add_le_add h₂ t)
  exact ((triangle _ _ _).trans (Nat.add_le_add h₁ u)).trans (by omega)

lemma order [Fintype D.K] :
    (Fintype.card S - 2*D.r) * Fintype.card D.K ≤ Fintype.card S ^ 2 := by
  let T := fun a : D.K => {x : S // D.slot (2*D.r) (D.rep a) x}
  let f (v : (a : D.K) × T a) : S × S := (v.2.val,D.rep v.1 v.2.val)
  have hf : Function.Injective f := by
    rintro ⟨a,⟨x,hx⟩⟩ ⟨b,⟨y,hy⟩⟩ he
    change (x,D.rep a x) = (y,D.rep b y) at he
    obtain ⟨rfl,hxy⟩ := Prod.mk.inj he
    have hab : a = b := D.eq_of_close ((D.agree hx hy hxy).trans (by omega))
    subst b
    rfl
  have c := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sigma,Fintype.card_prod,← pow_two] at c
  refine le_trans ?_ c
  rw [show (Fintype.card S - 2*D.r) * Fintype.card D.K =
      ∑ _a : D.K, (Fintype.card S - 2*D.r) by simp [mul_comm]]
  apply sum_le_sum
  intro a _
  dsimp [T]
  rw [Fintype.card_subtype]
  have h := D.rep_valid a
  unfold valid bad at h
  have t := card_filter_add_card_filter_not (s := univ) (D.slot (2*D.r) (D.rep a))
  rw [card_univ] at t
  exact Nat.sub_le_iff_le_add.mpr (t.ge.trans (Nat.add_le_add_left h _))

end Data

/-- Elementary counting estimate for a threshold on an integer-valued error. -/
lemma markov (E : S → ℕ) (s : ℕ) :
    bad (fun x => E x ≤ s) * s ≤ ∑ x, E x := by
  unfold bad
  rw [card_filter, sum_mul]
  apply sum_le_sum
  intro x _
  split <;> simp_all; omega

/-- Full row tests, using the arbitrary values of the completed operation
at missing cells. -/
def test (A : S → Perm S) (a b x : S) : Prop :=
  A a b = A b a ∧ A (A a b) x = A a (A b x)

lemma cell_of_tests (A : S → Perm S) {s : ℕ} (hs : s < Fintype.card S)
    {a b : S} (h₁ : bad (test A a b) ≤ s) (h₂ : bad (test A b a) ≤ s) :
    cell A s a b := by
  obtain ⟨x,hx⟩ := witness (h₁.trans_lt hs)
  have e := hx.1
  refine ⟨e, (mono ?_).trans h₁, (mono ?_).trans h₂⟩
  · exact fun _ h => h.2.symm
  · intro y h
    rw [e]
    exact h.2.symm

lemma few_pair_errors (A : S → Perm S) {s : ℕ} (hs : 0 < s)
    (hsmall : s < Fintype.card S)
    (htest : (∑ a, ∑ b, bad (test A a b)) ≤ s^3) :
    (∑ a, bad (cell A s a)) ≤ 2*s*s := by
  let E := fun a b => bad (test A a b)
  have hp (a : S) :
      bad (cell A s a) * s ≤ (∑ b, E a b) + (∑ b, E b a) := by
    have h := (both (fun b => E a b ≤ s) (fun b => E b a ≤ s))
    have t : bad (cell A s a) ≤ bad (fun b => E a b ≤ s ∧ E b a ≤ s) :=
      mono fun b hb => cell_of_tests A hsmall hb.1 hb.2
    refine (Nat.mul_le_mul_right s (t.trans h)).trans ?_
    rw [add_mul]
    exact Nat.add_le_add (markov (E a) s) (markov (fun b => E b a) s)
  have ht := sum_le_sum (s := univ) fun a _ => hp a
  rw [← sum_mul,sum_add_distrib,sum_comm (f := fun a b => E b a)] at ht
  apply Nat.le_of_mul_le_mul_right _ hs
  refine ht.trans ?_
  change (∑ a, ∑ b, E a b) ≤ s^3 at htest
  rw [show 2*s*s*s = s^3+s^3 by ring]
  exact Nat.add_le_add htest htest

def retained (A : S → Perm S) (s : ℕ) : Finset S :=
  {a | bad (cell A s a) ≤ 2*s}

lemma few_missing (A : S → Perm S) {s : ℕ} (hs : 0 < s)
    (hp : (∑ a, bad (cell A s a)) ≤ 2*s*s) :
    bad (fun x => x ∈ retained A s) ≤ s := by
  simp only [retained,mem_filter,mem_univ,true_and]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*s by omega)
  rw [mul_comm s]
  exact (markov _ _).trans hp

lemma retained_row (A : S → Perm S) {s : ℕ} {U : Finset S}
    (hU : U = retained A s) (hm : bad (fun x => x ∈ U) ≤ s)
    (a : S) (ha : a ∈ U) :
    bad (fun b => b ∈ U ∧ A a b ∈ U ∧ cell A (4*s) a b) ≤ 4*s := by
  have h₁ := both (fun b => A a b ∈ U) (cell A s a)
  rw [perm] at h₁
  have h₂ := both (fun b => b ∈ U) (fun b => A a b ∈ U ∧ cell A s a b)
  have t : bad (cell A s a) ≤ 2*s := (mem_filter.mp (hU ▸ ha : a ∈ retained A s)).2
  have hm' : bad (Membership.mem U) ≤ s := hm
  refine (mono ?_).trans (h₂.trans (by omega))
  rintro b ⟨hb,ho,he,hg,hg'⟩
  exact ⟨hb,ho,he,by omega,by omega⟩

lemma Data.additive_failures (D : Data S) :
    (∑ a, bad (fun b => a ∈ D.U ∧ b ∈ D.U ∧ D.A a b ∈ D.U ∧
      D.φ (D.A a b) = D.plus (D.φ a) (D.φ b))) ≤
        (D.r + bad (fun x => x ∈ D.U)) * Fintype.card S := by
  calc
    _ ≤ ∑ a, (D.r + (if ¬a ∈ D.U then (1:ℕ) else 0) * Fintype.card S) := by
      apply sum_le_sum
      intro a _
      by_cases ha : a ∈ D.U
      · rw [if_neg (not_not.mpr ha),zero_mul,add_zero]
        refine (mono ?_).trans (D.row a ha)
        rintro b ⟨hb,ho,hc⟩
        exact ⟨ha,hb,ho,D.preserves ha hb ho hc⟩
      · simp [ha,bad]
    _ = _ := by
      rw [sum_add_distrib,← sum_mul, sum_const, card_univ,smul_eq_mul,
        add_mul, mul_comm (Fintype.card S)]
      unfold bad
      rw [card_filter]
      congr 2
      apply sum_congr rfl
      intro i _
      by_cases he : i ∈ D.U <;> simp [he]

/-- Quantitative recovery of an abelian group. If at most s³ ordered triples
fail the symmetry and associativity tests, at most s labels need be discarded
and at most 5sn ordered pairs fail the additive law on the remaining labels. -/
theorem recover (A : S → Perm S) {s : ℕ} (hs : 0 < s)
    (hsmall : 400*s < Fintype.card S)
    (htest : (∑ a, ∑ b, bad (test A a b)) ≤ s^3) :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : Fintype K) (φ : S → K) (U : Finset S),
      Set.InjOn φ (↑U : Set S) ∧ bad (fun x => x ∈ U) ≤ s ∧
      (Fintype.card S - 8*s) * Fintype.card K ≤ Fintype.card S ^ 2 ∧
      (∑ a, bad (fun b => a ∈ U ∧ b ∈ U ∧ A a b ∈ U ∧
        φ (A a b) = φ a + φ b)) ≤ 5*s*Fintype.card S := by
  have hm := few_missing A hs (few_pair_errors A hs (by omega) htest)
  let D : Data S := {
    A := A, r := 4*s, U := retained A s
    small := by omega
    miss := hm.trans (by omega)
    row := retained_row A rfl hm }
  let : Fintype D.K := Fintype.ofFinite _
  refine ⟨D.K,D.group,inferInstance,D.φ,D.U,D.injective,hm,?_,?_⟩
  · rw [show 8*s = 2*D.r by dsimp [D]; omega]
    exact D.order
  · exact D.additive_failures.trans (Nat.mul_le_mul_right _ (show
      4*s + bad (fun x => x ∈ retained A s) ≤ 5*s by omega))

end Long713.Recovery

end
end

-- RecoverySteiner
section

/-
A finite version of Wang and Zhao, Lemma 4.2. The additive law of the
twisted rows implies an affine law on the original reversible triples.
-/
open Finset Equiv
open scoped Classical
noncomputable section
namespace Long713
namespace Recovery
variable {V : Type} [Fintype V]

lemma bad_card (P : V → Prop) [DecidablePred fun x => ¬P x] :
    bad P = #{x | ¬ P x} := by
  unfold bad
  congr 1
  ext x
  simp

lemma transpose_bad (P : V → V → Prop) :
    (∑ a, bad (fun b => P b a)) = ∑ a, bad (P a) := by
  unfold bad
  simp only [card_filter]
  rw [sum_comm]

lemma choose_anchor {P : V → V → Prop} {m : ℕ} (h : (∑ a, bad (P a)) ≤ m * Fintype.card V)
    (hpos : 0 < Fintype.card V) : ∃ a, bad (P a) ≤ m := by
  by_contra! he
  have t := sum_lt_sum_of_nonempty (s := (univ : Finset V))
    (card_pos.mp (by rwa [card_univ])) (fun a _ => he a)
  rw [sum_const,card_univ, smul_eq_mul, mul_comm] at t
  exact t.not_ge h

variable {K : Type} [AddCommGroup K]

/-- Successful additive test for the rows twisted at h. -/
def additive (S : RevRows V) (h : V) (φ : V → K) (U : Finset V) (a b : V) : Prop :=
  a ∈ U ∧ b ∈ U ∧ S.M h (S.M a b) ∈ U ∧ φ (S.M h (S.M a b)) = φ a + φ b

def shift (S : RevRows V) (h : V) (φ : V → K) (x : V) : K :=
  φ x + φ (S.M h x)

omit [Fintype V] in
lemma shift_agreement (S : RevRows V) (h : V) (φ : V → K) (U : Finset V)
    (x y : V) (hg : S.good x y)
    (hx : additive S h φ U x (S.M x y))
    (hy : additive S h φ U y (S.M y x)) :
    shift S h φ x = shift S h φ y := by
  have a := hx.2.2.2
  have b := hy.2.2.2
  rw [S.inv] at a
  rw [S.inv,← S.swap x y hg] at b
  unfold shift
  rw [a,b]
  abel

lemma shift_constant (S : RevRows V) (h : V) (φ : V → K) (U : Finset V)
    (s : ℕ) (hpos : 0 < Fintype.card V)
    (hm : (∑ a, bad (S.good a)) ≤ s * Fintype.card V)
    (ha : (∑ a, bad (additive S h φ U a)) ≤ 5*s*Fintype.card V) :
    ∃ g, bad (fun x => shift S h φ x = g) ≤ 11*s := by
  let P := fun a b => additive S h φ U a (S.M a b)
  have hP : (∑ a, bad (P a)) ≤ 5*s*Fintype.card V := by
    simp only [P,perm]
    exact ha
  have t : (∑ a, bad (fun b => shift S h φ b = shift S h φ a)) ≤
      11*s*Fintype.card V := by
    calc
      _ ≤ ∑ a, (bad (S.good a) + (bad (P a) + bad (fun b => P b a))) := by
        apply sum_le_sum
        intro a _
        refine (mono ?_).trans ((both (S.good a) (fun b => P a b ∧ P b a)).trans
          (Nat.add_le_add le_rfl (both (P a) (fun b => P b a))))
        rintro b ⟨hg,h₁,h₂⟩
        exact (shift_agreement S h φ U a b hg h₁ h₂).symm
      _ ≤ _ := by
        rw [sum_add_distrib,sum_add_distrib,transpose_bad P,
          show 11*s*Fintype.card V = s*Fintype.card V +
            (5*s*Fintype.card V + 5*s*Fintype.card V) by ring]
        exact Nat.add_le_add hm (Nat.add_le_add hP hP)
  obtain ⟨x,hx⟩ := choose_anchor (P := fun a b => shift S h φ b = shift S h φ a) t hpos
  exact ⟨_,hx⟩

lemma affine_failures (S : RevRows V) (h : V) (φ : V → K) (U : Finset V)
    (s : ℕ) (hm : (∑ a, bad (S.good a)) ≤ s * Fintype.card V)
    (ha : (∑ a, bad (additive S h φ U a)) ≤ 5*s*Fintype.card V)
    (hu : bad (fun x => x ∈ U) ≤ s)
    (g : K) (hg : bad (fun x => shift S h φ x = g) ≤ 11*s) :
    (∑ a, bad (fun b => S.good a b ∧ a ∈ U ∧ b ∈ U ∧ S.M a b ∈ U ∧
      φ (S.M a b) = g - φ a - φ b)) ≤ 18*s*Fintype.card V := by
  let P := fun x => x ∈ U ∧ shift S h φ x = g
  have hp : bad P ≤ 12*s := (both _ _).trans ((Nat.add_le_add hu hg).trans (by omega))
  calc
    _ ≤ ∑ a, (bad (S.good a) + (bad (additive S h φ U a) + 12*s)) := by
      apply sum_le_sum
      intro a _
      have ht : bad (fun b => P (S.M a b)) ≤ 12*s := (perm _ _).le.trans hp
      refine (mono ?_).trans ((both (S.good a) (fun b =>
        additive S h φ U a b ∧ P (S.M a b))).trans
          (Nat.add_le_add le_rfl ((both _ _).trans (Nat.add_le_add le_rfl ht))))
      rintro b ⟨hgood,⟨h₁,h₂,_,he⟩,ho,ht'⟩
      refine ⟨hgood,h₁,h₂,ho,?_⟩
      unfold shift at ht'
      rw [← ht',he]
      abel
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_const, card_univ, smul_eq_mul,
        show 18*s*Fintype.card V = s*Fintype.card V +
          (5*s*Fintype.card V + Fintype.card V * (12*s)) by ring]
      exact Nat.add_le_add hm (Nat.add_le_add ha le_rfl)

end Recovery

open Recovery

/-- Recover an affine Steiner law with explicit bounds on the represented
vertices, the order of the group, and the number of discarded ordered pairs. -/
theorem recoverSteiner {V : Type} (S : RevRows V) [Fintype V] (h : V) (s : ℕ)
    (hs : 0 < s) (hsmall : 400*s < Fintype.card V)
    (ht : (∑ a, ∑ b, #{x | ¬ revAssoc S h a b x}) ≤ s^3)
    (hm : (∑ a, #{b | ¬ S.good a b}) ≤ s*Fintype.card V) :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : Fintype K) (φ : V → K) (U : Finset V) (g : K),
      Set.InjOn φ (↑U : Set V) ∧ #{x | x ∉ U} ≤ s ∧
      (Fintype.card V - 8*s)*Fintype.card K ≤ Fintype.card V ^ 2 ∧
      (∑ a, #{b | ¬ (S.good a b ∧ a ∈ U ∧ b ∈ U ∧ S.M a b ∈ U ∧
        φ (S.M a b) = g - φ a - φ b)}) ≤ 18*s*Fintype.card V := by
  let A := fun a => S.M h * S.M a
  have test_ok : (∑ a, ∑ b, bad (test A a b)) ≤ s^3 := by
    refine le_trans ?_ ht
    apply sum_le_sum
    intro a _
    apply sum_le_sum
    intro b _
    refine (mono (P := revAssoc S h a b) ?_).trans (bad_card _).le
    intro x hx
    exact ⟨(revTwist_symm S h a b hx.1).2,hx.2.2.2.2⟩
  obtain ⟨K,grp,fint,φ,U,hi,hu,ho,ha⟩ := recover A hs hsmall test_ok
  have hm' : (∑ a, bad (S.good a)) ≤ s*Fintype.card V := hm
  obtain ⟨g,hg⟩ := shift_constant S h φ U s (by omega) hm' ha
  have hu' : #{x | x ∉ U} ≤ s := (bad_card (fun x => x ∈ U)).ge.trans hu
  refine ⟨K,grp,fint,φ,U,g,hi,hu',ho,?_⟩
  refine le_trans ?_ (affine_failures S h φ U s hm' ha hu g hg)
  apply sum_le_sum
  intro a _
  exact (bad_card (fun b => S.good a b ∧ a ∈ U ∧ b ∈ U ∧ S.M a b ∈ U ∧
    φ (S.M a b) = g - φ a - φ b)).ge

/-- From the two-start concentration estimate to affine labels. -/
theorem recoverSteiner_of_expectation {V W : Type} (S : RevRows V) [Fintype V]
    [Nonempty V] [Fintype W] [Nonempty W] (T : W → Perm V) (s : ℕ)
    (hs : 0 < s) (hsmall : 400*s < Fintype.card V)
    (herror : 5 * revConcentration S T + 11 * revMissing S ≤
      ((s : ℝ) / Fintype.card V)^3) :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : Fintype K) (φ : V → K) (U : Finset V) (g : K),
      Set.InjOn φ (↑U : Set V) ∧ #{x | x ∉ U} ≤ s ∧
      (Fintype.card V - 8*s)*Fintype.card K ≤ Fintype.card V ^ 2 ∧
      (∑ a, #{b | ¬ (S.good a b ∧ a ∈ U ∧ b ∈ U ∧ S.M a b ∈ U ∧
        φ (S.M a b) = g - φ a - φ b)}) ≤ 18*s*Fintype.card V := by
  obtain ⟨h,ht,hm⟩ := rev_recovery_input S T s hs hsmall herror
  exact recoverSteiner S h s hs hsmall ht hm

end Long713

end
end

-- Structure
section

/- The stability and order implications for any finite simple graph. -/
namespace Long713
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] [dv : DecidableEq V] (G : SimpleGraph V)

set_option maxHeartbeats 2000000 in
theorem certificate_of_concentration {W : Type} [Fintype W] [Nonempty W]
    (T : W → Equiv.Perm V)
    (hn : 10^23 ≤ Fintype.card V)
    (he : 10^20 * excessMass G ≤ Fintype.card V ^ 2)
    (hd : (3 * 10^20 - 1) * Fintype.card V ^ 3 ≤ 10^20 * (∑ v, G.degree v)^2)
    (ht : 10^75 * (revConcentration (steinerRows G) T + revMissing (steinerRows G)) ≤ 1) :
    GroupCertificate (Fintype.card V) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let s := Fintype.card V / 10^23
  have hs : 0 < s := by unfold s; omega
  have hs' : 10^23 * s ≤ Fintype.card V := Nat.mul_div_le _ _
  obtain ⟨A,grp,fin,φ,U,g,hi,hU,hA,hbad⟩ :=
    recoverSteiner_of_expectation (steinerRows G) T s hs (by omega) (recovery_input_budget hn ht)
  have hdv : (fun a b : V => Classical.propDecidable (a = b)) = dv := Subsingleton.elim _ _
  rw [hdv] at hU hbad
  refine label_model_certificate G U φ g s hs hs' hi hU hA ?_ he ?_
  · refine le_trans ?_ hbad
    apply sum_le_sum
    intro x _
    apply card_le_card
    intro y hy
    obtain ⟨hy',hf⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨hy',?_⟩
    rintro ⟨h,hx,hy,hz,hl⟩
    exact hf ⟨hx,hy,_,hz,(steinerRows_good G).mp h,hl⟩
  · exact fun ha hu => label_variance G U φ hi ha hu he hd

lemma error_budget {n e m t : ℕ} (hn : 0 < n) (hsmall : 10^90 * m ≤ n^2)
    (hex : n*t + (2*e)^2 ≤ n*(3*n^2 + 2*m))
    (hd : (3*10^90-1)*n^3 ≤ 10^90 * (2*e)^2) :
    10^90 * t ≤ 3*n^2 := by
  have h := Nat.mul_le_mul_left (10^90) hex
  have hb := Nat.mul_le_mul_left n hsmall
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add, mul_add, mul_add, mul_left_comm n 3, mul_left_comm n 2,
    ← pow_succ', mul_left_comm _ 3, mul_left_comm _ 2, mul_left_comm _ n m] at h
  rw [← pow_succ'] at hb
  rw [mul_left_comm n 3, mul_left_comm n (10^90), ← pow_succ']
  norm_num only [Nat.reduceAdd] at h hb ⊢
  omega

theorem graph_certificate {W : Type} [Fintype W] [Nonempty W]
    (m : ℕ) (hm : 3 < m)
    (T : W → Equiv.Perm V)
    (hn : 10^90 ≤ Fintype.card V)
    (hd : (3 * 10^90 - 1) * Fintype.card V ^ 3 ≤ 10^90 * (∑ v, G.degree v)^2)
    (hpressure : 10^90 * (2 * G.edgeFinset.card + highMass G m + mediumMass G m) ≤
      Fintype.card V ^ 2)
    (hcross : 10^90 * lowOppositeMass G m ≤ Fintype.card V ^ 2)
    (hamb : 10^90 * (ambiguous G).card ≤ Fintype.card V ^ 2)
    (hcycle : 10^76 * revConcentration (steinerRows G) T ≤ 1) :
    GroupCertificate (Fintype.card V) := by
  have hp : 0 < Fintype.card V := by omega
  apply certificate_of_concentration G T (by omega)
  · have hh : excessMass G ≤ _ := excess_bound G m
    omega
  · omega
  · rw [G.sum_degrees_eq_twice_card_edges] at hd
    have hpair := error_budget hp hpressure (pairError_bound G m) hd
    have hx := Nat.mul_le_mul_left (Fintype.card V) hn
    rw [← sq, mul_comm] at hx
    have hmiss : 10^76 * (holes G).card ≤ Fintype.card V ^ 2 := by
      have hh := holes_bound G m hm
      omega
    have hm' : 10^76 * revMissing (steinerRows G) ≤ 1 := by
      rw [steinerRows_missing, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast hmiss
    linarith only [hm', hcycle]

end Long713

end

-- ReversalCertificate
section

/- From the finite exceptional-pair estimates to an order certificate. -/
open SimpleGraph Finset
open scoped Classical
namespace Long713

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

lemma revHigh_eq (m : ℕ) : highMass G m = highPairMass G m := by
  rw [highMass, ← sum_filter, distinctPairs, filter_filter]
  rfl

lemma revCross_eq (m : ℕ) : lowOppositeMass G m = crossPairMass G m := by
  rw [lowOppositeMass, ← sum_filter, distinctPairs, filter_filter, crossPairMass]
  apply sum_congr rfl
  intro p _
  unfold oppositePairs
  simp only [filter_filter]
  rfl

lemma revLow_eq (m : ℕ) : mediumMass G m = lowSquareMass G m := by
  rw [mediumMass, ← sum_filter, distinctPairs, filter_filter]
  rfl

theorem revGraph_certificate (m : ℕ) (hm : 3 < m) (hf : H.Free G)
    (hdmax : ∀ t, 10^90 * (G.degree t + 2) ≤ Fintype.card V)
    (hn : 10^90 ≤ Fintype.card V)
    (hd : (3 * 10^90 - 1) * Fintype.card V ^ 3 ≤ 10^90 * (∑ v, G.degree v)^2)
    (hpressure : 10^90 * (2 * G.edgeFinset.card + highMass G m + mediumMass G m) ≤
      Fintype.card V ^ 2)
    (hcross : 10^90 * lowOppositeMass G m ≤ Fintype.card V ^ 2)
    (hamb : 10^90 * (ambiguous G).card ≤ Fintype.card V ^ 2) :
    GroupCertificate (Fintype.card V) := by
  have hp : 0 < Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp hp
  apply graph_certificate G m hm (revInternal (steinerRows G)) hn hd hpressure hcross hamb
  rw [G.sum_degrees_eq_twice_card_edges] at hd
  have hpair := error_budget hp hpressure (pairError_bound G m) hd
  have hx := Nat.mul_le_mul_left (Fintype.card V) hn
  rw [← sq, mul_comm] at hx
  have hmiss : 10^85 * (holes G).card ≤ Fintype.card V ^ 2 := by
    have hh := holes_bound G m hm
    omega
  have hm' : 10^85 * revMissing (steinerRows G) ≤ 1 := by
    rw [steinerRows_missing, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hmiss
  have hc : 10^90 * revCrowd V G.maxDegree ≤ 1 := by
    obtain ⟨t,ht⟩ := G.exists_maximal_degree_vertex
    rw [revCrowd, ht, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hdmax t
  have ht := revConcentration_bound G hf G.maxDegree G.degree_le_maxDegree
  linarith only [hm', hc, ht]

/-- A sparse collection of exceptional pairs guarantees the group certificate
when the squared degree sum is large enough. All quantities are finite. -/
theorem sparse_certificate (q : ℕ) (hq : 10^110 ≤ q) (hn : Fintype.card V = q^200)
    (hdmax : ∀ v, G.degree v ≤ q^101) (hf : H.Free G)
    (hd : (3*10^90-1)*Fintype.card V^3 ≤ 10^90*(∑ v,G.degree v)^2)
    (hhigh : highPairMass G (q^24) < q^390)
    (hcross : crossPairMass G (q^24) < q^398)
    (hlow : lowSquareMass G (q^24) < q^399)
    (hamb : (ambiguous G).card < q^399) : GroupCertificate (Fintype.card V) := by
  have hq1 : 1 ≤ q := by omega
  have hpow (i j : ℕ) (h : i ≤ j) : q^i ≤ q^j := Nat.pow_le_pow_right hq1 h
  have hn' : 10^90 ≤ Fintype.card V := by
    have hh := hpow 1 200 (by decide)
    rw [pow_one] at hh
    omega
  have hm : 3 < q^24 := by
    have hh := hpow 1 24 (by decide)
    rw [pow_one] at hh
    omega
  have hdeg : ∀ t, 10^90 * (G.degree t + 2) ≤ Fintype.card V := by
    intro t
    rw [hn]
    calc
      _ ≤ (3*10^90) * q^101 := by
        have h := hdmax t
        have hh := hpow 0 101 (by decide)
        rw [pow_zero] at hh
        omega
      _ ≤ q * q^101 := Nat.mul_le_mul_right _ (by omega)
      _ = q^102 := (pow_succ' q 101).symm
      _ ≤ _ := hpow _ _ (by decide)
  have budget : (3*10^90) * q^399 ≤ Fintype.card V ^ 2 := by
    rw [hn, ← pow_mul, show 200*2 = 400 from rfl]
    calc
      _ ≤ q * q^399 := Nat.mul_le_mul_right _ (by omega)
      _ = q^400 := (pow_succ' q 399).symm
  have hedge : 2 * G.edgeFinset.card ≤ q^399 := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc
      _ ≤ ∑ _v : V, q^101 := sum_le_sum fun v _ => hdmax v
      _ = q^301 := by rw [sum_const, card_univ, smul_eq_mul, hn, ← pow_add]
      _ ≤ q^399 := hpow _ _ (by decide)
  apply revGraph_certificate G (q^24) hm hf hdeg hn' hd
  · rw [revHigh_eq, revLow_eq]
    have := hpow 390 399 (by decide)
    omega
  · rw [revCross_eq]
    have := hpow 398 399 (by decide)
    omega
  · omega

end Long713

end

-- OrdersSteps
section

/-
# Forced synchronized steps at a test order

The hypothetical asymptotic law provides a graph with no order certificate.
If all four exceptional masses were small the group argument would supply
such a certificate. Each of the four remaining cases supplies synchronized
steps meeting one set of numerical hypotheses.
-/

open SimpleGraph Finset
open scoped Classical
namespace Long713

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The two kinds of destination bound needed for the walk argument:
a fraction of the row, or a uniform cost from the four-point construction. -/
def ForcedSteps (q : ℕ) : Prop :=
  ∃ (I : Type) (L : StepFamily G I) (M B : ℕ),
    L.Costs M B ∧ (L.LightNext q ∨ L.BoundedCosts M B) ∧ 0 < L.S.card ∧
      14*q^200*B ≤ L.S.card ∧ 6*q^5*(q^200)^3*M*B ≤ L.S.card^2

omit [Fintype V] in
lemma bounded_forces_steps {I : Type} (L : StepFamily G I) (q : ℕ) (hq : 10^110 ≤ q)
    (ht : q^398 ≤ L.S.card) (hb : L.BoundedCosts (q^49) (q^130)) : ForcedSteps G q :=
  ⟨I,L,_,_,hb.toCosts,Or.inr hb,step_numbers_small q _ hq ht⟩

theorem forced_steps_of_no_certificate (q : ℕ) (hq : 10^110 ≤ q)
    (hn : Fintype.card V = q^200) (hmc : momentConstant ≤ q)
    (hlog : Fintype.card V < 2^q) (hf : H.Free G) (hd : ∀ v, G.degree v ≤ q^101)
    (hs : (3*10^90-1)*Fintype.card V^3 ≤ 10^90*(∑ v,G.degree v)^2)
    (hc : ¬ GroupCertificate (Fintype.card V)) : ForcedSteps G q := by
  have hp : 0 < q := by omega
  by_cases ha : q^399 ≤ (ambiguous G).card
  · obtain ⟨I,L,ht,hb⟩ := ambiguous_step_family G q hq hn hd ha
    refine bounded_forces_steps G L q hq ht ⟨⟨hb.fixLabel,?_,hb.fixSourceMark⟩,hb.fixSourceNext⟩
    exact fun x p => (hb.fixSourceLabel x p).trans (Nat.pow_le_pow_right hp (by decide))
  have he : q^390 ≤ highPairMass G (q^24) ∨ q^398 ≤ crossPairMass G (q^24) ∨
      q^399 ≤ lowSquareMass G (q^24) := by
    by_contra! hem
    exact hc (sparse_certificate G q hq hn hd hf hs hem.1 hem.2.1 hem.2.2 (lt_of_not_ge ha))
  have hn' : Fintype.card V ≤ q^201 := hn.le.trans (Nat.pow_le_pow_right hp (by decide))
  rcases polygon_alternative G q (by omega) hmc hn' hlog hd hf he with hh | hx | hq'
  · obtain ⟨m,R,P,hm,hu,hr,ht⟩ := hh
    obtain ⟨L,hl,hlc,hln⟩ := list_step_family G q m R hq hd
      (hu.trans (Nat.pow_le_pow_right hp (by decide))) hr P
    exact ⟨_,L,_,_,hlc,Or.inl hln,step_numbers_high q m R _ hq hm hu hr
      ((Nat.mul_le_mul_right _ ht).trans hl)⟩
  · obtain ⟨R,P,hr,ht⟩ := hx
    obtain ⟨L,hl,hlc,hln⟩ := list_step_family G q (q^24) R hq hd
      (Nat.pow_le_pow_right hp (by decide)) hr P
    exact ⟨_,L,_,_,hlc,Or.inl hln,step_numbers_cross q R _ hq hr
      ((Nat.mul_le_mul_right _ ht).trans hl)⟩
  · obtain ⟨I,L,ht,hb⟩ := quad_step_family G q hq hn hd hq'
    exact bounded_forces_steps G L q hq ht hb

theorem test_steps (h : Statement) :
    ∃ (q : ℕ) (G : SimpleGraph (Fin (q^200))) (I : Type) (L : StepFamily G I) (M B : ℕ),
      10^110 ≤ q ∧ Fintype.card (Fin (q^200)) = q^200 ∧ H.Free G ∧
      L.Costs M B ∧ (L.LightNext q ∨ L.BoundedCosts M B) ∧ 0 < L.S.card ∧
      14*q^200*B ≤ L.S.card ∧ 6*q^5*(q^200)^3*M*B ≤ L.S.card^2 := by
  obtain ⟨q,G,hq,hmc,hlog,hf,hd,hs,hc⟩ := test_order h
  have hstep := forced_steps_of_no_certificate G q hq (Fintype.card_fin _) hmc
    (by rwa [Fintype.card_fin]) hf hd (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
  obtain ⟨I,L,M,B,rest⟩ := hstep
  exact ⟨q,G,I,L,M,B,hq,Fintype.card_fin _,hf,rest⟩

end Long713

end

-- WalkTypes
section

/-
# A rainbow closed walk from an incidence bound

An arc is a directed copy of an edge. The reversal bijection makes
the total and marked adjacency matrices symmetric.
-/

namespace Long713
open Finset
open scoped Classical

variable {ι σ C D : Type*} [DecidableEq ι]
variable [Fintype σ] [Fintype C] [Fintype D]

/-- Counts after role separation and the deletion of low-degree states.
The two roles may use entirely different alphabets. -/
structure ArcCore (src dst : σ → ι) (edgeMark : C → σ → Prop)
    (stateMark : D → ι → Prop) (k q : ℝ) : Prop where
  reverse : ∃ rev : σ ≃ σ, (∀ s, src (rev s) = dst s) ∧
    (∀ s, dst (rev s) = src s) ∧ (∀ c s, edgeMark c (rev s) ↔ edgeMark c s)
  adjacent : ∀ c s, stateMark c (src s) → ¬ stateMark c (dst s)
  k0 : 0 ≤ k
  q0 : 0 ≤ q
  degree : ∀ i, 0 < (univ.filter fun s => src s = i).card
  edgeRow : ∀ c i, ((univ.filter fun s => src s = i ∧ edgeMark c s).card : ℝ) ≤
    q * (univ.filter fun s => src s = i).card
  stateRow : ∀ c i, ((univ.filter fun s => src s = i ∧ stateMark c (dst s)).card : ℝ) ≤
    q * (univ.filter fun s => src s = i).card
  edgeTotal : ∀ s, ((univ.filter fun c => edgeMark c s).card : ℝ) ≤ k
  stateTotal : ∀ i, ((univ.filter fun c => stateMark c i).card : ℝ) ≤ k

end Long713

end

-- Core
section

/-
# Role separation and pruning for directed copies of undirected edges

A global binary partition of the symbols separates state marks from edge marks.
One maximization over vertex sets then provides simultaneous lower bounds
relative to the old degree and to the old average degree.
-/

namespace Long713
open Finset
open scoped Classical

variable {ι σ C : Type*}

private def respectsRole (χ : C → Bool) (E V : Finset C) : Prop :=
  (∀ c ∈ E, χ c = true) ∧ ∀ c ∈ V, χ c = false

/-- Overwriting the prescribed bits, and recording their former values,
is an injection into compatible colorings paired with at most twelve bits. -/
private lemma role_fraction [Fintype C] [DecidableEq C] (E V : Finset C)
    (apart : Disjoint E V) (bound : (E ∪ V).card ≤ 12) :
    Fintype.card (C → Bool) ≤ 4096 * (univ.filter fun χ => respectsRole χ E V).card := by
  let P := univ.filter fun χ => respectsRole χ E V
  let M := E ∪ V
  let paint (χ : C → Bool) (c : C) := if c ∈ M then decide (c ∈ E) else χ c
  have hp (χ : C → Bool) : paint χ ∈ P := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, ?_⟩
    · intro c hc
      have hm : c ∈ M := mem_union_left _ hc
      simp [paint,hm,hc]
    · intro c hc
      have hm : c ∈ M := mem_union_right _ hc
      have hn : c ∉ E := fun h => disjoint_left.mp apart h hc
      simp [paint,hm,hn]
  let f : (C → Bool) → P × (M → Bool) := fun χ =>
    (⟨paint χ, hp χ⟩, fun c => χ c.val)
  have hi : Function.Injective f := by
    intro χ ψ h
    funext c
    by_cases hc : c ∈ M
    · exact congrFun (congrArg Prod.snd h) (⟨c,hc⟩ : M)
    · have he : paint χ = paint ψ := congrArg (fun p => p.1.val) h
      simpa only [paint,if_neg hc] using congrFun he c
  have h := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun (α := ↥M),
    Fintype.card_coe, Fintype.card_bool, mul_comm] at h
  apply h.trans
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) bound)

private lemma choose_roles [Fintype C] [DecidableEq C] (S : Finset σ)
    (E V : σ → Finset C) (apart : ∀ s ∈ S, Disjoint (E s) (V s))
    (bound : ∀ s ∈ S, (E s ∪ V s).card ≤ 12) :
    ∃ χ : C → Bool, S.card ≤ 4096 * (S.filter fun s => respectsRole χ (E s) (V s)).card := by
  let R := fun (s : σ) (χ : C → Bool) => respectsRole χ (E s) (V s)
  obtain ⟨χ,_,hχ⟩ := univ.exists_max_image (fun ψ => (S.bipartiteBelow R ψ).card)
    univ_nonempty
  refine ⟨χ, ?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := C → Bool))
  calc
    _ = ∑ _s ∈ S, Fintype.card (C → Bool) := by simp
    _ ≤ ∑ s ∈ S, 4096 * (univ.bipartiteAbove R s).card :=
      sum_le_sum fun s hs => role_fraction (E s) (V s) (apart s hs) (bound s hs)
    _ = 4096 * ∑ ψ, (S.bipartiteBelow R ψ).card := by
      rw [← mul_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R]
    _ ≤ 4096 * ∑ _ψ : C → Bool, (S.bipartiteBelow R χ).card :=
      Nat.mul_le_mul_left _ (sum_le_sum hχ)
    _ = _ := by
      rw [sum_const, smul_eq_mul, card_univ, mul_left_comm, mul_comm (Fintype.card _)]
      rfl

/-- The count of all symbols on any one arc includes both its states. -/
structure CoreInput [DecidableEq C] (S : Finset σ) (src dst : σ → ι) (rev : σ → σ)
    (edge : σ → Finset C) (state : ι → Finset C) : Prop where
  nonempty : S.Nonempty
  flip : ∀ s ∈ S, rev s ∈ S
  invol : ∀ s ∈ S, rev (rev s) = s
  left : ∀ s ∈ S, src (rev s) = dst s
  right : ∀ s ∈ S, dst (rev s) = src s
  marks : ∀ s ∈ S, edge (rev s) = edge s
  adjacent : ∀ s ∈ S, Disjoint (state (src s)) (state (dst s))
  apart : ∀ s ∈ S, Disjoint (edge s) (state (src s) ∪ state (dst s))
  bound : ∀ s ∈ S, (edge s ∪ (state (src s) ∪ state (dst s))).card ≤ 12

variable [Fintype ι] [DecidableEq ι]

/-- Vertices and arcs retained by pruning. -/
structure PrunedCore (S : Finset σ) (src dst : σ → ι) (rev : σ → σ)
    (edge : σ → Finset C) (state : ι → Finset C) where
  X : Finset ι
  T : Finset σ
  χ : C → Bool
  nonempty : X.Nonempty
  sub : T ⊆ S
  left : ∀ s ∈ T, src s ∈ X
  right : ∀ s ∈ T, dst s ∈ X
  flip : ∀ s ∈ T, rev s ∈ T
  edgeMark : ∀ s ∈ T, ∀ c ∈ edge s, χ c = true
  stateMark : ∀ i ∈ X, ∀ c ∈ state i, χ c = false
  degree : ∀ i ∈ X, (S.filter fun s => src s = i).card * Fintype.card ι + S.card ≤
    32768 * Fintype.card ι * (T.filter fun s => src s = i).card

private def coreSpan (B : Finset σ) (src dst : σ → ι) (X : Finset ι) : Finset σ :=
  B.filter fun s => src s ∈ X ∧ dst s ∈ X

omit [Fintype ι] in
private lemma coreSpan_drop (B : Finset σ) (src dst : σ → ι) (rev : σ → σ)
    (flip : ∀ s ∈ B, rev s ∈ B) (invol : ∀ s ∈ B, rev (rev s) = s)
    (left : ∀ s ∈ B, src (rev s) = dst s) (right : ∀ s ∈ B, dst (rev s) = src s)
    (X : Finset ι) (i : ι) :
    (coreSpan B src dst X).card ≤ (coreSpan B src dst (X.erase i)).card +
      2 * ((coreSpan B src dst X).filter fun s => src s = i).card := by
  let T := coreSpan B src dst X
  let T' := coreSpan B src dst (X.erase i)
  let L := T.filter fun s => src s = i
  let R := T.filter fun s => dst s = i
  have hR : R.card ≤ L.card := by
    apply card_le_card_of_injOn rev
    · intro s hs
      obtain ⟨ht, he⟩ := mem_filter.mp hs
      obtain ⟨hb, hx, hy⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨flip s hb,
        (left s hb).symm ▸ hy, (right s hb).symm ▸ hx⟩, (left s hb).trans he⟩
    · intro s hs t ht h
      have hs' := invol s (mem_filter.mp (mem_filter.mp hs).1).1
      have ht' := invol t (mem_filter.mp (mem_filter.mp ht).1).1
      exact hs'.symm.trans ((congrArg rev h).trans ht')
  have cover : T ⊆ T' ∪ (L ∪ R) := by
    intro s hs
    by_cases hl : src s = i
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hs,hl⟩))
    by_cases hr : dst s = i
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hs,hr⟩))
    obtain ⟨hb,hx,hy⟩ := mem_filter.mp hs
    exact mem_union_left _ (mem_filter.mpr
      ⟨hb,mem_erase.mpr ⟨hl,hx⟩,mem_erase.mpr ⟨hr,hy⟩⟩)
  have h := (card_le_card cover).trans (card_union_le T' (L ∪ R))
  have := card_union_le L R
  change T.card ≤ T'.card + 2 * L.card
  omega

/-- Maximize a reward for retained arcs minus the sum of the original
degree and average degree at every retained state. Both parts are scaled
to integers. Comparing with the deletion of one state gives its row bound. -/
private lemma core_prune (S B : Finset σ) (src dst : σ → ι) (rev : σ → σ)
    (hne : S.Nonempty) (many : S.card ≤ 4096 * B.card)
    (flip : ∀ s ∈ B, rev s ∈ B) (invol : ∀ s ∈ B, rev (rev s) = s)
    (left : ∀ s ∈ B, src (rev s) = dst s) (right : ∀ s ∈ B, dst (rev s) = src s) :
    ∃ X : Finset ι, X.Nonempty ∧ ∀ i ∈ X,
      (S.filter fun s => src s = i).card * Fintype.card ι + S.card ≤
      32768 * Fintype.card ι * ((coreSpan B src dst X).filter fun s => src s = i).card := by
  let N := Fintype.card ι
  let w := 16384 * N
  let d := fun i => (S.filter fun s => src s = i).card
  let cost := fun i => d i * N + S.card
  let score := fun X => w * (coreSpan B src dst X).card - ∑ i ∈ X, cost i
  have hN : 0 < N := Fintype.card_pos_iff.mpr ⟨src hne.choose⟩
  have hs : (∑ i, d i) = S.card := by
    exact (card_eq_sum_card_fiberwise (f := src) (t := univ)
      (fun s _ => mem_univ (src s))).symm
  have hc : (∑ i, cost i) = 2 * (N * S.card) := by
    simp only [cost, sum_add_distrib, ← sum_mul, sum_const, hs, card_univ, smul_eq_mul]
    unfold N
    ring
  have hp : 0 < score univ := by
    have he : coreSpan B src dst univ = B := by simp [coreSpan]
    unfold score
    rw [he,hc]
    have h : 4 * (N * S.card) ≤ w * B.card := by
      calc
        _ ≤ 4 * (N * (4096 * B.card)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ many)
        _ = _ := by unfold w; ring
    have := Nat.mul_pos hN (card_pos.mpr hne)
    omega
  obtain ⟨X,_,maximal⟩ := (univ : Finset (Finset ι)).exists_max_image score univ_nonempty
  have hX := hp.trans_le (maximal univ (mem_univ _))
  refine ⟨X,?_,?_⟩
  · by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at hX
    simp [score,coreSpan] at hX
  intro i hi
  have hdrop := Nat.mul_le_mul_left w (coreSpan_drop B src dst rev flip invol left right X i)
  rw [mul_add, ← mul_assoc w 2, show w * 2 = 32768 * Fintype.card ι by unfold w N; ring] at hdrop
  have maximal' := maximal (X.erase i) (mem_univ _)
  have he := sum_erase_add X cost hi
  unfold score at maximal' hX
  change cost i ≤ _
  omega

variable [Fintype C] [DecidableEq C]
variable {S : Finset σ} {src dst : σ → ι} {rev : σ → σ}
variable {edge : σ → Finset C} {state : ι → Finset C}

theorem CoreInput.prune (h : CoreInput S src dst rev edge state) :
    Nonempty (PrunedCore S src dst rev edge state) := by
  let ends := fun s => state (src s) ∪ state (dst s)
  obtain ⟨χ, many⟩ := choose_roles S edge ends h.apart h.bound
  let B := S.filter fun s => respectsRole χ (edge s) (ends s)
  have sub : B ⊆ S := filter_subset _ _
  have flip (s) (hs : s ∈ B) : rev s ∈ B := by
    have hS := sub hs
    refine mem_filter.mpr ⟨h.flip s hS, ?_⟩
    rw [h.marks s hS,show ends (rev s) = ends s by
      unfold ends; rw [h.left s hS,h.right s hS,union_comm]]
    exact (mem_filter.mp hs).2
  obtain ⟨X,hX,hdeg⟩ := core_prune S B src dst rev h.nonempty many flip
    (fun s hs => h.invol s (sub hs)) (fun s hs => h.left s (sub hs))
    (fun s hs => h.right s (sub hs))
  let T := coreSpan B src dst X
  refine ⟨⟨X,T,χ,hX,(filter_subset _ B).trans sub,
    fun _ hs => (mem_filter.mp hs).2.1, fun _ hs => (mem_filter.mp hs).2.2,
    ?_,?_,?_,hdeg⟩⟩
  · intro s hs
    obtain ⟨hb,hx,hy⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨flip s hb, (h.left s (sub hb)).symm ▸ hy,
      (h.right s (sub hb)).symm ▸ hx⟩
  · intro s hs
    exact (mem_filter.mp (mem_filter.mp hs).1).2.1
  · intro i hi c hc
    have hpos : 0 < (T.filter fun s => src s = i).card := by
      by_contra! hn
      have hh := hdeg i hi
      rw [show ((coreSpan B src dst X).filter fun s => src s = i).card = 0 by
        change (T.filter fun s => src s = i).card = 0; omega, mul_zero] at hh
      have := card_pos.mpr h.nonempty
      omega
    obtain ⟨s,hs⟩ := card_pos.mp hpos
    obtain ⟨ht,rfl⟩ := mem_filter.mp hs
    exact (mem_filter.mp (mem_filter.mp ht).1).2.2 c (mem_union_left _ hc)

/-- Arc endpoints and reversal after restriction to the two finite sets. -/
def PrunedCore.source (P : PrunedCore S src dst rev edge state) (s : P.T) : P.X :=
  ⟨src s.val, P.left s.val s.property⟩

def PrunedCore.target (P : PrunedCore S src dst rev edge state) (s : P.T) : P.X :=
  ⟨dst s.val, P.right s.val s.property⟩

def PrunedCore.reverse (P : PrunedCore S src dst rev edge state)
    (h : CoreInput S src dst rev edge state) : P.T ≃ P.T where
  toFun s := ⟨rev s.val, P.flip s.val s.property⟩
  invFun s := ⟨rev s.val, P.flip s.val s.property⟩
  left_inv s := Subtype.ext (h.invol _ (P.sub s.property))
  right_inv s := Subtype.ext (h.invol _ (P.sub s.property))

private lemma core_filter_card (T : Finset σ) (p : σ → Prop) (q : T → Prop)
    [DecidablePred p] [DecidablePred q] (eq : ∀ s : T, q s ↔ p s.val) :
    (univ.filter q).card = (T.filter p).card := by
  have e : univ.filter q = (univ.filter fun s : T => p s.val) := by
    ext s
    simp only [mem_filter,eq]
  rw [e, univ_eq_attach, filter_attach, card_map, card_attach]

omit [Fintype C] [DecidableEq C] in
lemma PrunedCore.row_card (P : PrunedCore S src dst rev edge state) (i : P.X) :
    (univ.filter fun s => P.source s = i).card = (P.T.filter fun s => src s = i.val).card :=
  core_filter_card _ _ _ (fun _ => Subtype.ext_iff)

omit [Fintype C] in
lemma PrunedCore.positive (P : PrunedCore S src dst rev edge state)
    (h : CoreInput S src dst rev edge state) (i : P.X) :
    0 < (univ.filter fun s => P.source s = i).card := by
  rw [P.row_card]
  by_contra! hzero
  have hdeg := P.degree i.val i.property
  rw [show (P.T.filter fun s => src s = i.val).card = 0 by omega,mul_zero] at hdeg
  have := card_pos.mpr h.nonempty
  omega

omit [Fintype C] [DecidableEq C] in
/-- A local conflict bound measured against the original row plus the average
degree gives the desired small fraction in every retained row. -/
lemma PrunedCore.row_bound (P : PrunedCore S src dst rev edge state)
    (L : ℕ) (hL : 0 < L) (i : P.X) (p : σ → Prop) (q : P.T → Prop)
    [DecidablePred p] (eq : ∀ s : P.T, q s ↔ p s.val)
    (bound : L * (S.filter fun s => src s = i.val ∧ p s).card * Fintype.card ι ≤
      (S.filter fun s => src s = i.val).card * Fintype.card ι + S.card) :
    ((univ.filter fun s => P.source s = i ∧ q s).card : ℝ) ≤
      (32768 / (L : ℝ)) * (univ.filter fun s => P.source s = i).card := by
  have e : (univ.filter fun s => P.source s = i ∧ q s).card =
      (P.T.filter fun s => src s = i.val ∧ p s).card :=
    core_filter_card _ _ _ (fun s => and_congr (Subtype.ext_iff) (eq s))
  have npos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i.val⟩
  have hs := card_le_card (filter_subset_filter (fun s => src s = i.val ∧ p s) P.sub)
  have hn : L * (P.T.filter fun s => src s = i.val ∧ p s).card ≤
      32768 * (P.T.filter fun s => src s = i.val).card := by
    apply Nat.le_of_mul_le_mul_right _ npos
    rw [mul_right_comm 32768]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left L hs)).trans
      (bound.trans (P.degree _ i.property))
  rw [e,P.row_card,div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast hL),
    mul_comm _ (L : ℝ)]
  exact_mod_cast hn

private lemma core_mark_count (p : C → Prop) (B : Finset C)
    (eq : ∀ c, p c ↔ c ∈ B) (bound : B.card ≤ 12) :
    ((univ.filter p).card : ℝ) ≤ 12 := by
  have e : univ.filter p = B := by ext c; simp [eq]
  rw [e]
  exact_mod_cast bound

/-- The walk theorem applies on the retained state and edge subtypes. -/
theorem PrunedCore.toArcCore (P : PrunedCore S src dst rev edge state)
    (h : CoreInput S src dst rev edge state) (L : ℕ) (hL : 0 < L)
    (he : ∀ c i, L * (S.filter fun s => src s = i ∧ c ∈ edge s).card * Fintype.card ι ≤
      (S.filter fun s => src s = i).card * Fintype.card ι + S.card)
    (hv : ∀ c i, L * (S.filter fun s => src s = i ∧ c ∈ state (dst s)).card * Fintype.card ι ≤
      (S.filter fun s => src s = i).card * Fintype.card ι + S.card) :
    ArcCore P.source P.target (fun c s => c ∈ edge s.val) (fun c i => c ∈ state i.val)
      12 (32768 / (L : ℝ)) := by
  refine ⟨⟨P.reverse h, ?_, ?_, ?_⟩, ?_, by norm_num, by positivity,
    P.positive h, ?_, ?_, ?_, ?_⟩
  · exact fun s => Subtype.ext (h.left _ (P.sub s.property))
  · exact fun s => Subtype.ext (h.right _ (P.sub s.property))
  · intro c s
    change c ∈ edge (rev s.val) ↔ c ∈ edge s.val
    rw [h.marks _ (P.sub s.property)]
  · intro c s
    exact fun hc hd => disjoint_left.mp (h.adjacent _ (P.sub s.property)) hc hd
  · intro c i
    exact P.row_bound L hL i (fun s => c ∈ edge s) (fun s => c ∈ edge s.val)
      (fun _ => Iff.rfl) (he c i.val)
  · intro c i
    exact P.row_bound L hL i (fun s => c ∈ state (dst s))
      (fun s => c ∈ state (P.target s).val) (fun _ => Iff.rfl) (hv c i.val)
  · intro s
    have hu := h.bound _ (P.sub s.property)
    have hb : (edge s.val).card ≤ 12 := (card_le_card subset_union_left).trans hu
    exact core_mark_count (fun c => c ∈ edge s.val) _ (fun _ => Iff.rfl) hb
  · intro i
    obtain ⟨s,hs⟩ := card_pos.mp (P.positive h i)
    have heq : src s.val = i.val := congrArg Subtype.val (mem_filter.mp hs).2
    have hu := h.bound _ (P.sub s.property)
    rw [heq] at hu
    have hb : (state i.val).card ≤ 12 := (card_le_card
      (subset_union_left.trans subset_union_right)).trans hu
    exact core_mark_count (fun c => c ∈ state i.val) _ (fun _ => Iff.rfl) hb

end Long713

end

-- Paired
section

/- The paired multigraph and its degree estimates. -/
open Finset
open scoped Classical
namespace Long713.StepFamily
variable {V I : Type} [DecidableEq V] {G : SimpleGraph V}
  (L : StepFamily G I)

lemma arc_data {a b : I} (h : (a,b) ∈ L.arcs) :
    a ∈ L.S ∧ b ∈ L.S ∧ L.p a = L.p b ∧ Disjoint (L.big a) (L.small b) := by
  exact ⟨(mem_product.mp (mem_filter.mp h).1).1,(mem_product.mp (mem_filter.mp h).1).2,
    (mem_filter.mp h).2⟩

lemma big_card {a : I} (ha : a ∈ L.S) : (L.big a).card ≤ 7 := by
  have h := L.sizeD a ha
  unfold big
  have h₁ := card_insert_le (L.y a) (L.D a)
  have h₂ := card_insert_le (L.x a) (insert (L.y a) (L.D a))
  omega

lemma state_card (i : V × V) : (state i).card ≤ 2 := by
  apply (card_insert_le _ _).trans
  rw [card_singleton]

lemma core (hne : L.arcs.Nonempty) :
    CoreInput L.arcs L.src L.dst L.flipPair L.marks state := by
  constructor
  · exact hne
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,hp,hdis⟩ := L.arc_data h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨L.flip a ha,L.flip b hb⟩,?_,?_⟩
    · exact (L.rp _ ha).trans (hp.trans (L.rp _ hb).symm)
    · simp only [flipPair,big,small,L.rx a ha,L.ry a ha,L.rx b hb,L.ry b hb,L.rD a ha,L.rE b hb]
      rw [insert_comm (L.y a),insert_comm (L.y b)]
      exact hdis
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,_⟩ := L.arc_data h
    simp only [flipPair,L.inv a ha,L.inv b hb]
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,_⟩ := L.arc_data h
    simp only [src,dst,flipPair,L.rx a ha,L.rx b hb]
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,_⟩ := L.arc_data h
    simp only [src,dst,flipPair,L.ry a ha,L.ry b hb]
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,_⟩ := L.arc_data h
    simp only [marks,flipPair,L.rD a ha,L.rE b hb,L.rp a ha]
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,_,hdis⟩ := L.arc_data h
    have h₁ : L.x a ≠ L.y b := fun e =>
      disjoint_left.mp hdis (show L.x a ∈ L.big a by simp [big]) (by rw [e];simp [small])
    have h₂ : L.x b ≠ L.y a := fun e =>
      disjoint_left.mp hdis (show L.x b ∈ L.big a by rw [e];simp [big]) (by simp [small])
    simp [state,src,dst,(L.xe a ha).symm,(L.xe b hb).symm,h₁.symm,h₂.symm]
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,hp,hdis⟩ := L.arc_data h
    have h₁ : L.x a ∉ L.E b := fun hx => disjoint_left.mp hdis
        (show L.x a ∈ L.big a by simp [big]) (by simp [small,hx])
    have h₂ : L.y a ∉ L.E b := fun hx => disjoint_left.mp hdis
        (show L.y a ∈ L.big a by simp [big]) (by simp [small,hx])
    have h₃ : L.x b ∉ L.D a := fun hx => disjoint_left.mp hdis
        (show L.x b ∈ L.big a by simp [big,hx]) (by simp [small])
    have h₄ : L.y b ∉ L.D a := fun hx => disjoint_left.mp hdis
        (show L.y b ∈ L.big a by simp [big,hx]) (by simp [small])
    have h₅ : L.x b ∉ L.E b := fun hx => L.xD b hb (L.sub b hb hx)
    have h₆ : L.y b ∉ L.E b := fun hx => L.yD b hb (L.sub b hb hx)
    have h₇ : L.x b ≠ L.p a := hp.symm ▸ L.xp b hb
    have h₈ : L.y b ≠ L.p a := hp.symm ▸ L.yp b hb
    rw [disjoint_comm]
    simp [state,src,dst,marks,(L.xp a ha).symm,(L.yp a ha).symm,L.xD a ha,L.yD a ha,h₁,h₂,h₃,h₄,h₅,h₆,h₇.symm,h₈.symm]
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,_⟩ := L.arc_data h
    apply (card_union_le _ _).trans
    refine Nat.add_le_add (show (L.marks (a,b)).card ≤ 8 from ?_) (show _ ≤ 4 from ?_)
    · exact (card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add (L.sizeD _ ha) (L.sizeE _ hb))) 1)
    · exact (card_union_le _ _).trans (Nat.add_le_add (state_card _) (state_card _))

variable [Fintype V]

lemma arc_mass {M B : ℕ} (hc : L.Costs M B) :
    L.S.card ^ 2 ≤ Fintype.card V * (L.arcs.card + L.S.card * (7 * B)) := by
  let f (p : V) := (L.S.filter fun a => L.p a = p).card
  have hf : ∑ p, f p = L.S.card := by
    simpa [f] using (card_eq_sum_card_fiberwise (s := L.S) (t := univ) (f := L.p)
      (fun a _ => mem_univ (L.p a))).symm
  have hs : L.S.card ^ 2 ≤ Fintype.card V * ∑ p, f p ^ 2 := by
    simpa only [card_univ,Nat.cast_id,hf] using
      (sq_sum_le_card_mul_sum_sq (s := univ) (f := f))
  let row := fun a => L.S.filter fun b => L.p a = L.p b ∧ Disjoint (L.big a) (L.small b)
  have hrow : ∑ a ∈ L.S, (row a).card = L.arcs.card := by
    unfold arcs
    rw [card_filter, sum_product]
    exact sum_congr rfl fun a _ => card_filter _ _
  have hpoint (a : I) (ha : a ∈ L.S) : f (L.p a) ≤ (row a).card + 7*B := by
    let T := fun v => L.S.filter fun b => L.p b = L.p a ∧ v ∈ L.small b
    have hc' : L.S.filter (fun b => L.p b = L.p a) ⊆ row a ∪ (L.big a).biUnion T := by
      intro b hb
      obtain ⟨hb,hp⟩ := mem_filter.mp hb
      by_cases h : Disjoint (L.big a) (L.small b)
      · exact mem_union_left _ (mem_filter.mpr ⟨hb,hp.symm,h⟩)
      · obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp h
        exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hb,hp,hv'⟩⟩)
    refine (card_le_card hc').trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => B)
        (fun v _ => hc.fixLabel (L.p a) v)).trans ?_)
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (L.big_card ha)
  refine hs.trans (Nat.mul_le_mul_left _ ?_)
  calc
    _ = ∑ a ∈ L.S, f (L.p a) := by
      rw [← sum_fiberwise' L.S L.p f]
      apply sum_congr rfl
      intro p _
      rw [sum_const, smul_eq_mul,sq]
    _ ≤ ∑ a ∈ L.S, ((row a).card + 7*B) := sum_le_sum hpoint
    _ = _ := by rw [sum_add_distrib,hrow,sum_const,smul_eq_mul]

lemma arc_mass_lower {M B : ℕ} (hc : L.Costs M B)
    (h : 14 * Fintype.card V * B ≤ L.S.card) :
    L.S.card ^ 2 ≤ 2 * Fintype.card V * L.arcs.card := by
  have hs := L.arc_mass hc
  have h' := Nat.mul_le_mul_left L.S.card h
  rw [mul_add, mul_left_comm (Fintype.card V) L.S.card,
    mul_left_comm (Fintype.card V) 7, ← mul_assoc L.S.card 7, mul_comm L.S.card 7,
    mul_assoc 7 L.S.card] at hs
  rw [mul_assoc 14, mul_left_comm L.S.card 14, ← sq] at h'
  rw [mul_assoc]
  omega

end Long713.StepFamily

end

-- Pin
section

/-
# Incidence costs for fixed marks on paired steps

After choosing one component of the step, its label and the prescribed
source give at most M choices for the other component. Either component
may be chosen first.
-/

open Finset
open scoped Classical
namespace Long713.StepFamily

variable {V I : Type} [DecidableEq V] {G : SimpleGraph V} (L : StepFamily G I)

noncomputable def pinRows (A : Finset I) (v : V) (mk : I → I → I × I) : Finset (I × I) :=
  A.biUnion fun a => (L.S.filter fun b => L.x b = v ∧ L.p b = L.p a).image (mk a)

lemma pinRows_le {M B : ℕ} (hc : L.Costs M B) {A : Finset I} (hA : A.card ≤ B)
    (v : V) (mk : I → I → I × I) : (L.pinRows A v mk).card ≤ M * B := by
  rw [mul_comm]
  refine le_trans (b := A.card * M) ?_ (Nat.mul_le_mul_right _ hA)
  exact card_biUnion_le_card_mul _ _ _ fun a _ =>
    card_image_le.trans (hc.fixSourceLabel v (L.p a))

lemma pinRows_mem {A : Finset I} {v : V} (mk : I → I → I × I)
    {a b : I} (ha : a ∈ A) (hb : b ∈ L.S) (hx : L.x b = v) (hp : L.p a = L.p b) :
    mk a b ∈ L.pinRows A v mk :=
  mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hx,hp.symm⟩,rfl⟩⟩

/-- A mark can be the common label, a mark on the first step, or a mark
on the second step. A fixed label together with the first source is also
bounded by B, since every source belongs to its small set. -/
lemma mark_pin {M B : ℕ} (hc : L.Costs M B) (c : V) (i : V × V) :
    (L.arcs.filter fun e => L.src e = i ∧ c ∈ L.marks e).card ≤ 3*M*B := by
  let A := L.S.filter fun a => L.p a = c ∧ i.1 ∈ L.small a
  let P := L.S.filter fun a => L.x a = i.1 ∧ c ∈ L.D a
  let Q := L.S.filter fun b => L.x b = i.2 ∧ c ∈ L.D b
  let T := L.pinRows A i.2 Prod.mk ∪ L.pinRows P i.2 Prod.mk ∪
    L.pinRows Q i.1 (fun b a => (a,b))
  refine le_trans (b := T.card) (card_le_card ?_) ?_
  · rintro ⟨a,b⟩ he
    obtain ⟨hab,hs,hm⟩ := mem_filter.mp he
    obtain ⟨ha,hb,hp,_⟩ := L.arc_data hab
    have hx : L.x a = i.1 := congrArg Prod.fst hs
    have hy : L.x b = i.2 := congrArg Prod.snd hs
    change c ∈ insert (L.p a) (L.D a ∪ L.E b) at hm
    simp only [mem_insert, mem_union] at hm
    rcases hm with h | h | h
    · have hA : a ∈ A := mem_filter.mpr ⟨ha,h.symm,mem_insert.mpr (Or.inl hx.symm)⟩
      exact mem_union_left _ (mem_union_left _ (L.pinRows_mem Prod.mk hA hb hy hp))
    · have hP : a ∈ P := mem_filter.mpr ⟨ha,hx,h⟩
      exact mem_union_left _ (mem_union_right _ (L.pinRows_mem Prod.mk hP hb hy hp))
    · have hQ : b ∈ Q := mem_filter.mpr ⟨hb,hy,L.sub b hb h⟩
      exact mem_union_right _ (L.pinRows_mem (fun b a => (a,b)) hQ ha hx hp.symm)
  · unfold T
    refine (card_union_le _ _).trans ?_
    rw [show 3*M*B = M*B + M*B + M*B by ring]
    exact Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
      (L.pinRows_le hc (hc.fixLabel c i.1) _ _) (L.pinRows_le hc (hc.fixSourceMark i.1 c) _ _)))
      (L.pinRows_le hc (hc.fixSourceMark i.2 c) _ _)

/-- Prescribing a symbol at the destination fixes one of the two
endpoints. Here the factor two suffices. -/
lemma next_pin {M B : ℕ} (hc : L.BoundedCosts M B) (c : V) (i : V × V) :
    (L.arcs.filter fun e => L.src e = i ∧ c ∈ state (L.dst e)).card ≤ 3*M*B := by
  let P := L.S.filter fun a => L.x a = i.1 ∧ L.y a = c
  let Q := L.S.filter fun b => L.x b = i.2 ∧ L.y b = c
  let T := L.pinRows P i.2 Prod.mk ∪ L.pinRows Q i.1 (fun b a => (a,b))
  refine le_trans (b := T.card) (card_le_card ?_) ?_
  · rintro ⟨a,b⟩ he
    obtain ⟨hab,hs,hm⟩ := mem_filter.mp he
    obtain ⟨ha,hb,hp,_⟩ := L.arc_data hab
    have hx : L.x a = i.1 := congrArg Prod.fst hs
    have hy : L.x b = i.2 := congrArg Prod.snd hs
    change c ∈ ({L.y a,L.y b} : Finset V) at hm
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with h | h
    · have hP : a ∈ P := mem_filter.mpr ⟨ha,hx,h.symm⟩
      exact mem_union_left _ (L.pinRows_mem Prod.mk hP hb hy hp)
    · have hQ : b ∈ Q := mem_filter.mpr ⟨hb,hy,h.symm⟩
      exact mem_union_right _ (L.pinRows_mem (fun b a => (a,b)) hQ ha hx hp.symm)
  · unfold T
    refine (card_union_le _ _).trans ?_
    rw [show 3*M*B = M*B + M*B + M*B by ring]
    exact (Nat.add_le_add (L.pinRows_le hc.toCosts (hc.fixSourceNext i.1 c) _ _)
      (L.pinRows_le hc.toCosts (hc.fixSourceNext i.2 c) _ _)).trans (Nat.le_add_right _ _)

end Long713.StepFamily

end

-- StepEmbed
section

/- # Turning a separated paired walk into the forbidden graph -/

namespace Long713
open Finset SimpleGraph
open scoped Classical

variable {V I : Type} [DecidableEq V] {G : SimpleGraph V}

omit [DecidableEq V] in
lemma sees_witness_pair {x p y : V} {F : Finset V} (h : SeesSide G x p y F) :
    ∃ u : Fin 2 → V, Function.Injective u ∧
      ∀ k, u k ∈ F ∧ G.Adj x (u k) ∧ G.Adj y (u k) ∧ G.Adj p (u k) := by
  obtain ⟨a,b,hab,ha,hb,xa,pa,ya,xb,pb,yb⟩ := h
  refine ⟨fun k => if k = 0 then a else b, ?_, ?_⟩
  · intro i j he
    change (if i = 0 then a else b) = (if j = 0 then a else b) at he
    split_ifs at he with h₁ h₂ h₃
    · exact h₁.trans h₂.symm
    · exact False.elim (hab he)
    · exact False.elim (hab he.symm)
    · omega
  · intro k
    by_cases hk : k = 0
    · simpa only [if_pos hk] using And.intro ha ⟨xa, ya, pa⟩
    · simpa only [if_neg hk] using And.intro hb ⟨xb, yb, pb⟩

namespace StepFamily
variable (L : StepFamily G I)

lemma walk_union_size (w : Fin 256 → I × I) (hw : ∀ i, w i ∈ L.arcs) :
    (univ.biUnion fun i => L.marks (w i) ∪ state (L.src (w i))).card ≤ 4096 := by
  apply le_trans Finset.card_biUnion_le
  have h (i : Fin 256) (_ : i ∈ univ) :
      (L.marks (w i) ∪ state (L.src (w i))).card ≤ 10 := by
    obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp (hw i)).1
    have hm : (L.marks (w i)).card ≤ 8 := by
      unfold marks
      apply le_trans (card_insert_le _ _)
      have hu := card_union_le (L.D (w i).1) (L.E (w i).2)
      have hD := L.sizeD _ ha
      have hE := L.sizeE _ hb
      omega
    have hs : (state (L.src (w i))).card ≤ 2 := by
      unfold state
      exact (card_insert_le _ _).trans (by simp)
    exact (card_union_le _ _).trans (by omega)
  apply le_trans (Finset.sum_le_card_nsmul _ _ _ h)
  norm_num

/-- Replace the first closing label by its spare. If the spare is not in
the preassigned marks, choose it outside the whole walk. -/
theorem contains (w : Fin 256 → I × I) (hw : ∀ i, w i ∈ L.arcs)
    (close : ∀ i, L.dst (w i) = L.src (w (i+1)))
    (ec : ∀ i j, i ≠ j → Disjoint (L.marks (w i)) (L.marks (w j)))
    (sc : ∀ i j, i ≠ j → Disjoint (state (L.src (w i))) (state (L.src (w j))))
    (cross : ∀ i j, Disjoint (L.marks (w i)) (state (L.src (w j)))) :
    ¬ H.Free G := by
  have mem (i : Fin 256) := mem_product.mp (mem_filter.mp (hw i)).1
  have eqp (i : Fin 256) := (mem_filter.mp (hw i)).2.1
  have apart (i : Fin 256) := Finset.disjoint_left.mp (mem_filter.mp (hw i)).2.2
  let F := univ.biUnion fun i => L.marks (w i) ∪ state (L.src (w i))
  have inF (i : Fin 256) {v : V} (h : v ∈ L.marks (w i)) : v ∈ F :=
    mem_biUnion.mpr ⟨i, mem_univ _, mem_union_left _ h⟩
  have inS (i : Fin 256) {v : V} (h : v ∈ state (L.src (w i))) : v ∈ F :=
    mem_biUnion.mpr ⟨i, mem_univ _, mem_union_right _ h⟩
  obtain ⟨z, hz, hn, hzside⟩ := L.spare (w 255).1 (mem 255).1 F (L.walk_union_size w hw)
  let a (j : Fin 2) (i : Fin 256) := if j = 0 then (w i).1 else (w i).2
  let x (j : Fin 2) (i : Fin 256) := L.x (a j i)
  let p (j : Fin 2) (i : Fin 256) := if j = 0 ∧ i = 255 then z else L.p (a j i)
  let U (j : Fin 2) (i : Fin 256) := if j = 0 then L.D (w i).1 else L.E (w i).2
  have sides (j : Fin 2) (i : Fin 256) :
      SeesSide G (x j i) (p j i) (x j (i+1)) (U j i) := by
    have ⟨hx, hy⟩ := Prod.mk.inj (close i)
    by_cases hj : j = 0
    · subst j
      simp only [x, p, a, U, if_true, true_and, ← hx]
      by_cases hi : i = 255
      · subst i; exact hzside
      · rw [if_neg hi]
        obtain ⟨u,v,h,h₁,h₂,hadj⟩ := L.side _ (mem i).1
        exact ⟨u,v,h,L.sub _ (mem i).1 h₁,L.sub _ (mem i).1 h₂,hadj⟩
    · simp only [x, p, a, U, hj, if_false, false_and, ← hy]
      exact L.side _ (mem i).2
  choose u hu using fun j i => sees_witness_pair (sides j i)
  have um (j i k) := ((hu j i).2 k).1
  have adj (j i k) := ((hu j i).2 k).2
  have sep (i : Fin 256) {v : V} (hD : v ∈ L.D (w i).1) (hE : v ∈ L.E (w i).2) :
      False := apart i (mem_insert_of_mem (mem_insert_of_mem hD))
        (mem_insert_of_mem (mem_insert_of_mem hE))
  have zm : z ∉ L.E (w 255).2 := by
    intro he
    rcases hz with hd | hf
    · exact sep 255 hd he
    · exact hf (inF 255 (mem_insert_of_mem (mem_union_right _ he)))
  have xi (i : Fin 256) : Function.Injective (fun j => x j i) := by
    have h : L.x (w i).1 ≠ L.x (w i).2 := by
      intro he
      apply apart i (mem_insert_self _ _)
      rw [he]
      exact mem_insert_self _ _
    intro j j' he
    simp only [x, a] at he
    split_ifs at he <;> first | omega | exact False.elim (h he) | exact False.elim (h he.symm)
  have ui (i : Fin 256) :
      Function.Injective (fun t : Fin 2 × Fin 2 => u t.1 i t.2) := by
    rintro ⟨j,k⟩ ⟨j',k'⟩ he
    change u j i k = u j' i k' at he
    by_cases hj : j = j'
    · subst j'
      exact Prod.ext rfl ((hu j i).1 he)
    have h₁ := um j i k
    have h₂ := um j' i k'
    rw [he] at h₁
    unfold U at h₁ h₂
    by_cases h : j = 0
    · rw [if_pos h] at h₁
      rw [if_neg (show j' ≠ 0 by omega)] at h₂
      exact False.elim (sep i h₁ h₂)
    · rw [if_neg h] at h₁
      rw [if_pos (show j' = 0 by omega)] at h₂
      exact False.elim (sep i h₂ h₁)
  have pu (i : Fin 256) (j j' : Fin 2) (k : Fin 2) : p j i ≠ u j' i k := by
    by_cases he : p j i = p j' i
    · rw [he]
      exact (adj j' i k).2.2.ne
    have hu' := um j' i k
    by_cases hj' : j' = 0
    · subst j'
      have hj : j ≠ 0 := fun e => he (by rw [e])
      simp only [p, a, hj, false_and, if_false, ← eqp]
      exact fun e => L.pD _ (mem i).1 (e.symm ▸ hu')
    · simp only [p, a, U, hj', if_false, false_and] at hu' he
      by_cases hj : j = 0
      · subst j
        by_cases hi : i = 255
        · subst i
          intro e
          change z = u j' 255 k at e
          exact zm (e.symm ▸ hu')
        · simp [hi, eqp] at he
      · simp [hj] at he
  have shared (i : Fin 256) : p 0 i = p 1 i ↔ i.val < 255 := by
    by_cases hi : i = 255
    · subst i
      simp [p, a, ← eqp, hn]
    · have hl : i.val < 255 := by omega
      simp [p, a, hi, eqp, hl]
  let em (v : V) (i : Fin 256) := v ∈ L.marks (w i) ∨ (i = 255 ∧ v = z ∧ z ∉ F)
  let sm (v : V) (i : Fin 256) := v ∈ state (L.src (w i))
  have clean (i j : Fin 256) (h : i ≠ j) (v : V) (hi : em v i) (hj : em v j) : False := by
    rcases hi with hi | ⟨rfl,rfl,hf⟩ <;> rcases hj with hj | ⟨rfl,he,hf'⟩
    · exact Finset.disjoint_left.mp (ec i j h) hi hj
    · exact hf' (he ▸ inF i hi)
    · exact hf (inF j hj)
    · exact h rfl
  have disj (v : V) (i j : Fin 256) (hi : em v i) (hj : sm v j) : False := by
    rcases hi with hi | ⟨rfl,rfl,hf⟩
    · exact Finset.disjoint_left.mp (cross i j) hi hj
    · exact hf (inS j hj)
  have xm (j : Fin 2) (i : Fin 256) : sm (x j i) i := by
    unfold sm x a
    split <;> simp [state, src]
  have pm (j : Fin 2) (i : Fin 256) : em (p j i) i := by
    unfold p
    split
    · next h =>
      obtain ⟨rfl,rfl⟩ := h
      rcases hz with hd | hf
      · exact Or.inl (mem_insert_of_mem (mem_union_left _ hd))
      · exact Or.inr ⟨rfl,rfl,hf⟩
    · left
      unfold a
      split <;> simp [marks, eqp]
  have wm (j : Fin 2) (i : Fin 256) (k : Fin 2) : em (u j i k) i := by
    left
    apply mem_insert_of_mem
    have h := um j i k
    unfold U at h
    split at h
    · exact mem_union_left _ h
    · exact mem_union_right _ h
  have ri := ringInjective_of_marks x p u (fun i => i) em sm clean
    (fun i j h v hv => Finset.disjoint_left.mp (sc i j h) hv) disj xm pm wm xi ui pu shared
  intro h
  exact h (rings_copy G x p u ri adj)

end StepFamily
end Long713

end

-- Walk
section

/-
# Weighted collision estimates for the synchronized walk

All bounds are finite and apply to arbitrary real symmetric matrices of the
indicated form. The parameter z may be any positive real with N ≤ z^128.
-/

open Matrix Finset
namespace Long713

/-- A convex sequence whose right endpoint dominates the left endpoint
is bounded above by the right endpoint. -/
lemma walk_convex_max (f : ℕ → ℝ) (n : ℕ) (hf : f 0 ≤ f n)
    (h : ∀ i : ℕ, 2 * f (i+1) ≤ f i + f (i+2)) :
    ∀ j ≤ n, f j ≤ f n := by
  have left (a : ℕ) (ha : a < n) (hm : ∀ j ≤ n, f j ≤ f a) : f a ≤ f 0 := by
    induction a with
    | zero => exact le_rfl
    | succ a ih =>
      have ht : f (a+1) ≤ f a := by linarith [h a, hm (a+2) (by omega)]
      exact ht.trans (ih (by omega) (fun j hj => (hm j hj).trans ht))
  obtain ⟨a, ha, hm⟩ := exists_max_image (range (n+1)) f
    ⟨0, mem_range.mpr (by omega)⟩
  have hm' (i : ℕ) (hi : i ≤ n) := hm i (mem_range.mpr (by omega))
  have hn := mem_range.mp ha
  intro j hj
  apply le_trans (hm' j hj)
  rcases lt_or_eq_of_le (show a ≤ n by omega) with hl | rfl
  · exact (left a hl hm').trans hf
  · exact le_rfl

variable {ι : Type*} [Fintype ι]

/-- Cauchy-Schwarz applied to every row of a matrix fixing a positive vector. -/
lemma walk_trace_lower [Nonempty ι] (M : Matrix ι ι ℝ) (h : ι → ℝ)
    (hp : ∀ i, 0 < h i) (hf : M *ᵥ h = h) : 1 ≤ trace (M * Mᵀ) := by
  have hs : 0 < ∑ i, h i ^ 2 := Finset.sum_pos
    (fun i _ => pow_pos (hp i) _) univ_nonempty
  apply (mul_le_mul_iff_left₀ hs).mp
  rw [one_mul]
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have he : (∑ j, M i j * h j) = h i := congrFun hf i
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (M i) h
  rw [he] at hcs
  simpa only [sq, Finset.sum_mul] using hcs

variable [DecidableEq ι]

lemma walk_power_fixes (A : Matrix ι ι ℝ) (h : ι → ℝ) (hf : A *ᵥ h = h) (n : ℕ) :
    A^n *ᵥ h = h := by
  induction n with
  | zero => rw [pow_zero, one_mulVec]
  | succ n ih => rw [pow_succ, ← mulVec_mulVec, hf, ih]

lemma walk_even_trace_lower [Nonempty ι] (A : Matrix ι ι ℝ) (h : ι → ℝ)
    (hp : ∀ i, 0 < h i) (hf : A *ᵥ h = h) (hA : Aᵀ = A) (n : ℕ) :
    1 ≤ trace (A^(n+n)) := by
  have ht := walk_trace_lower (A^n) h hp (walk_power_fixes A h hf n)
  rwa [transpose_pow, hA, ← pow_add] at ht

/-- The rescaled traces form a convex sequence. This replaces a spectral
decomposition by a squared Frobenius norm. -/
lemma walk_trace_convex (A : Matrix ι ι ℝ) (hA : Aᵀ = A) (z : ℝ) (hz : 0 ≤ z)
    (i : ℕ) :
    2 * (z^(i+1) * trace (A^((i+1)+(i+1)))) ≤
      z^i * trace (A^(i+i)) + z^(i+2) * trace (A^((i+2)+(i+2))) := by
  have hd := frobenius_nonneg (A^i - z • A^(i+2))
  simp only [transpose_sub, transpose_smul, transpose_pow, hA, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, trace_sub, trace_smul,
    smul_eq_mul, ← pow_add] at hd
  rw [show i + (i+2) = i+1+(i+1) by omega,
      show i+2+i = i+1+(i+1) by omega] at hd
  have ht := mul_nonneg (pow_nonneg hz i) hd
  rw [pow_succ z (i+1), pow_succ z i]
  linarith only [ht]

/-- Finite even trace comparison. With n = 127 this bounds the collision
factor tr(A^254) by z times the total walk mass tr(A^256). -/
theorem walk_trace_growth [Nonempty ι] (A : Matrix ι ι ℝ) (h : ι → ℝ)
    (hp : ∀ i, 0 < h i) (hf : A *ᵥ h = h) (hA : Aᵀ = A)
    (n : ℕ) (z : ℝ) (hz : 0 < z) (hN : (Fintype.card ι : ℝ) ≤ z^(n+1)) :
    trace (A^(n+n)) ≤ z * trace (A^((n+1)+(n+1))) := by
  let f (i : ℕ) := z^i * trace (A^(i+i))
  have h0 : f 0 ≤ f (n+1) := by
    simp only [f, Nat.zero_add, pow_zero, one_mul, trace_one]
    exact hN.trans (le_mul_of_one_le_right (pow_nonneg hz.le _)
      (walk_even_trace_lower A h hp hf hA (n+1)))
  have ht := walk_convex_max f (n+1) h0 (walk_trace_convex A hA z hz.le) n (by omega)
  unfold f at ht
  rw [pow_succ z n, mul_assoc] at ht
  exact (mul_le_mul_iff_right₀ (pow_pos hz n)).mp ht

end Long713

namespace Long713
open Matrix Finset

variable {ι : Type*} [Fintype ι]

/-- Weighted row domination gives a quadratic-form estimate without
an eigenbasis. Symmetry lets the two error terms have equal total. -/
lemma walk_quadratic_bound (R : Matrix ι ι ℝ) (h x : ι → ℝ) (c : ℝ)
    (hp : ∀ i, 0 < h i) (hR : Rᵀ = R) (hr : ∀ i j, 0 ≤ R i j)
    (hd : R *ᵥ h ≤ c • h) :
    (∑ i, ∑ j, x i * (R i j * x j)) ≤ c * ∑ i, x i ^ 2 := by
  let D (i j : ι) := x i ^ 2 / h i * (R i j * h j)
  have hD : (∑ i, ∑ j, D i j) ≤ c * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold D
    rw [← Finset.mul_sum]
    calc
      _ = x i ^ 2 / h i * (R *ᵥ h) i := rfl
      _ ≤ x i ^ 2 / h i * (c * h i) :=
        mul_le_mul_of_nonneg_left (hd i) (div_nonneg (sq_nonneg _) (hp i).le)
      _ = _ := by
        rw [mul_comm c (h i), ← mul_assoc, div_mul_cancel₀ _ (hp i).ne', mul_comm]
  have pair (i j : ι) : 2 * (x i * (R i j * x j)) ≤ D i j + D j i := by
    have he : R j i = R i j := congrArg (fun M => M i j) hR
    unfold D
    rw [he]
    field_simp [hp i, hp j]
    linarith only [mul_nonneg (hr i j) (sq_nonneg (x i * h j - x j * h i))]
  have ht : 2 * (∑ i, ∑ j, x i * (R i j * x j)) ≤
      ∑ i, ∑ j, (D i j + D j i) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pair i j
  simp only [Finset.sum_add_distrib] at ht
  rw [Finset.sum_comm (f := fun i j => D j i)] at ht
  linarith only [hD, ht]

lemma walk_trace_domination (R M : Matrix ι ι ℝ) (h : ι → ℝ) (c : ℝ)
    (hp : ∀ i, 0 < h i) (hR : Rᵀ = R) (hr : ∀ i j, 0 ≤ R i j)
    (hd : R *ᵥ h ≤ c • h) :
    trace (R * (M * Mᵀ)) ≤ c * trace (M * Mᵀ) := by
  rw [trace_mul_cycle', trace_mul_comm M Mᵀ]
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [sq, Finset.mul_sum] using
    walk_quadratic_bound R h (fun j => M j i) c hp hR hr hd

lemma walk_vec_mono (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j)
    {x y : ι → ℝ} (hxy : x ≤ y) : M *ᵥ x ≤ M *ᵥ y := by
  intro i
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (hM i j)

lemma walk_mul_nonneg (U V : Matrix ι ι ℝ) (hU : ∀ i j, 0 ≤ U i j)
    (hV : ∀ i j, 0 ≤ V i j) : ∀ i j, 0 ≤ (U * V) i j := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hU i k) (hV k j)

variable {C : Type*} [Fintype C]

/-- Summing the local row estimates for an arbitrary family of
entrywise nonnegative restrictions. -/
lemma walk_summed_rows (U V : C → Matrix ι ι ℝ) (h : ι → ℝ) (k q : ℝ)
    (hU : ∀ c i j, 0 ≤ U c i j) (hq : 0 ≤ q)
    (hV : ∀ c, V c *ᵥ h ≤ q • h) (hk : (∑ c, U c *ᵥ h) ≤ k • h) :
    (∑ c, U c * V c) *ᵥ h ≤ (k*q) • h := by
  rw [Matrix.sum_mulVec]
  intro i
  rw [Finset.sum_apply]
  calc
    _ ≤ ∑ c, q * (U c *ᵥ h) i := by
      apply Finset.sum_le_sum
      intro c _
      rw [← mulVec_mulVec]
      have ht := walk_vec_mono (U c) (hU c) (hV c)
      rw [mulVec_smul] at ht
      exact ht i
    _ = q * (∑ c, U c *ᵥ h) i := by rw [Finset.sum_apply, Finset.mul_sum]
    _ ≤ q * (k * h i) := mul_le_mul_of_nonneg_left (hk i) hq
    _ = _ := by simp only [Pi.smul_apply, smul_eq_mul]; ring

variable [DecidableEq ι]

/-- A common estimate used for both edge and vertex collisions. -/
lemma walk_sum_trace_bound (A : Matrix ι ι ℝ) (R : C → Matrix ι ι ℝ)
    (h : ι → ℝ) (b : ℝ) (n : ℕ) (hp : ∀ i, 0 < h i) (hA : Aᵀ = A)
    (hR : ∀ c, (R c)ᵀ = R c) (hr : ∀ c i j, 0 ≤ R c i j)
    (hd : (∑ c, R c) *ᵥ h ≤ b • h) :
    (∑ c, trace (R c * A^(n+n))) ≤ b * trace (A^(n+n)) := by
  have symm : (∑ c, R c)ᵀ = ∑ c, R c := by simp only [transpose_sum, hR]
  have pos (i j : ι) : 0 ≤ (∑ c, R c) i j := by
    rw [Matrix.sum_apply]
    exact Finset.sum_nonneg fun c _ => hr c i j
  have ht := walk_trace_domination (∑ c, R c) (A^n) h b hp symm pos hd
  rwa [transpose_pow, hA, ← pow_add, Matrix.sum_mul, trace_sum] at ht

end Long713

namespace Long713
open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {C D : Type*} [Fintype C] [Fintype D]

lemma walk_pow_nonneg (A : Matrix ι ι ℝ) (ha : ∀ i j, 0 ≤ A i j) (b : ℕ) :
    ∀ i j, 0 ≤ (A^b) i j := by
  induction b with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ b ih => rw [pow_succ]; exact walk_mul_nonneg _ _ ih ha

/-- The exponent b is zero for edges, two for states. -/
lemma walk_symbol_bound (A : Matrix ι ι ℝ) (X : C → Matrix ι ι ℝ)
    (h : ι → ℝ) (k q : ℝ) (b j : ℕ)
    (hp : ∀ i, 0 < h i) (hA : Aᵀ = A) (ha : ∀ i j, 0 ≤ A i j)
    (hX : ∀ c, (X c)ᵀ = X c) (hx : ∀ c i j, 0 ≤ X c i j)
    (hq : 0 ≤ q) (hv : ∀ c, A^b *ᵥ (X c *ᵥ h) ≤ q • h)
    (hk : (∑ c, X c *ᵥ h) ≤ k • h)
    (hb : Even b) (hl : b ≤ j) (hr : j ≤ 254) :
    (∑ c, trace (X c * A^j * X c * A^(254+b-j))) ≤ (k*q) * trace (A^254) := by
  let R (c : C) := X c * (A^b * X c)
  have symm (c : C) : (R c)ᵀ = R c := by
    simp only [R, transpose_mul, transpose_pow, hA, hX, Matrix.mul_assoc]
  have pos (c : C) : ∀ i j, 0 ≤ R c i j :=
    walk_mul_nonneg _ _ (hx c) (walk_mul_nonneg _ _ (walk_pow_nonneg A ha b) (hx c))
  have rows : (∑ c, R c) *ᵥ h ≤ (k*q) • h := by
    apply walk_summed_rows X (fun c => A^b * X c) h k q hx hq _ hk
    intro c
    rw [← mulVec_mulVec]
    exact hv c
  apply le_trans _ (walk_sum_trace_bound A R h (k*q) 127 hp hA symm pos rows)
  apply Finset.sum_le_sum
  intro c _
  have ht := trace_interpolation A (X c) hA (hX c)
    (show Even (254+b) from (show Even (254:ℕ) from ⟨127,rfl⟩).add hb)
    hb hl (by omega)
  rw [Nat.add_sub_cancel] at ht
  unfold R
  rw [← Matrix.mul_assoc (X c) (A^b)]
  exact ht

/-- Overcount walks where one of two edge positions at offset j
carries a repeated edge symbol. -/
noncomputable def edgeMass (A : Matrix ι ι ℝ) (B : C → Matrix ι ι ℝ) (j : ℕ) : ℝ :=
  ∑ c, trace (B c * A^(j-1) * B c * A^(256-j-1))

/-- Overcount walks where two states at offset j share a symbol. -/
noncomputable def stateMass (A : Matrix ι ι ℝ) (P : D → Matrix ι ι ℝ) (j : ℕ) : ℝ :=
  ∑ c, trace (P c * A^j * P c * A^(256-j))

/-- Sum over all choices of starting position and cyclic offset. Adjacent
states must have disjoint symbol sets, so their offsets are omitted. -/
noncomputable def collisionMass (A : Matrix ι ι ℝ) (B : C → Matrix ι ι ℝ)
    (P : D → Matrix ι ι ℝ) : ℝ :=
  256 * ((∑ j ∈ Icc 1 255, edgeMass A B j) + (∑ j ∈ Icc 2 254, stateMass A P j))

/-- Assumptions on a nonempty, role-separated weighted core. -/
structure WalkCore (A : Matrix ι ι ℝ) (B : C → Matrix ι ι ℝ)
    (P : D → Matrix ι ι ℝ) (h : ι → ℝ) (k q : ℝ) : Prop where
  positive : ∀ i, 0 < h i
  fixes : A *ᵥ h = h
  symmA : Aᵀ = A
  nonnegA : ∀ i j, 0 ≤ A i j
  symmB : ∀ c, (B c)ᵀ = B c
  nonnegB : ∀ c i j, 0 ≤ B c i j
  symmP : ∀ c, (P c)ᵀ = P c
  nonnegP : ∀ c i j, 0 ≤ P c i j
  k0 : 0 ≤ k
  q0 : 0 ≤ q
  edgeRow : ∀ c, B c *ᵥ h ≤ q • h
  stateRow : ∀ c, A *ᵥ (P c *ᵥ h) ≤ q • h
  edgeTotal : (∑ c, B c *ᵥ h) ≤ k • h
  stateTotal : (∑ c, P c *ᵥ h) ≤ k • h

variable {A : Matrix ι ι ℝ} {B : C → Matrix ι ι ℝ} {P : D → Matrix ι ι ℝ}
variable {h : ι → ℝ} {k q : ℝ}

lemma walk_edge_bound (w : WalkCore A B P h k q) {j : ℕ} (hj : j ∈ Icc 1 255) :
    edgeMass A B j ≤ (k*q) * trace (A^254) := by
  obtain ⟨hl, hr⟩ := mem_Icc.mp hj
  have hv (c : C) : A^0 *ᵥ (B c *ᵥ h) ≤ q • h := by
    rw [pow_zero, one_mulVec]
    exact w.edgeRow c
  unfold edgeMass
  rw [show 256-j-1 = 254+0-(j-1) by omega]
  exact walk_symbol_bound A B h k q 0 (j-1) w.positive w.symmA w.nonnegA
    w.symmB w.nonnegB w.q0 hv w.edgeTotal ⟨0,rfl⟩ (by omega) (by omega)

lemma walk_state_bound (w : WalkCore A B P h k q) {j : ℕ} (hj : j ∈ Icc 2 254) :
    stateMass A P j ≤ (k*q) * trace (A^254) := by
  obtain ⟨hl, hr⟩ := mem_Icc.mp hj
  have hv (c : D) : A^2 *ᵥ (P c *ᵥ h) ≤ q • h := by
    rw [sq, ← mulVec_mulVec]
    have ht := walk_vec_mono A w.nonnegA (w.stateRow c)
    rwa [mulVec_smul, w.fixes] at ht
  exact walk_symbol_bound A P h k q 2 j w.positive w.symmA w.nonnegA
    w.symmP w.nonnegP w.q0 hv w.stateTotal ⟨1,rfl⟩ hl hr

lemma walk_collision_bound (w : WalkCore A B P h k q) :
    collisionMass A B P ≤ 130048 * (k*q) * trace (A^254) := by
  have he := Finset.sum_le_card_nsmul (Icc 1 255) (edgeMass A B) _
    (fun _ hj => walk_edge_bound w hj)
  have hs := Finset.sum_le_card_nsmul (Icc 2 254) (stateMass A P) _
    (fun _ hj => walk_state_bound w hj)
  rw [Nat.card_Icc, nsmul_eq_mul] at he hs
  norm_num at he hs
  unfold collisionMass
  linarith only [he, hs]

/-- Finite analytic rainbow criterion. A covering of all closed walks by
the collision events would force the reverse inequality. -/
theorem walk_collision_lt_trace [Nonempty ι] (w : WalkCore A B P h k q)
    (z : ℝ) (hz : 0 < z) (hN : (Fintype.card ι : ℝ) ≤ z^128)
    (small : 130048 * (k*q) * z < 1) :
    collisionMass A B P < trace (A^256) := by
  have ht : 1 ≤ trace (A^256) :=
    walk_even_trace_lower A h w.positive w.fixes w.symmA 128
  have hg : trace (A^254) ≤ z * trace (A^256) :=
    walk_trace_growth A h w.positive w.fixes w.symmA 127 z hz hN
  calc
    _ ≤ 130048 * (k*q) * trace (A^254) := walk_collision_bound w
    _ ≤ 130048 * (k*q) * (z * trace (A^256)) :=
      mul_le_mul_of_nonneg_left hg (mul_nonneg (by norm_num) (mul_nonneg w.k0 w.q0))
    _ = 130048 * (k*q) * z * trace (A^256) := (mul_assoc _ _ _).symm
    _ < _ := mul_lt_of_lt_one_left (lt_of_lt_of_le zero_lt_one ht) small

end Long713

namespace Long713
open Matrix Finset

variable {ι : Type*} [Fintype ι]
variable {C D : Type*} [Fintype C] [Fintype D]

/-- Unnormalized data of the surviving core. M counts edge copies,
E c counts the copies carrying c, and v c is a state indicator. -/
structure WalkIncidence (M : Matrix ι ι ℝ) (E : C → Matrix ι ι ℝ)
    (v : D → ι → ℝ) (k q : ℝ) : Prop where
  degree : ∀ i, 0 < ∑ j, M i j
  symmM : Mᵀ = M
  nonnegM : ∀ i j, 0 ≤ M i j
  symmE : ∀ c, (E c)ᵀ = E c
  nonnegE : ∀ c i j, 0 ≤ E c i j
  nonnegV : ∀ c i, 0 ≤ v c i
  k0 : 0 ≤ k
  q0 : 0 ≤ q
  edgeRow : ∀ c i, (∑ j, E c i j) ≤ q * ∑ j, M i j
  stateRow : ∀ c i, (∑ j, M i j * v c j) ≤ q * ∑ j, M i j
  edgeTotal : ∀ i j, (∑ c, E c i j) ≤ k * M i j
  stateTotal : ∀ i, (∑ c, v c i) ≤ k

noncomputable def degreeRoot (M : Matrix ι ι ℝ) (i : ι) := Real.sqrt (∑ j, M i j)

noncomputable def walkNormalize (h : ι → ℝ) (N : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => N i j / (h i * h j)

omit [Fintype ι] in
lemma walk_normal_symm (h : ι → ℝ) (N : Matrix ι ι ℝ) (hs : Nᵀ = N) :
    (walkNormalize h N)ᵀ = walkNormalize h N := by
  ext i j
  have he : N j i = N i j := congrArg (fun K => K i j) hs
  simp only [walkNormalize, transpose_apply, of_apply, he, mul_comm]

lemma walk_normal_vec (h : ι → ℝ) (N : Matrix ι ι ℝ) (v : ι → ℝ) (hp : ∀ i, 0 < h i)
    (i : ι) : (walkNormalize h N *ᵥ (fun j => v j * h j)) i =
      (∑ j, N i j * v j) / h i := by
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [walkNormalize, of_apply]
  field_simp [(hp i).ne', (hp j).ne']

lemma walk_normal_row (h : ι → ℝ) (N : Matrix ι ι ℝ) (hp : ∀ i, 0 < h i)
    (i : ι) : (walkNormalize h N *ᵥ h) i = (∑ j, N i j) / h i := by
  simpa using walk_normal_vec h N (fun _ => 1) hp i

variable [DecidableEq ι]

lemma walk_diag_vec (v h : ι → ℝ) : diagonal v *ᵥ h = (fun i => v i * h i) := by
  ext i
  simp [mulVec, dotProduct, diagonal_apply]

theorem walk_normal_core {M : Matrix ι ι ℝ} {E : C → Matrix ι ι ℝ}
    {v : D → ι → ℝ} {k q : ℝ} (w : WalkIncidence M E v k q) :
    WalkCore (walkNormalize (degreeRoot M) M) (fun c => walkNormalize (degreeRoot M) (E c))
      (fun c => diagonal (v c)) (degreeRoot M) k q := by
  let h := degreeRoot M
  have hp (i : ι) : 0 < h i := Real.sqrt_pos.mpr (w.degree i)
  have hs (i : ι) : h i * h i = ∑ j, M i j := Real.mul_self_sqrt (w.degree i).le
  have scale (i : ι) (a : ℝ) : a * (∑ j, M i j) / h i = a * h i := by
    rw [← hs, ← mul_assoc, mul_div_cancel_right₀ _ (hp i).ne']
  refine ⟨hp, ?_, walk_normal_symm h M w.symmM, ?_, fun c => walk_normal_symm h (E c)
    (w.symmE c), ?_, fun c => diagonal_transpose _, ?_, w.k0, w.q0, ?_, ?_, ?_, ?_⟩
  · ext i
    rw [walk_normal_row h M hp, ← hs, mul_div_cancel_right₀ _ (hp i).ne']
  · exact fun i j => div_nonneg (w.nonnegM i j) (mul_pos (hp i) (hp j)).le
  · exact fun c i j => div_nonneg (w.nonnegE c i j) (mul_pos (hp i) (hp j)).le
  · intro c i j
    rw [diagonal_apply]
    split
    · exact w.nonnegV c i
    · exact le_rfl
  · intro c i
    rw [walk_normal_row h (E c) hp]
    exact (div_le_div_of_nonneg_right (w.edgeRow c i) (hp i).le).trans_eq (scale i q)
  · intro c i
    rw [walk_diag_vec, walk_normal_vec h M _ hp]
    exact (div_le_div_of_nonneg_right (w.stateRow c i) (hp i).le).trans_eq (scale i q)
  · intro i
    rw [Finset.sum_apply]
    simp only [walk_normal_row (degreeRoot M) _ hp, div_eq_mul_inv, ← Finset.sum_mul]
    rw [Finset.sum_comm]
    have hu : (∑ j, ∑ c, E c i j) ≤ k * ∑ j, M i j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => w.edgeTotal i j
    exact (div_le_div_of_nonneg_right hu (hp i).le).trans_eq (scale i k)
  · intro i
    rw [Finset.sum_apply]
    simp only [walk_diag_vec, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (w.stateTotal i) (hp i).le

open Filter

/-- The exponent 1/64 for the number of states is smaller than 1/50
in the incidence estimate. The constants k and g are fixed. -/
lemma walk_parameters_eventually (k g : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) ^ ((1:ℝ)/64) ∧
      (n:ℝ)^2 ≤ ((n:ℝ)^((1:ℝ)/64))^128 ∧
      130048 * (k * (g * (n:ℝ)^(-(1:ℝ)/50))) * ((n:ℝ)^((1:ℝ)/64)) < 1 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(-(7/1600:ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (show (0:ℝ) < 7/1600 by norm_num)).comp
      tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => (130048*k*g) * (n:ℝ)^(-(7/1600:ℝ))) atTop
      (nhds 0) := by simpa using ht.const_mul (130048*k*g)
  filter_upwards [eventually_gt_atTop 0, hu.eventually (gt_mem_nhds zero_lt_one)] with n hn he
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨Real.rpow_pos_of_pos hp _, ?_, ?_⟩
  · rw [← Real.rpow_mul_natCast hp.le, show (1:ℝ)/64 * ↑(128:ℕ) = ↑(2:ℕ) by norm_num,
      Real.rpow_natCast]
  · rw [show -(7/1600:ℝ) = -(1:ℝ)/50 + 1/64 by norm_num, Real.rpow_add hp] at he
    linarith only [he]

end Long713

end

-- WalkCount
section

/-
# Expanding the trace over words of transition choices

A letter is an oriented edge copy. Its weighted matrix is supported at
the corresponding directed pair of states. Marking a letter restricts
the sum of matrices at its position. This permits a direct union bound
over ordered words, retaining parallel copies as different letters.
-/

namespace Long713
open Matrix Finset
open scoped Classical

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def wordMass {n : ℕ} (F : Fin n → σ → Matrix ι ι ℝ)
    (w : Fin n → σ) : ℝ :=
  trace (List.ofFn fun t => F t (w t)).prod

lemma word_prod_nonneg (l : List (Matrix ι ι ℝ)) (h : ∀ X ∈ l, ∀ i j, 0 ≤ X i j) :
    ∀ i j, 0 ≤ l.prod i j := by
  induction l with
  | nil =>
    intro i j
    rw [List.prod_nil, Matrix.one_apply]
    split <;> simp
  | cons a l ih =>
    rw [List.prod_cons]
    exact walk_mul_nonneg _ _ (h a (List.mem_cons_self ..))
      (ih (fun X hX => h X (List.mem_cons_of_mem _ hX)))

lemma word_nonneg {n : ℕ} (F : Fin n → σ → Matrix ι ι ℝ)
    (hF : ∀ t s i j, 0 ≤ F t s i j) (w : Fin n → σ) : 0 ≤ wordMass F w := by
  unfold wordMass trace
  apply Finset.sum_nonneg
  intro i _
  apply word_prod_nonneg
  intro X hX
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hX
  exact hF t (w t)

variable [Fintype σ]

lemma word_expand {n : ℕ} (F : Fin n → σ → Matrix ι ι ℝ) :
    (∑ w : Fin n → σ, (List.ofFn fun t => F t (w t)).prod) =
      (List.ofFn fun t => ∑ s, F t s).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => σ)),
      Fintype.sum_prod_type]
    simp only [List.ofFn_succ, List.prod_cons, Fin.consEquiv_apply,
      Fin.cons_zero, Fin.cons_succ]
    rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Matrix.mul_sum, ih (fun i => F i.succ)]

lemma word_trace_expand {n : ℕ} (F : Fin n → σ → Matrix ι ι ℝ) :
    (∑ w, wordMass F w) = trace (List.ofFn fun t => ∑ s, F t s).prod := by
  unfold wordMass
  rw [← trace_sum, word_expand]

lemma word_total (n : ℕ) (X : σ → Matrix ι ι ℝ) :
    (∑ w : Fin n → σ, wordMass (fun _ => X) w) = trace ((∑ s, X s)^n) := by
  rw [word_trace_expand, List.ofFn_const, List.prod_replicate]

/-- Two distinguished positions a and a+d in a cyclic product.
There are d-1 ordinary factors in the first gap. -/
lemma word_marked_product (A B : Matrix ι ι ℝ) (a d n : ℕ)
    (hd : 1 ≤ d) (hn : a+d < n) :
    trace (List.ofFn fun t : Fin n =>
      if t.val = a ∨ t.val = a+d then B else A).prod =
      trace (B * A^(d-1) * B * A^(n-d-1)) := by
  let u := d-1
  let v := n-(a+d)-1
  have h₁ : d = u+1 := by unfold u; omega
  have h₂ : n = a+(u+v.succ).succ := by unfold u v; omega
  let F (i : ℕ) := if i = a ∨ i = a+d then B else A
  have hp :
      (List.ofFn fun t : Fin (a+(u+v.succ).succ) => F t.val).prod =
        A^a * (B * (A^u * (B * A^v))) := by
    rw [List.ofFn_add, List.prod_append]
    have hpre (t : Fin a) : F t.val = A := by
      unfold F
      rw [if_neg (by omega)]
    simp only [Fin.val_castLE, hpre, List.ofFn_const, List.prod_replicate,
      Fin.val_natAdd]
    rw [List.ofFn_succ, List.prod_cons]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
    have ha : F a = B := by simp [F]
    rw [ha, List.ofFn_add, List.prod_append]
    have hmid (t : Fin u) : F (a + (t.val + 1)) = A := by
      unfold F
      rw [if_neg (by omega)]
    simp only [Fin.val_castLE, hmid, List.ofFn_const, List.prod_replicate,
      Fin.val_natAdd]
    rw [List.ofFn_succ, List.prod_cons]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
    have hb : F (a + (u + 1)) = B := by simp [F, h₁]
    have hpost (t : Fin v) : F (a + (u + (t.val + 1) + 1)) = A := by
      unfold F
      rw [if_neg (by omega)]
    rw [hb]
    simp only [hpost, List.ofFn_const, List.prod_replicate]
  change trace (List.ofFn fun t : Fin n => F t.val).prod = _
  rw [h₂, hp, trace_mul_comm (A^a), show a+(u+v.succ).succ-d-1 = v+a by omega,
    pow_add]
  simp only [Matrix.mul_assoc, u]

end Long713

namespace Long713
open Matrix Finset
open scoped Classical

variable {ι σ C : Type*} [Fintype ι] [DecidableEq ι]
variable {n : ℕ}

/-- Mark two word positions by retaining only letters carrying the symbol. -/
noncomputable def wordMark (X : σ → Matrix ι ι ℝ) (R : σ → Prop)
    (a d : ℕ) (t : Fin n) (s : σ) : Matrix ι ι ℝ :=
  if t.val = a ∨ t.val = a+d then (if R s then X s else 0) else X s

/-- Clip the starting index so both positions are in the word. Every
ordered pair of distinct positions in increasing order is still tested. -/
noncomputable def wordCost [Fintype C] (X : σ → Matrix ι ι ℝ)
    (R : C → σ → Prop) (w : Fin n → σ) : ℝ :=
  ∑ i : Fin n, ∑ d ∈ Icc 1 (n-1), ∑ c, wordMass (wordMark X (R c) (min i.val (n-1-d)) d) w

lemma word_mark_nonneg {X : σ → Matrix ι ι ℝ} (hX : ∀ s i j, 0 ≤ X s i j)
    (R : σ → Prop) (a d : ℕ) (w : Fin n → σ) :
    0 ≤ wordMass (wordMark X R a d) w := by
  apply word_nonneg
  intro t s i j
  unfold wordMark
  split_ifs <;> first | exact hX s i j | exact le_rfl

variable [Fintype C]

lemma word_cost_nonneg {X : σ → Matrix ι ι ℝ} (hX : ∀ s i j, 0 ≤ X s i j)
    (R : C → σ → Prop) (w : Fin n → σ) : 0 ≤ wordCost X R w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => word_mark_nonneg hX _ _ _ w

/-- The strict inequality for a single word excludes every repeated symbol. -/
lemma word_cost_clean {X : σ → Matrix ι ι ℝ} (hX : ∀ s i j, 0 ≤ X s i j)
    (R : C → σ → Prop) (w : Fin n → σ)
    (ht : wordCost X R w < wordMass (fun _ => X) w) :
    ∀ i j : Fin n, i ≠ j → ∀ c, R c (w i) → ¬ R c (w j) := by
  have aux (i j : Fin n) (hij : i.val < j.val) (c : C) (hi : R c (w i)) (hj : R c (w j)) :
      False := by
    let d := j.val - i.val
    have hd : d ∈ Icc 1 (n-1) := mem_Icc.mpr ⟨by unfold d; omega, by unfold d; omega⟩
    have he : min i.val (n-1-d) = i.val := min_eq_left (by unfold d; omega)
    have hw (t : Fin n) : wordMark X (R c) (min i.val (n-1-d)) d t (w t) = X (w t) := by
      rw [he]
      unfold wordMark
      split
      · next h =>
        rcases h with h | h
        · rw [Fin.ext h, if_pos hi]
        · rw [show t = j by apply Fin.ext; unfold d at h; omega, if_pos hj]
      · rfl
    have hm : wordMass (wordMark X (R c) (min i.val (n-1-d)) d) w =
        wordMass (fun _ => X) w := by simp only [wordMass, hw]
    apply (not_lt_of_ge _ ht)
    unfold wordCost
    apply le_trans _ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => word_mark_nonneg hX _ _ _ w) (mem_univ i))
    apply le_trans _ (Finset.single_le_sum (fun _ _ =>
      Finset.sum_nonneg fun _ _ => word_mark_nonneg hX _ _ _ w) hd)
    apply le_trans _ (Finset.single_le_sum (fun _ _ => word_mark_nonneg hX _ _ _ w) (mem_univ c))
    exact hm.ge
  intro i j hij c hi hj
  rcases lt_or_gt_of_ne hij with ht | ht
  · exact aux i j ht c hi hj
  · exact aux j i ht c hj hi

variable [Fintype σ]

lemma word_mark_total (X : σ → Matrix ι ι ℝ) (R : σ → Prop)
    (A B : Matrix ι ι ℝ) (hA : ∑ s, X s = A) (hB : ∑ s, (if R s then X s else 0) = B)
    (a d n : ℕ) (hd : 1 ≤ d) (hn : a+d < n) :
    (∑ w : Fin n → σ, wordMass (wordMark X R a d) w) =
      trace (B * A^(d-1) * B * A^(n-d-1)) := by
  have he (t : Fin n) : (∑ s, wordMark X R a d t s) =
      if t.val = a ∨ t.val = a+d then B else A := by
    by_cases h : t.val = a ∨ t.val = a+d
    · simpa only [wordMark, if_pos h] using hB
    · simpa only [wordMark, if_neg h] using hA
  rw [word_trace_expand]
  simp only [he]
  exact word_marked_product A B a d n hd hn

lemma word_cost_total (X : σ → Matrix ι ι ℝ) (R : C → σ → Prop)
    (A : Matrix ι ι ℝ) (B : C → Matrix ι ι ℝ) (hA : ∑ s, X s = A)
    (hB : ∀ c, ∑ s, (if R c s then X s else 0) = B c) :
    (∑ w : Fin 256 → σ, wordCost X R w) = 256 * ∑ d ∈ Icc 1 255, edgeMass A B d := by
  unfold wordCost
  rw [Finset.sum_comm]
  have he (i : Fin 256) :
      (∑ w : Fin 256 → σ, ∑ d ∈ Icc 1 (256-1), ∑ c,
        wordMass (wordMark X (R c) (min i.val (256-1-d)) d) w) =
          ∑ d ∈ Icc 1 255, edgeMass A B d := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    obtain ⟨hl, hr⟩ := mem_Icc.mp hd
    exact word_mark_total X (R c) A (B c) hA (hB c) _ d 256 hl (by omega)
  simp only [he, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

end Long713

namespace Long713
open Matrix Finset
open scoped Classical

variable {ι σ C D : Type*} [Fintype ι] [DecidableEq ι]
variable [Fintype C] [Fintype D]

/-- State markings act just before taking a step, giving a factor P c * A.
The two adjacent cyclic offsets contribute zero by local disjointness. -/
lemma word_state_offsets (A : Matrix ι ι ℝ) (P : D → Matrix ι ι ℝ)
    (hadj : ∀ c, P c * A * P c = 0) :
    (∑ d ∈ Icc 1 255, edgeMass A (fun c => P c * A) d) =
      ∑ d ∈ Icc 2 254, stateMass A P d := by
  have he (d : ℕ) (hd : d ∈ Icc 1 255) : edgeMass A (fun c => P c * A) d =
      stateMass A P d := by
    obtain ⟨hl, hr⟩ := mem_Icc.mp hd
    apply Finset.sum_congr rfl
    intro c _
    rw [Matrix.mul_assoc (P c) A, Matrix.mul_assoc _ (P c * A), Matrix.mul_assoc (P c) A,
      ← pow_succ', ← pow_succ', show d-1+1 = d by omega,
      show 256-d-1+1 = 256-d by omega]
    simp only [Matrix.mul_assoc]
  have h1 : stateMass A P 1 = 0 := by
    unfold stateMass
    simp only [pow_one, hadj, zero_mul, trace_zero, Finset.sum_const_zero]
  have h255 : stateMass A P 255 = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    rw [show (256:ℕ)-255 = 1 by decide, pow_one, Matrix.mul_assoc _ (P c) A,
      trace_mul_comm (P c * A^255), ← Matrix.mul_assoc (P c * A), hadj, zero_mul, trace_zero]
  have hi : Icc (1:ℕ) 255 = insert 1 (insert 255 (Icc 2 254)) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  rw [Finset.sum_congr rfl he, hi, Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), h1, h255, zero_add, zero_add]

variable [Fintype σ]

/-- A nonzero word enjoying disjoint symbol sets in both roles. -/
theorem walk_clean_word [Nonempty ι] {A : Matrix ι ι ℝ} {B : C → Matrix ι ι ℝ}
    {P : D → Matrix ι ι ℝ} {h : ι → ℝ} {k q : ℝ}
    (core : WalkCore A B P h k q) (z : ℝ) (hz : 0 < z)
    (hN : (Fintype.card ι : ℝ) ≤ z^128) (small : 130048 * (k*q) * z < 1)
    (X : σ → Matrix ι ι ℝ) (edgeMark : C → σ → Prop) (stateMark : D → σ → Prop)
    (hX : ∀ s i j, 0 ≤ X s i j) (hA : ∑ s, X s = A)
    (hB : ∀ c, ∑ s, (if edgeMark c s then X s else 0) = B c)
    (hP : ∀ c, ∑ s, (if stateMark c s then X s else 0) = P c * A)
    (hadj : ∀ c, P c * A * P c = 0) :
    ∃ w : Fin 256 → σ, 0 < wordMass (fun _ => X) w ∧
      (∀ i j : Fin 256, i ≠ j → ∀ c, edgeMark c (w i) → ¬ edgeMark c (w j)) ∧
      (∀ i j : Fin 256, i ≠ j → ∀ c, stateMark c (w i) → ¬ stateMark c (w j)) := by
  have hlt : (∑ w : Fin 256 → σ, (wordCost X edgeMark w + wordCost X stateMark w)) <
      ∑ w : Fin 256 → σ, wordMass (fun _ => X) w := by
    rw [Finset.sum_add_distrib, word_cost_total X edgeMark A B hA hB,
      word_cost_total X stateMark A (fun c => P c * A) hA hP, word_state_offsets A P hadj,
      ← mul_add, word_total, hA]
    exact walk_collision_lt_trace core z hz hN small
  have hw : ∃ w : Fin 256 → σ, wordCost X edgeMark w + wordCost X stateMark w <
      wordMass (fun _ => X) w := by
    by_contra! h
    exact not_lt_of_ge (Finset.sum_le_sum fun w _ => h w) hlt
  obtain ⟨w, hw⟩ := hw
  have he := word_cost_nonneg hX edgeMark w
  have hs := word_cost_nonneg hX stateMark w
  exact ⟨w, (add_nonneg he hs).trans_lt hw, word_cost_clean hX edgeMark w
    ((le_add_of_nonneg_right hs).trans_lt hw), word_cost_clean hX stateMark w
    ((le_add_of_nonneg_left he).trans_lt hw)⟩

end Long713

namespace Long713
open Matrix Finset
open scoped Classical

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι]

lemma word_adjacent_ne_zero {n : ℕ} (F : Fin n → Matrix ι ι ℝ)
    (ht : 0 < trace (List.ofFn F).prod)
    (i j : Fin n) (hij : j.val = i.val+1) : F i * F j ≠ 0 := by
  let a := i.val
  let b := n-j.val-1
  have hn : n = a+b.succ.succ := by unfold a b; omega
  have hi : i.val = a := rfl
  clear_value a b
  subst n
  intro he
  rw [List.ofFn_add, List.prod_append, List.ofFn_succ, List.prod_cons,
    List.ofFn_succ, List.prod_cons, ← Matrix.mul_assoc (F _) (F _)] at ht
  have h₁ : Fin.natAdd a (0 : Fin b.succ.succ) = i := by
    apply Fin.ext
    simp only [Fin.val_natAdd, Fin.val_zero]
    omega
  have h₂ : Fin.natAdd a (0 : Fin b.succ).succ = j := by
    apply Fin.ext
    simp only [Fin.val_natAdd, Fin.val_succ, Fin.val_zero]
    omega
  rw [h₁, h₂, he, zero_mul, mul_zero, trace_zero] at ht
  exact lt_irrefl _ ht

lemma word_wrap_ne_zero (n : ℕ) (F : Fin n.succ.succ → Matrix ι ι ℝ)
    (ht : 0 < trace (List.ofFn F).prod) : F (Fin.last n.succ) * F 0 ≠ 0 := by
  intro he
  rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ' _, List.concat_eq_append,
    List.prod_append, List.prod_singleton, ← Matrix.mul_assoc, trace_mul_cycle] at ht
  change F (Fin.last n).succ * F 0 = 0 at he
  rw [he, zero_mul, trace_zero] at ht
  exact lt_irrefl _ ht

lemma word_successor_ne_zero (F : Fin 256 → Matrix ι ι ℝ)
    (ht : 0 < trace (List.ofFn F).prod) (i : Fin 256) : F i * F (i+1) ≠ 0 := by
  by_cases hi : i.val = 255
  · rw [show i = Fin.last 255 from Fin.ext hi, show Fin.last 255 + (1:Fin 256) = 0 by decide]
    exact word_wrap_ne_zero 254 F ht
  · apply word_adjacent_ne_zero F ht
    rw [Fin.val_add, show (1:Fin 256).val = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

/-- One basis matrix per directed edge copy, even in the presence of parallel edges. -/
noncomputable def arcUnit (src dst : σ → ι) (s : σ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if src s = i ∧ dst s = j then 1 else 0

lemma arc_walk_compatible (src dst : σ → ι) (h : ι → ℝ) (w : Fin 256 → σ)
    (ht : 0 < wordMass (fun _ s => walkNormalize h (arcUnit src dst s)) w) :
    ∀ i : Fin 256, dst (w i) = src (w (i+1)) := by
  intro i
  by_contra hne
  apply word_successor_ne_zero (fun t => walkNormalize h (arcUnit src dst (w t))) ht i
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h₁ : dst (w i) = j
  · have h₂ : src (w (i+1)) ≠ j := fun e => hne (h₁.trans e.symm)
    simp [walkNormalize, arcUnit, h₂]
  · simp [walkNormalize, arcUnit, h₁]

end Long713

end

-- WalkArc
section

/- # The clean cycle criterion for a finite set of directed edge copies -/

namespace Long713
open Matrix Finset
open scoped Classical

variable {ι σ C D : Type*} [Fintype ι] [DecidableEq ι]
variable [Fintype σ] [Fintype C] [Fintype D]

noncomputable def arcMatrix (src dst : σ → ι) : Matrix ι ι ℝ :=
  ∑ s, arcUnit src dst s

noncomputable def arcMarked (src dst : σ → ι) (p : σ → Prop) : Matrix ι ι ℝ :=
  ∑ s, if p s then arcUnit src dst s else 0

noncomputable def arcIndicator (p : ι → Prop) (i : ι) : ℝ := if p i then 1 else 0

omit [Fintype ι] [Fintype σ] in
lemma arc_unit_pos (src dst : σ → ι) (s : σ) (i j : ι) : 0 ≤ arcUnit src dst s i j := by
  simp only [arcUnit, Matrix.of_apply]
  split <;> norm_num

omit [Fintype σ] in
lemma arc_unit_row (src dst : σ → ι) (v : ι → ℝ) (s : σ) (i : ι) :
    (∑ j, arcUnit src dst s i j * v j) = if src s = i then v (dst s) else 0 := by
  by_cases h : src s = i <;> simp [arcUnit, h, ite_mul]

lemma arc_row (src dst : σ → ι) (i : ι) :
    (∑ j, arcMatrix src dst i j) = ((univ.filter fun s => src s = i).card : ℝ) := by
  simp only [arcMatrix, Matrix.sum_apply]
  rw [Finset.sum_comm, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro s _
  simpa using arc_unit_row src dst (fun _ => 1) s i

lemma arc_edge_row (src dst : σ → ι) (p : σ → Prop) (i : ι) :
    (∑ j, arcMarked src dst p i j) =
      ((univ.filter fun s => src s = i ∧ p s).card : ℝ) := by
  simp only [arcMarked, Matrix.sum_apply]
  rw [Finset.sum_comm, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hp : p s
  · simpa [hp] using arc_unit_row src dst (fun _ => 1) s i
  · simp [hp]

lemma arc_state_row (src dst : σ → ι) (p : ι → Prop) (i : ι) :
    (∑ j, arcMatrix src dst i j * arcIndicator p j) =
      ((univ.filter fun s => src s = i ∧ p (dst s)).card : ℝ) := by
  simp only [arcMatrix, Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro s _
  rw [arc_unit_row]
  by_cases hi : src s = i <;> simp [hi, arcIndicator]

omit [Fintype ι] in
lemma arc_edge_sum (src dst : σ → ι) (edgeMark : C → σ → Prop) (k : ℝ)
    (hk : ∀ s, ((univ.filter fun c => edgeMark c s).card : ℝ) ≤ k) (i j : ι) :
    (∑ c, arcMarked src dst (edgeMark c) i j) ≤ k * arcMatrix src dst i j := by
  simp only [arcMarked, arcMatrix, Matrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro s _
  apply le_trans _ (mul_le_mul_of_nonneg_right (hk s) (arc_unit_pos src dst s i j))
  rw [Finset.natCast_card_filter, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro c _
  by_cases he : edgeMark c s <;> simp [he]

theorem arc_incidence {src dst : σ → ι} {edgeMark : C → σ → Prop}
    {stateMark : D → ι → Prop} {k q : ℝ}
    (core : ArcCore src dst edgeMark stateMark k q) :
    WalkIncidence (arcMatrix src dst) (fun c => arcMarked src dst (edgeMark c))
      (fun c => arcIndicator (stateMark c)) k q := by
  obtain ⟨rev, hs, hd, hm⟩ := core.reverse
  have ht (s : σ) : (arcUnit src dst (rev s))ᵀ = arcUnit src dst s := by
    ext i j
    simp [arcUnit, hs, hd, and_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, core.k0, core.q0, ?_, ?_,
    arc_edge_sum src dst edgeMark k core.edgeTotal, ?_⟩
  · intro i
    rw [arc_row]
    exact_mod_cast core.degree i
  · unfold arcMatrix
    rw [transpose_sum, ← Equiv.sum_comp rev]
    simp only [ht]
  · intro i j
    rw [arcMatrix, Matrix.sum_apply]
    exact Finset.sum_nonneg fun s _ => arc_unit_pos _ _ _ _ _
  · intro c
    unfold arcMarked
    rw [transpose_sum, ← Equiv.sum_comp rev]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : edgeMark c s <;> simp [hm, h, ht]
  · intro c i j
    rw [arcMarked, Matrix.sum_apply]
    apply Finset.sum_nonneg
    intro s _
    by_cases g : edgeMark c s
    · rw [if_pos g]; exact arc_unit_pos _ _ _ _ _
    · simp [g]
  · intro c i
    unfold arcIndicator
    split <;> norm_num
  · intro c i
    rw [arc_edge_row, arc_row]
    exact core.edgeRow c i
  · intro c i
    rw [arc_state_row, arc_row]
    exact core.stateRow c i
  · intro i
    unfold arcIndicator
    rw [Finset.sum_boole]
    exact core.stateTotal i

end Long713

namespace Long713
open Matrix Finset
open scoped Classical

variable {ι σ C D : Type*} [Fintype ι] [DecidableEq ι]
variable [Fintype σ] [Fintype C] [Fintype D]

omit [Fintype ι] in
lemma arc_normalize_sum (src dst : σ → ι) (h : ι → ℝ) :
    (∑ s, walkNormalize h (arcUnit src dst s)) = walkNormalize h (arcMatrix src dst) := by
  ext i j
  simp only [walkNormalize, arcMatrix, Matrix.sum_apply, Matrix.of_apply, div_eq_mul_inv,
    Finset.sum_mul]

omit [Fintype ι] in
lemma arc_normalize_mark (src dst : σ → ι) (h : ι → ℝ) (p : σ → Prop) :
    (∑ s, if p s then walkNormalize h (arcUnit src dst s) else 0) =
      walkNormalize h (arcMarked src dst p) := by
  ext i j
  simp only [walkNormalize, arcMarked, Matrix.sum_apply, Matrix.of_apply, div_eq_mul_inv,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : p s <;> simp [hs]

lemma arc_normalize_state (src dst : σ → ι) (h : ι → ℝ) (p : ι → Prop) :
    (∑ s, if p (src s) then walkNormalize h (arcUnit src dst s) else 0) =
      diagonal (arcIndicator p) * walkNormalize h (arcMatrix src dst) := by
  rw [← arc_normalize_sum, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ext i j
  rw [Matrix.diagonal_mul]
  by_cases hs : src s = i
  · subst i
    by_cases hp : p (src s) <;> simp [arcIndicator, hp]
  · by_cases hp : p (src s) <;> simp [walkNormalize, arcUnit, hp, hs]

lemma arc_normalize_adjacent (src dst : σ → ι) (h : ι → ℝ) (p : ι → Prop)
    (hadj : ∀ s, p (src s) → ¬ p (dst s)) :
    diagonal (arcIndicator p) * walkNormalize h (arcMatrix src dst) *
      diagonal (arcIndicator p) = 0 := by
  rw [← arc_normalize_state, Matrix.sum_mul]
  apply Finset.sum_eq_zero
  intro s _
  ext i j
  rw [Matrix.mul_diagonal]
  by_cases hp : p (src s)
  · by_cases he : dst s = j
    · subst j
      simp [arcIndicator, hadj s hp]
    · simp [walkNormalize, arcUnit, hp, he]
  · simp [hp]

/-- A 256-step closed walk with pairwise disjoint edge symbol sets and
pairwise disjoint state symbol sets. -/
theorem arc_clean_cycle [Nonempty ι] {src dst : σ → ι}
    {edgeMark : C → σ → Prop} {stateMark : D → ι → Prop} {k q : ℝ}
    (core : ArcCore src dst edgeMark stateMark k q)
    (z : ℝ) (hz : 0 < z) (hN : (Fintype.card ι : ℝ) ≤ z^128)
    (small : 130048 * (k*q) * z < 1) :
    ∃ w : Fin 256 → σ, (∀ i, dst (w i) = src (w (i+1))) ∧
      (∀ i j, i ≠ j → ∀ c, edgeMark c (w i) → ¬ edgeMark c (w j)) ∧
      (∀ i j, i ≠ j → ∀ c, stateMark c (src (w i)) → ¬ stateMark c (src (w j))) := by
  let h := degreeRoot (arcMatrix src dst)
  let X (s : σ) := walkNormalize h (arcUnit src dst s)
  have w := walk_normal_core (arc_incidence core)
  have hX (s : σ) (i j : ι) : 0 ≤ X s i j :=
    div_nonneg (arc_unit_pos src dst s i j) (mul_nonneg (w.positive i).le (w.positive j).le)
  obtain ⟨f, hf, he, hv⟩ := walk_clean_word w z hz hN small X edgeMark
    (fun c s => stateMark c (src s)) hX (arc_normalize_sum src dst h)
    (fun c => arc_normalize_mark src dst h (edgeMark c))
    (fun c => arc_normalize_state src dst h (stateMark c))
    (fun c => arc_normalize_adjacent src dst h (stateMark c) (core.adjacent c))
  exact ⟨f, arc_walk_compatible src dst h f hf, he, hv⟩

end Long713

end

-- CoreCycle
section

/-
# Clean cycles before pruning

The hypotheses below use the original row sizes and the original average
degree. The output uses the original arc type, so all labels and witnesses
are available without passing to subtypes.
-/

namespace Long713
open Finset
open scoped Classical

variable {ι σ C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]

theorem CoreInput.clean_cycle {S : Finset σ} {src dst : σ → ι} {rev : σ → σ}
    {edge : σ → Finset C} {state : ι → Finset C}
    (h : CoreInput S src dst rev edge state) (L : ℕ) (hL : 0 < L)
    (he : ∀ c i, L * (S.filter fun s => src s = i ∧ c ∈ edge s).card * Fintype.card ι ≤
      (S.filter fun s => src s = i).card * Fintype.card ι + S.card)
    (hv : ∀ c i, L * (S.filter fun s => src s = i ∧ c ∈ state (dst s)).card * Fintype.card ι ≤
      (S.filter fun s => src s = i).card * Fintype.card ι + S.card)
    (z : ℝ) (hz : 0 < z) (hN : (Fintype.card ι : ℝ) ≤ z^128)
    (small : 130048 * (12 * (32768 / (L : ℝ))) * z < 1) :
    ∃ w : Fin 256 → σ, (∀ i, w i ∈ S) ∧
      (∀ i, dst (w i) = src (w (i+1))) ∧
      (∀ i j, i ≠ j → Disjoint (edge (w i)) (edge (w j))) ∧
      (∀ i j, i ≠ j → Disjoint (state (src (w i))) (state (src (w j)))) ∧
      (∀ i j, Disjoint (edge (w i)) (state (src (w j)))) := by
  obtain ⟨P⟩ := h.prune
  obtain ⟨v,hv'⟩ := P.nonempty
  let : Nonempty P.X := ⟨⟨v,hv'⟩⟩
  have hsize : (Fintype.card P.X : ℝ) ≤ z^128 := by
    apply le_trans _ hN
    rw [Fintype.card_coe]
    exact_mod_cast card_le_univ P.X
  obtain ⟨w,closed,edgeClean,stateClean⟩ :=
    arc_clean_cycle (P.toArcCore h L hL he hv) z hz hsize small
  refine ⟨fun i => (w i).val, fun i => P.sub (w i).property,
    fun i => congrArg Subtype.val (closed i), ?_, ?_, ?_⟩
  · exact fun i j hij => disjoint_left.mpr (fun {c} => edgeClean i j hij c)
  · exact fun i j hij => disjoint_left.mpr (fun {c} => stateClean i j hij c)
  · intro i j
    apply disjoint_left.mpr
    intro c hc hd
    have ht := P.edgeMark _ (w i).property c hc
    have hf := P.stateMark _ (P.left _ (w j).property) c hd
    exact Bool.noConfusion (ht.symm.trans hf)

/-- The numerical form used for synchronized pairs of vertices of V. -/
theorem CoreInput.clean_cycle_sq {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset σ} {src dst : σ → V × V} {rev : σ → σ}
    {edge : σ → Finset C} {state : V × V → Finset C}
    (h : CoreInput S src dst rev edge state) (q : ℕ)
    (hq : 10^15 ≤ q) (hn : Fintype.card V ≤ q^201)
    (he : ∀ c i, q^5 * (S.filter fun s => src s = i ∧ c ∈ edge s).card *
      Fintype.card (V × V) ≤
      (S.filter fun s => src s = i).card * Fintype.card (V × V) + S.card)
    (hv : ∀ c i, q^5 * (S.filter fun s => src s = i ∧ c ∈ state (dst s)).card *
      Fintype.card (V × V) ≤
      (S.filter fun s => src s = i).card * Fintype.card (V × V) + S.card) :
    ∃ w : Fin 256 → σ, (∀ i, w i ∈ S) ∧
      (∀ i, dst (w i) = src (w (i+1))) ∧
      (∀ i j, i ≠ j → Disjoint (edge (w i)) (edge (w j))) ∧
      (∀ i j, i ≠ j → Disjoint (state (src (w i))) (state (src (w j)))) ∧
      (∀ i j, Disjoint (edge (w i)) (state (src (w j)))) := by
  have hp : 0 < q := by omega
  refine h.clean_cycle (q^5) (by positivity) he hv ((q : ℝ)^4) (by positivity) ?_ ?_
  · have size : Fintype.card (V × V) ≤ (q^4)^128 := by
      rw [Fintype.card_prod, ← pow_two]
      have hu : Fintype.card V ≤ (q^4)^64 := by
        rw [← pow_mul]
        exact hn.trans (Nat.pow_le_pow_right hp (by decide))
      exact (Nat.pow_le_pow_left hu 2).trans (pow_mul (q^4) 64 2).ge
    exact_mod_cast size
  · have hq' : (130048:ℝ) * (12 * 32768) < q := by
      exact_mod_cast (show 130048 * (12 * 32768) < q by omega)
    rw [Nat.cast_pow,← mul_div_assoc,← mul_div_assoc,div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity),one_mul,pow_succ (q : ℝ) 4,mul_comm ((q : ℝ)^4)]
    exact mul_lt_mul_of_pos_right hq' (by positivity)

end Long713

end

-- Force
section

namespace Long713.StepFamily
open Finset
open scoped Classical
variable {V I : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (L : StepFamily G I)

/-- The total mass pays for all uniformly bounded collisions.  For the
list construction, collisions of endpoints are paid for within each row. -/
theorem force {M B : ℕ} (q : ℕ) (hq : 10^110 ≤ q) (hn : Fintype.card V = q^200)
    (hc : L.Costs M B) (hnx : L.LightNext q ∨ L.BoundedCosts M B)
    (hs : 0 < L.S.card) (hb : 14*q^200*B ≤ L.S.card)
    (ht : 6*q^5*(q^200)^3*M*B ≤ L.S.card^2) : ¬ H.Free G := by
  have hp : 0 < q := by omega
  have hnpos : 0 < Fintype.card V := by rw [hn]; positivity
  have hm := L.arc_mass_lower hc (by rw [hn]; exact hb)
  have hne : L.arcs.Nonempty := by
    rw [← card_pos]
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hm
    exact (not_le.mpr (pow_pos hs 2)) hm
  have pin (a : ℕ) (ha : a ≤ 3*M*B) :
      q^5 * a * Fintype.card (V × V) ≤ L.arcs.card := by
    rw [Fintype.card_prod]
    apply le_of_mul_le_mul_left _ (show 0 < 2 * Fintype.card V by positivity)
    calc
      _ ≤ 2*Fintype.card V*(q^5*(3*M*B)*(Fintype.card V*Fintype.card V)) := by gcongr
      _ = 6*q^5*(Fintype.card V)^3*M*B := by ring
      _ ≤ L.S.card^2 := by rw [hn]; exact ht
      _ ≤ _ := hm
  have hn' : Fintype.card V ≤ q^201 := hn.le.trans (Nat.pow_le_pow_right hp (by decide))
  apply Exists.elim ((L.core hne).clean_cycle_sq q (by omega) hn'
      (fun c i => (pin _ (L.mark_pin hc c i)).trans (Nat.le_add_left _ _)) ?_)
  · rintro w ⟨hw,hcl,he,hv,hx⟩
    exact L.contains w hw hcl he hv hx
  · intro c i
    rcases hnx with hl | hbc
    · exact (Nat.mul_le_mul_right _ (hl c i)).trans (Nat.le_add_right _ _)
    · exact (pin _ (L.next_pin hbc c i)).trans (Nat.le_add_left _ _)

end Long713.StepFamily

end

-- Finish
section

namespace Long713

/-- A single finite bipartite graph violates the proposed asymptotic law. -/
theorem disproof : ¬ Statement := by
  intro h
  obtain ⟨q,G,I,L,M,B,hq,hn,hfree,hcost,hdest,hpos,hfirst,hsecond⟩ := test_steps h
  exact L.force q hq hn hcost hdest hpos hfirst hsecond hfree

end Long713

end

theorem OMA.disproof : ¬ (type_of% @Erdos713.erdos_713.parts.i) := by
  exact Long713.disproof
