import OMAReductions.R_ComplexityTheory_P_ne_NP_R4

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4 of step ComplexityTheory.P_ne_NP.R4.H1
-- Credit: @Eloitor

/-!
# One-wayness from hard random modular subset-sum collisions

Use the first 2d bits of a uniform word as a mask. The remaining bits supply
2d independent d-bit coefficients, with any slack retained as public padding.
Keep the coefficient string and replace the mask with d zeros and the low d
bits of the selected sum. Keeping the total length rules out cross-length
preimages even though the inverter has no length restriction.

The collision game permits *any* two distinct masks, with both chosen by the
algorithm. It sees a uniform word and its own random tape. It gets no digest
challenge. The reduction splits off evaluation and a generic TM2 wiring lemma.

The counting argument follows the compressing-hash implication in V. Goyal,
15-356 lecture notes, Collision Resistant Hash Function, Fact 2.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4

open Turing

/-- Uniform evaluation of the length-preserving padded subset-sum map. -/
def H1 : Prop :=
  let score := fun (d : ℕ) (a mask : List Bool) =>
    ∑ i ∈ Finset.range (2*d), (mask[i]?.getD false).toNat *
      ∑ j ∈ Finset.range d, (a[i*d+j]?.getD false).toNat * 2^j
  Nonempty (TM2ComputableInPolyTime id id (fun x : List Bool =>
    let d := x.length.sqrt / 2
    let a := x.drop (2*d)
    let s := score d a (x.take (2*d))
    List.replicate d false ++ List.ofFn (fun j : Fin d => s.testBit j.val) ++ a))

/-- Hardness of finding a collision for the public random coefficients.
The output format is two n-bit words. Only their first 2d bits are used.
The unused bits of the input are independent auxiliary randomness. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  let score := fun (d : ℕ) (a mask : List Bool) =>
    ∑ i ∈ Finset.range (2*d), (mask[i]?.getD false).toNat *
      ∑ j ∈ Finset.range d, (a[i*d+j]?.getD false).toNat * 2^j
  ∀ (findPair : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc id findPair) →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
        let x := List.ofFn z.1
        let d := n.sqrt / 2
        let a := x.drop (2*d)
        let w := findPair (n, x, List.ofFn z.2)
        let u := w.take (2*d)
        let v := (w.drop n).take (2*d)
        w.length = 2*n ∧ u ≠ v ∧ score d a u % 2^d = score d a v % 2^d).card : ℚ) /
          (2 : ℚ)^(n + coins.eval n) < 1 / (n : ℚ)^k

/-- Preserve the middle field and append the result of a call with that
field transformed. This closure property is independent of subset sums. -/
def H3 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (f : List Bool → List Bool) (g : ℕ × List Bool × List Bool → List Bool),
    Nonempty (TM2ComputableInPolyTime id id f) →
    Nonempty (TM2ComputableInPolyTime enc id g) →
    Nonempty (TM2ComputableInPolyTime enc id
      (fun p => p.2.1 ++ g (p.1, f p.2.1, p.2.2)))

lemma room_for_coefficients (n : ℕ) :
    let d := n.sqrt / 2
    2*d*d ≤ n - 2*d := by
  let d := n.sqrt / 2
  have hd : 2*d ≤ n.sqrt := by unfold d; omega
  have h := (Nat.mul_self_le_mul_self hd).trans (Nat.sqrt_le n)
  change 2*d*d ≤ n - 2*d
  by_cases hz : d = 0
  · simp [hz]
  · have hh : 2*d*d + 2*d ≤ n := by nlinarith
    omega

lemma fixed_word (w : List Bool) (k : ℕ) (h : w.length = k) :
    ∃ b : Fin k → Bool, List.ofFn b = w := by
  subst k
  exact ⟨w.get, List.ofFn_get w⟩

/-- A fixed output and random tape can reconstruct at most one original input. -/
lemma exact_recovery_bound (n m d : ℕ) (f : List Bool → List Bool)
    (inv : ℕ × List Bool × List Bool → List Bool)
    (pad : ∀ x : Fin n → Bool, ∃ t : List Bool,
      t.length = n-d ∧ f (List.ofFn x) = List.replicate d false ++ t) :
    (Finset.univ.filter fun p : (Fin n → Bool) × (Fin m → Bool) =>
      inv (n, f (List.ofFn p.1), List.ofFn p.2) = List.ofFn p.1).card ≤ 2^(n-d+m) := by
  let outputs := Finset.univ.image (fun z : (Fin (n-d) → Bool) × (Fin m → Bool) =>
    (List.replicate d false ++ List.ofFn z.1, z.2))
  refine le_trans (b := outputs.card) ?_ ?_
  · apply Finset.card_le_card_of_injOn (fun p => (f (List.ofFn p.1), p.2))
    · intro p _
      obtain ⟨t, ht, he⟩ := pad p.1
      obtain ⟨b, hb⟩ := fixed_word t (n-d) ht
      exact Finset.mem_image.mpr ⟨(b,p.2), Finset.mem_univ _, Prod.ext
        (by change List.replicate d false ++ List.ofFn b = f (List.ofFn p.1); rw [hb, he]) rfl⟩
    · intro p hp q hq h
      have ep := (Finset.mem_filter.mp hp).2
      have eq := (Finset.mem_filter.mp hq).2
      obtain ⟨hy, hr⟩ := Prod.mk.inj h
      refine Prod.ext (List.ofFn_injective ?_) hr
      rw [← ep, ← eq, hy, hr]
  · simpa [outputs, pow_add] using
      (Finset.card_image_le (s := Finset.univ)
        (f := fun z : (Fin (n-d) → Bool) × (Fin m → Bool) =>
          (List.replicate d false ++ List.ofFn z.1, z.2)))

lemma compression_tail (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, 2 * (n : ℚ)^k < (2 : ℚ)^(n.sqrt / 2) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt (2*k)
    (by norm_num : (1 : ℝ) < 2)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * 16^k) by positivity))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp h
  refine ⟨(2 * (M+1))^2, fun n hn => ?_⟩
  let d := n.sqrt / 2
  have hroot := Nat.le_sqrt'.mpr hn
  have hd : M+1 ≤ d := by unfold d; omega
  have hsize : n ≤ 16 * d^2 := by
    have hu : n.sqrt + 1 ≤ 4*d := by unfold d; omega
    have hs := (Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left hu 2)
    nlinarith
  have hs : (n : ℝ) ≤ 16 * (d : ℝ)^2 := by exact_mod_cast hsize
  have hlim : (d : ℝ)^(2*k) / 2^d < 1 / (2 * 16^k) := hM d (by omega)
  have he := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hlim
  have hreal : 2 * (n : ℝ)^k < (2 : ℝ)^d := by
    calc
      _ ≤ 2 * (16 * (d : ℝ)^2)^k := by gcongr
      _ = (d : ℝ)^(2*k) * (2 * 16^k) := by rw [mul_pow, pow_mul]; ring
      _ < _ := by simpa using he
  exact_mod_cast hreal

lemma mod_eq_of_bits {a b d : ℕ}
    (h : List.ofFn (fun j : Fin d => a.testBit j.val) =
      List.ofFn (fun j : Fin d => b.testBit j.val)) :
    a % 2^d = b % 2^d := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < d
  · have hb : a.testBit i = b.testBit i :=
      congrFun (List.ofFn_injective h) ⟨i,hi⟩
    rw [hb]
  · simp [hi]

lemma width_le (n : ℕ) : 2 * (n.sqrt / 2) ≤ n := by
  have := Nat.sqrt_le_self n
  omega

section Compression

variable (score : ℕ → List Bool → List Bool → ℕ)
variable (f : List Bool → List Bool)
lemma length_preserved
    (form : ∀ x : List Bool, f x =
      let d := x.length.sqrt / 2
      let a := x.drop (2*d)
      let s := score d a (x.take (2*d))
      List.replicate d false ++ List.ofFn (fun j : Fin d => s.testBit j.val) ++ a)
    (x : List Bool) : (f x).length = x.length := by
  rw [form]
  simp only [List.length_append, List.length_replicate, List.length_ofFn, List.length_drop]
  have := width_le x.length
  omega

lemma padded
    (form : ∀ x : List Bool, f x =
      let d := x.length.sqrt / 2
      let a := x.drop (2*d)
      let s := score d a (x.take (2*d))
      List.replicate d false ++ List.ofFn (fun j : Fin d => s.testBit j.val) ++ a)
    (n : ℕ) (x : Fin n → Bool) :
    ∃ t : List Bool, t.length = n - n.sqrt / 2 ∧
      f (List.ofFn x) = List.replicate (n.sqrt / 2) false ++ t := by
  rw [form]
  simp only [List.length_ofFn, List.append_assoc]
  refine ⟨_, ?_, rfl⟩
  simp only [List.length_append, List.length_ofFn, List.length_drop]
  have := width_le n
  omega

lemma different_masks
    (form : ∀ x : List Bool, f x =
      let d := x.length.sqrt / 2
      let a := x.drop (2*d)
      let s := score d a (x.take (2*d))
      List.replicate d false ++ List.ofFn (fun j : Fin d => s.testBit j.val) ++ a)
    (n : ℕ) (x y : List Bool) (hx : x.length = n)
    (hy : f y = f x) (hne : y ≠ x) :
    let d := n.sqrt / 2
    let a := x.drop (2*d)
    let w := x ++ y
    let u := w.take (2*d)
    let v := (w.drop n).take (2*d)
    w.length = 2*n ∧ u ≠ v ∧ score d a u % 2^d = score d a v % 2^d := by
  have ly : y.length = n := by
    rw [← length_preserved score f form y, hy, length_preserved score f form x, hx]
  have hw : 2 * (n.sqrt / 2) ≤ x.length := by rw [hx]; exact width_le n
  have hdrop : (x ++ y).drop n = y := by rw [← hx, List.drop_left]
  dsimp only
  rw [List.take_append_of_le_length hw, hdrop]
  rw [form y, form x] at hy
  dsimp only at hy
  rw [ly, hx] at hy
  obtain ⟨hp, ha⟩ := List.append_inj hy (by simp)
  have he := List.append_cancel_left hp
  refine ⟨by rw [List.length_append, ly, hx]; omega, ?_, ?_⟩
  · intro hm
    apply hne
    exact (List.take_append_drop (2 * (n.sqrt / 2)) y).symm.trans
      (by rw [ha, ← hm, List.take_append_drop])
  · rw [ha] at he
    exact mod_eq_of_bits he.symm

end Compression

lemma add_probabilities (n m d k a b c : ℕ) (hn : 2 ≤ n) (hd : d ≤ n)
    (tail : 2 * (n : ℚ)^k < (2 : ℚ)^d)
    (split : a ≤ b + c) (hb : b ≤ 2^(n-d+m))
    (hc : (c : ℚ) / 2^(n+m) < 1 / (n : ℚ)^(k+1)) :
    (a : ℚ) / 2^(n+m) < 1 / (n : ℚ)^k := by
  have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℚ) < n := by linarith
  have hp : (0 : ℚ) < (n : ℚ)^k := by positivity
  have hsplit : (a : ℚ) ≤ (b : ℚ) + (c : ℚ) := by exact_mod_cast split
  have hrec : (b : ℚ) / 2^(n+m) < 1 / (2 * (n : ℚ)^k) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    have hbc : (b : ℚ) ≤ 2^(n-d+m) := by exact_mod_cast hb
    calc
      _ ≤ (2 : ℚ)^(n-d+m) * (2 * (n : ℚ)^k) := by gcongr
      _ < (2 : ℚ)^(n-d+m) * 2^d := by gcongr
      _ = 1 * (2 : ℚ)^(n+m) := by rw [← pow_add, show n-d+m+d = n+m by omega, one_mul]
  have hcol : (c : ℚ) / 2^(n+m) < 1 / (2 * (n : ℚ)^k) := by
    apply hc.trans_le
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_succ, mul_comm (2 : ℚ)]
    gcongr
  calc
    _ ≤ ((b : ℚ) + c) / 2^(n+m) := by gcongr
    _ = (b : ℚ) / 2^(n+m) + (c : ℚ) / 2^(n+m) := add_div _ _ _
    _ < 1 / (2 * (n : ℚ)^k) + 1 / (2 * (n : ℚ)^k) := add_lt_add hrec hcol
    _ = 1 / (n : ℚ)^k := by field_simp; ring

lemma count_split {X : Type} [Fintype X] (hit same collision : X → Prop)
    [DecidablePred hit] [DecidablePred same] [DecidablePred collision]
    (step : ∀ x, hit x → ¬ same x → collision x) :
    (Finset.univ.filter hit).card ≤
      (Finset.univ.filter same).card + (Finset.univ.filter collision).card := by
  classical
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro x hx
  obtain ⟨hu, hh⟩ := Finset.mem_filter.mp hx
  by_cases hs : same x
  · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hu,hs⟩))
  · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hu,step x hh hs⟩))

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R4.H1 := by
  intro evaluate hard wire
  let score := fun (d : ℕ) (a mask : List Bool) =>
    ∑ i ∈ Finset.range (2*d), (mask[i]?.getD false).toNat *
      ∑ j ∈ Finset.range d, (a[i*d+j]?.getD false).toNat * 2^j
  let f := fun x : List Bool =>
    let d := x.length.sqrt / 2
    let a := x.drop (2*d)
    let s := score d a (x.take (2*d))
    List.replicate d false ++ List.ofFn (fun j : Fin d => s.testBit j.val) ++ a
  refine ⟨f, evaluate, ?_⟩
  intro inv coins hi k
  let findPair := fun p : ℕ × List Bool × List Bool =>
    p.2.1 ++ inv (p.1, f p.2.1, p.2.2)
  obtain ⟨M, hM⟩ := hard findPair coins (wire f inv evaluate hi) (k+1)
  obtain ⟨N, hN⟩ := compression_tail k
  refine ⟨max 2 (max M N), by omega, ?_⟩
  intro n hn
  refine add_probabilities n (coins.eval n) (n.sqrt / 2) k _ _ _ (by omega)
    ((Nat.div_le_self _ _).trans (Nat.sqrt_le_self n)) (hN n (by omega)) ?_
    (exact_recovery_bound n (coins.eval n) (n.sqrt / 2) f inv
      (padded score f (fun _ => rfl) n)) (hM n (by omega))
  apply count_split
  intro z hit ne
  exact different_masks score f (fun _ => rfl) n (List.ofFn z.1)
    (inv (n, f (List.ofFn z.1), List.ofFn z.2)) (List.length_ofFn) hit ne

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4

