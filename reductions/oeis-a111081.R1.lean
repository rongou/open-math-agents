import OMAStatements.S_oeis_a111081
import Mathlib

/-!
# Growth and letter counts in alternating Kolakoski generations

Credit: @sturdy4days

Benoît Cloitre's OEIS A111081 asks for a positive limiting constant after
rescaling lengths by powers of 3/2. The two sufficient conditions below separate
uniform discrepancy estimates on short test words from cancellation of the signed
imbalances of the actual generations. The connection with the seed-two prefixes
in OEIS A042942 keeps the initial-letter and index conventions of A111081.
Sources: https://oeis.org/A111081 and https://oeis.org/A042942
-/

namespace OMA.R_oeis_a111081_R1
open OMA.S_oeis_a111081 Filter Topology

/-- A square-summable discrepancy bound on twelve seed words and all starting letters. -/
def H1 : Prop :=
  ∃ e : ℕ → ℝ, (∀ d, 0 ≤ e d) ∧ Summable (fun d => e d ^ 2) ∧
    ∀ (d : ℕ) (w : List ℕ), (∀ a ∈ w, a = 1 ∨ a = 2) → 2 ≤ w.length → w.length ≤ 3 →
      ∀ ss : List Bool, ss.length = d →
        let v := ss.foldl (fun q s => OMA.S_oeis_a111081.expand (if s then 2 else 1) q) w
        |(v.count 2 : ℝ) - (v.count 1 : ℝ)| ≤ e d * (v.length : ℝ)

/-- Ordered convergence of the signed relative excess of twos in the actual generations. -/
def H2 : Prop :=
  let b (k : ℕ) : ℝ := (((generation k).count 2 : ℝ) - ((generation k).count 1 : ℝ)) /
    (3 * ((generation k).length : ℝ))
  ∃ x : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range n, b k) atTop (𝓝 x)

end OMA.R_oeis_a111081_R1

namespace KolakoskiTest
open OMA.S_oeis_a111081

private theorem expand_join (s : Bool) (u v : List ℕ) :
    ∃ t : Bool, expand (if s then 2 else 1) (u ++ v) =
      expand (if s then 2 else 1) u ++ expand (if t then 2 else 1) v := by
  induction u generalizing s with
  | nil => exact ⟨s,rfl⟩
  | cons a u ih =>
    obtain ⟨t, h⟩ := ih (!s)
    refine ⟨t, ?_⟩
    cases s <;> simp [expand,List.append_assoc] at h ⊢ <;> exact h

private theorem fold_join (ss : List Bool) (u v : List ℕ) :
    let step := fun (q : List ℕ) (s : Bool) => expand (if s then 2 else 1) q
    ∃ ts : List Bool, ts.length=ss.length ∧
      ss.foldl step (u++v) = ss.foldl step u ++ ts.foldl step v := by
  dsimp only
  induction ss generalizing u v with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons s ss ih =>
    obtain ⟨t,ht⟩ := expand_join s u v
    obtain ⟨ts,hlen,he⟩ := ih (expand (if s then 2 else 1) u) (expand (if t then 2 else 1) v)
    exact ⟨t::ts,by simp [hlen],by simpa only [List.foldl_cons,ht] using he⟩

/-- A concatenation-stable property at a fixed depth can be tested on the
twelve binary words of lengths two and three. -/
theorem from_small {P : List ℕ → Prop} {d : ℕ}
    (join : ∀ u v, P u → P v → P (u++v))
    (small : ∀ w : List ℕ, (∀ a∈w, a=1 ∨ a=2) → 2 ≤ w.length → w.length ≤ 3 →
      ∀ ss : List Bool, ss.length = d →
        P (ss.foldl (fun q s => expand (if s then 2 else 1) q) w))
    (w : List ℕ) (alphabet : ∀ a∈w, a=1 ∨ a=2) (hw : 2 ≤ w.length)
    (ss : List Bool) (hs : ss.length = d) :
    P (ss.foldl (fun q s => expand (if s then 2 else 1) q) w) := by
  generalize hl : w.length = n at *
  induction n using Nat.strong_induction_on generalizing w ss with
  | h n ih =>
    by_cases short : n ≤ 3
    · exact small w alphabet (by omega) (by omega) ss hs
    · cases w with
      | nil => simp only [List.length_nil] at hl; omega
      | cons x xs =>
        cases xs with
        | nil => simp only [List.length_nil,List.length_cons] at hl; omega
        | cons y rest =>
          have he : rest.length + 2 = n := by simpa using hl
          have tailAlpha : ∀ a∈rest, a=1 ∨ a=2 := fun a ha => alphabet a (by simp [ha])
          have smallAlpha : ∀ a∈[x,y], a=1 ∨ a=2 := by
            intro a ha
            apply alphabet
            simp at ha
            rcases ha with rfl | rfl <;> simp
          obtain ⟨ts,ht,hf⟩ := fold_join ss [x,y] rest
          change P (ss.foldl _ ([x,y]++rest))
          rw [hf]
          apply join
          · exact small [x,y] smallAlpha (by simp) (by simp) ss hs
          · exact ih rest.length (by omega) rest tailAlpha ts (ht.trans hs) rfl (by omega)

private theorem expand_binary {s : ℕ} (w : List ℕ) (hs : s=1 ∨ s=2)
    (hw : ∀ a∈w, a=1 ∨ a=2) : ∀ a∈expand s w, a=1 ∨ a=2 := by
  induction w generalizing s with
  | nil => simp [expand]
  | cons i l ih =>
    intro a ha
    rw [expand,List.mem_append] at ha
    rcases ha with hh | hh
    · exact (List.mem_replicate.mp hh).2 ▸ hs
    · exact ih (by omega) (fun k hk => hw k (by simp [hk])) a hh

theorem generation_binary (k : ℕ) : ∀ a∈generation k, a=1 ∨ a=2 := by
  induction k with
  | zero => simp [generation]
  | succ k ih =>
    rw [generation]
    apply expand_binary _ _ ih
    cases h : (generation k).reverse with
    | nil => simp
    | cons a w =>
      have := ih a (List.mem_reverse.mp (show a∈(generation k).reverse by simp [h]))
      simp only [List.headD_cons]
      omega

/-- A generation obtained after d stages realizes one length-d history. -/
theorem generation_is_fold (k d : ℕ) :
    ∃ ss : List Bool, ss.length=d ∧ generation (k+d) =
      ss.foldl (fun q s => expand (if s then 2 else 1) q) (generation k) := by
  induction d generalizing k with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ d ih =>
    have h : (generation k).reverse.headD 1 = 1 ∨ (generation k).reverse.headD 1 = 2 := by
      cases h : (generation k).reverse with
      | nil => simp
      | cons a w =>
        simpa using generation_binary k a (List.mem_reverse.mp (show a∈(generation k).reverse by simp [h]))
    have gen : ∃ b : Bool, generation (k+1) = expand (if b then 2 else 1) (generation k) := by
      rcases h with h|h
      · exact ⟨true,by rw [generation,h]; rfl⟩
      · exact ⟨false,by rw [generation,h]; rfl⟩
    obtain ⟨s, h₁⟩ := gen
    obtain ⟨ss,h₂,h₃⟩ := ih (k+1)
    exact ⟨s::ss,by simp [h₂],by rw [show k+(d+1)=k+1+d by omega,h₃,List.foldl_cons,←h₁]⟩
end KolakoskiTest

namespace KolakoskiTest
open OMA.S_oeis_a111081

/-- A discrepancy bound certified at one depth holds at every later depth.
Peeling the first expansion preserves the binary alphabet and the minimum
word length. The twelve-word principle applies to all remaining stages. -/
theorem discrepancy_persists {d : ℕ} {ε : ℝ}
    (small : ∀ (w : List ℕ), (∀ a ∈ w, a = 1 ∨ a = 2) → 2 ≤ w.length → w.length ≤ 3 →
      ∀ ss : List Bool, ss.length = d →
        let v := ss.foldl (fun q s => expand (if s then 2 else 1) q) w
        |(v.count 2 : ℝ) - (v.count 1 : ℝ)| ≤ ε * (v.length : ℝ))
    {m : ℕ} (hm : d ≤ m) (w : List ℕ) (hw : ∀ a ∈ w, a = 1 ∨ a = 2) (hlen : 2 ≤ w.length)
    (ss : List Bool) (hs : ss.length = m) :
    let v := ss.foldl (fun q s => expand (if s then 2 else 1) q) w
    |(v.count 2 : ℝ) - (v.count 1 : ℝ)| ≤ ε * (v.length : ℝ) := by
  let P (v : List ℕ) := |(v.count 2 : ℝ) - (v.count 1 : ℝ)| ≤ ε * (v.length : ℝ)
  change P (ss.foldl (fun q s => expand (if s then 2 else 1) q) w)
  have join (u v : List ℕ) (hu : P u) (hv : P v) : P (u ++ v) := by
    simp only [P] at hu hv ⊢
    rw [List.count_append, List.count_append, List.length_append]
    push_cast
    rw [show (u.count 2 : ℝ) + v.count 2 - (u.count 1 + v.count 1) =
        ((u.count 2 : ℝ) - u.count 1) + (v.count 2 - v.count 1) by ring, mul_add]
    exact (abs_add_le _ _).trans (add_le_add hu hv)
  have grows (u : List ℕ) (h : ∀ x ∈ u, x = 1 ∨ x = 2) (s : ℕ) :
      u.length ≤ (expand s u).length := by
    induction u generalizing s with
    | nil => simp [expand]
    | cons a u ih =>
      have h₁ := h a List.mem_cons_self
      have h₂ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (3 - s)
      simp only [List.length_cons, expand, List.length_append, List.length_replicate]
      omega
  induction m, hm using Nat.le_induction generalizing w ss with
  | base => exact from_small join small w hw hlen ss hs
  | succ m hm ih =>
    cases ss with
    | nil => simp at hs
    | cons s ss =>
      simp only [List.foldl_cons]
      apply ih
      · exact expand_binary w (by cases s <;> simp) hw
      · exact hlen.trans (grows w hw _)
      · simpa using hs

end KolakoskiTest

namespace KolakoskiBounds
open OMA.S_oeis_a111081

/- The binary expansion tree has 256 possible eight-level histories for each of its
twelve two- or three-letter inputs. Four-level subtrees are checked separately. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem short_table (w : List ℕ) (hw : ∀ a∈w, a=1 ∨ a=2)
    (lo : 2 ≤ w.length) (hi : w.length ≤ 3) :
    let flag (q : List ℕ) := decide (17*q.length ≤ 38*q.count 2 ∧ 38*q.count 2 ≤ 21*q.length)
    let c := Nat.rec (motive:=fun _ => List ℕ → Bool) flag (fun _ v q => v (expand 1 q) && v (expand 2 q))
    c 8 w = true := by
  let c := Nat.rec (motive:=fun _ => List ℕ → Bool)
    (fun q => decide (17*q.length ≤ 38*q.count 2 ∧ 38*q.count 2 ≤ 21*q.length))
    (fun _ v q => v (expand 1 q) && v (expand 2 q))
  change c 8 w = true
  have cert_step (n : ℕ) (v u t : List ℕ) (hu : expand 1 v = u) (ht : expand 2 v = t)
      (h₀ : c n u = true) (h₁ : c n t = true) : c (n+1) v = true := by
    change (c n (expand 1 v) && c n (expand 2 v)) = true
    simp [hu,ht,h₀,h₁]
  have cert4_0010011 : c 4 [1,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_00100110 : c 4 [1,1,2,1,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_00100110100 : c 4 [1,1,2,1,1,2,2,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0010011010010 : c 4 [1,1,2,1,1,2,2,1,2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0010011010010110 : c 4 [1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_00100110100101100 : c 4 [1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_00100110100101100100 : c 4 [1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0010011010010110110010 : c 4 [1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0010011011 : c 4 [1,1,2,1,1,2,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_00100110110010 : c 4 [1,1,2,1,1,2,2,1,2,2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_00100110110010110 : c 4 [1,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0010011011010011 : c 4 [1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_0010110 : c 4 [1,1,2,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_00101100 : c 4 [1,1,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_001011001 : c 4 [1,1,2,1,2,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_00101100100 : c 4 [1,1,2,1,2,2,1,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0010110010010 : c 4 [1,1,2,1,2,2,1,1,2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_001011001001011 : c 4 [1,1,2,1,2,2,1,1,2,1,1,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_0010110010011 : c 4 [1,1,2,1,2,2,1,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_00101101100 : c 4 [1,1,2,1,2,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_001011011001 : c 4 [1,1,2,1,2,2,1,2,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_0010110110010 : c 4 [1,1,2,1,2,2,1,2,2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_001011011001011 : c 4 [1,1,2,1,2,2,1,2,2,1,1,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_00101101100101101 : c 4 [1,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_00110100 : c 4 [1,1,2,2,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0011010010 : c 4 [1,1,2,2,1,2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0011010010011 : c 4 [1,1,2,2,1,2,1,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_00110100100110 : c 4 [1,1,2,2,1,2,1,1,2,1,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0011010010011011 : c 4 [1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_00110100100110110010 : c 4 [1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_00110100100110110010110 : c 4 [1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0011010010011011010011 : c 4 [1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_0011010010110 : c 4 [1,1,2,2,1,2,1,1,2,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_00110100101100 : c 4 [1,1,2,2,1,2,1,1,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_00110100101100100 : c 4 [1,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0011010010110110010 : c 4 [1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0011011 : c 4 [1,1,2,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_00110110010 : c 4 [1,1,2,2,1,2,2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0011011001011 : c 4 [1,1,2,2,1,2,2,1,1,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_00110110010110 : c 4 [1,1,2,2,1,2,2,1,1,2,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_001101100101101 : c 4 [1,1,2,2,1,2,2,1,1,2,1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_001101100101101100 : c 4 [1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0011011001011011001 : c 4 [1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_001101101 : c 4 [1,1,2,2,1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_00110110100 : c 4 [1,1,2,2,1,2,2,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0011011010011 : c 4 [1,1,2,2,1,2,2,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_00110110100110 : c 4 [1,1,2,2,1,2,2,1,2,1,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_001101101001101100 : c 4 [1,1,2,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_01001 : c 4 [1,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_010010011 : c 4 [1,2,1,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_0100100110 : c 4 [1,2,1,1,2,1,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_01001001101 : c 4 [1,2,1,1,2,1,1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_0100100110100 : c 4 [1,2,1,1,2,1,1,2,2,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_010010011010010 : c 4 [1,2,1,1,2,1,1,2,2,1,2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0100101100 : c 4 [1,2,1,1,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_01001011001 : c 4 [1,2,1,1,2,1,2,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_0100101100100 : c 4 [1,2,1,1,2,1,2,2,1,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_010010110010010 : c 4 [1,2,1,1,2,1,2,2,1,1,2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_01001011001001011 : c 4 [1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_010010110010011 : c 4 [1,2,1,1,2,1,2,2,1,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_0100110 : c 4 [1,2,1,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_01001101100 : c 4 [1,2,1,1,2,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0100110110010 : c 4 [1,2,1,1,2,2,1,2,2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_01001101100100 : c 4 [1,2,1,1,2,2,1,2,2,1,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_01001101100100101100 : c 4 [1,2,1,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0100110110010110 : c 4 [1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_01001101101 : c 4 [1,2,1,1,2,2,1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_0100110110100 : c 4 [1,2,1,1,2,2,1,2,2,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_01001101101001 : c 4 [1,2,1,1,2,2,1,2,2,1,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_01001101101001001101 : c 4 [1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_0100110110100101100 : c 4 [1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0100110110100101100100 : c 4 [1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0110010 : c 4 [1,2,2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_01100100 : c 4 [1,2,2,1,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0110010010 : c 4 [1,2,2,1,1,2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_011001001011 : c 4 [1,2,2,1,1,2,1,1,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_01100100101100 : c 4 [1,2,2,1,1,2,1,1,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_011001001011001 : c 4 [1,2,2,1,1,2,1,1,2,1,2,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_0110010010110010011 : c 4 [1,2,2,1,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_011001011 : c 4 [1,2,2,1,1,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_0110010110 : c 4 [1,2,2,1,1,2,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_01100101101 : c 4 [1,2,2,1,1,2,1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_01100101101100 : c 4 [1,2,2,1,1,2,1,2,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_011001011011001 : c 4 [1,2,2,1,1,2,1,2,2,1,2,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_01101 : c 4 [1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_0110100 : c 4 [1,2,2,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_01101001 : c 4 [1,2,2,1,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_01101001001101 : c 4 [1,2,2,1,2,1,1,2,1,1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_0110100101100 : c 4 [1,2,2,1,2,1,1,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0110100101100100 : c 4 [1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0110100110 : c 4 [1,2,2,1,2,1,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_01101001101100 : c 4 [1,2,2,1,2,1,1,2,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0110100110110010 : c 4 [1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_01101001101100100 : c 4 [1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_01101001101100100101100 : c 4 [1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_0110100110110010110 : c 4 [1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_10010 : c 4 [2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_1001011 : c 4 [2,1,1,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_10010110 : c 4 [2,1,1,2,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_1001011001 : c 4 [2,1,1,2,1,2,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_10010110010011 : c 4 [2,1,1,2,1,2,2,1,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1001011001001101 : c 4 [2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1001011001001101001 : c 4 [2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_10010110010011011 : c 4 [2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_10010110010011011010011 : c 4 [2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1001011010011 : c 4 [2,1,1,2,1,2,2,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1001011010011011 : c 4 [2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_10010110110010 : c 4 [2,1,1,2,1,2,2,1,2,2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_1001101 : c 4 [2,1,1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_100110100 : c 4 [2,1,1,2,2,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_1001101001 : c 4 [2,1,1,2,2,1,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_10011010010 : c 4 [2,1,1,2,2,1,2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_10011010010011 : c 4 [2,1,1,2,2,1,2,1,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_100110100100110 : c 4 [2,1,1,2,2,1,2,1,1,2,1,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_10011011 : c 4 [2,1,1,2,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1001101101 : c 4 [2,1,1,2,2,1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_100110110100 : c 4 [2,1,1,2,2,1,2,2,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_10011011010011 : c 4 [2,1,1,2,2,1,2,2,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_100110110100110 : c 4 [2,1,1,2,2,1,2,2,1,2,1,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_1001101101001101100 : c 4 [2,1,1,2,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_10110 : c 4 [2,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_1011001 : c 4 [2,1,2,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_10110010010 : c 4 [2,1,2,2,1,1,2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_1011001001011 : c 4 [2,1,2,2,1,1,2,1,1,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_10110010010110 : c 4 [2,1,2,2,1,1,2,1,1,2,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_1011001001011010011 : c 4 [2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1011001001011010011011 : c 4 [2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_10110010010110110010 : c 4 [2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_10110010011 : c 4 [2,1,2,2,1,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1011001001101 : c 4 [2,1,2,2,1,1,2,1,1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1011001001101001 : c 4 [2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_10110010011011 : c 4 [2,1,2,2,1,1,2,1,1,2,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_10110010011011010011 : c 4 [2,1,2,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1011010011 : c 4 [2,1,2,2,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_10110100110 : c 4 [2,1,2,2,1,2,1,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_1011010011011 : c 4 [2,1,2,2,1,2,1,1,2,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_101101001101100 : c 4 [2,1,2,2,1,2,1,1,2,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_101101001101101 : c 4 [2,1,2,2,1,2,1,1,2,2,1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_10110100110110100 : c 4 [2,1,2,2,1,2,1,1,2,2,1,2,2,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_101101100 : c 4 [2,1,2,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_1011011001 : c 4 [2,1,2,2,1,2,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_10110110010 : c 4 [2,1,2,2,1,2,2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_1011011001011 : c 4 [2,1,2,2,1,2,2,1,1,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_101101100101101 : c 4 [2,1,2,2,1,2,2,1,1,2,1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1100100 : c 4 [2,2,1,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_110010010 : c 4 [2,2,1,1,2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_11001001011 : c 4 [2,2,1,1,2,1,1,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1100100101100 : c 4 [2,2,1,1,2,1,1,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_11001001011001 : c 4 [2,2,1,1,2,1,1,2,1,2,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_110010010110010011 : c 4 [2,2,1,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_11001001101 : c 4 [2,2,1,1,2,1,1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1100100110100 : c 4 [2,2,1,1,2,1,1,2,2,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_11001001101001 : c 4 [2,2,1,1,2,1,1,2,2,1,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_110010011010010 : c 4 [2,2,1,1,2,1,1,2,2,1,2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_110010011010010011 : c 4 [2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1100100110100100110 : c 4 [2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_11001011 : c 4 [2,2,1,1,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1100101101 : c 4 [2,2,1,1,2,1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1100101101001 : c 4 [2,2,1,1,2,1,2,2,1,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1100101101001001101 : c 4 [2,2,1,1,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_11001011010011 : c 4 [2,2,1,1,2,1,2,2,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_11001011010011011 : c 4 [2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1100101101100 : c 4 [2,2,1,1,2,1,2,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_11001011011001 : c 4 [2,2,1,1,2,1,2,2,1,2,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1100101101100100 : c 4 [2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_1100101101100100101100 : c 4 [2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_11001011011001001101 : c 4 [2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_11001011011001001101001 : c 4 [2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1101001 : c 4 [2,2,1,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_11010010011 : c 4 [2,2,1,2,1,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_110100100110 : c 4 [2,2,1,2,1,1,2,1,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_1101001001101 : c 4 [2,2,1,2,1,1,2,1,1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_110100100110100 : c 4 [2,2,1,2,1,1,2,1,1,2,2,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_11010010011010010 : c 4 [2,2,1,2,1,1,2,1,1,2,2,1,2,1,1,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_11010011 : c 4 [2,2,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_110100110 : c 4 [2,2,1,2,1,1,2,2,1] = true := by dsimp only [c]; decide +kernel

  have cert4_11010011011 : c 4 [2,2,1,2,1,1,2,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1101001101100 : c 4 [2,2,1,2,1,1,2,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_1101001101101 : c 4 [2,2,1,2,1,1,2,2,1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_110100110110100 : c 4 [2,2,1,2,1,1,2,2,1,2,2,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_1101100 : c 4 [2,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_11011001 : c 4 [2,2,1,2,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1101100100 : c 4 [2,2,1,2,2,1,1,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_1101100100101100 : c 4 [2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1] = true := by dsimp only [c]; decide +kernel

  have cert4_11011001001101 : c 4 [2,2,1,2,2,1,1,2,1,1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_11011001001101001 : c 4 [2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_11011001011 : c 4 [2,2,1,2,2,1,1,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1101100101101 : c 4 [2,2,1,2,2,1,1,2,1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1101100101101001 : c 4 [2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_1101100101101001001101 : c 4 [2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2] = true := by dsimp only [c]; decide +kernel

  have cert4_11011001011010011 : c 4 [2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert4_11011001011010011011 : c 4 [2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2] = true := by dsimp only [c]; decide +kernel

  have cert5_0010 : c 5 [1,1,2,1] = true := cert_step 4 [1,1,2,1] [1,2,1,1,2] [2,1,2,2,1] (by decide) (by decide) cert4_01001 cert4_10110

  have cert5_0010011 : c 5 [1,1,2,1,1,2,2] = true := cert_step 4 [1,1,2,1,1,2,2] [1,2,1,1,2,1,2,2,1,1] [2,1,2,2,1,2,1,1,2,2] (by decide) (by decide) cert4_0100101100 cert4_1011010011

  have cert5_00100110 : c 5 [1,1,2,1,1,2,2,1] = true := cert_step 4 [1,1,2,1,1,2,2,1] [1,2,1,1,2,1,2,2,1,1,2] [2,1,2,2,1,2,1,1,2,2,1] (by decide) (by decide) cert4_01001011001 cert4_10110100110

  have cert5_001001101 : c 5 [1,1,2,1,1,2,2,1,2] = true := cert_step 4 [1,1,2,1,1,2,2,1,2] [1,2,1,1,2,1,2,2,1,1,2,1,1] [2,1,2,2,1,2,1,1,2,2,1,2,2] (by decide) (by decide) cert4_0100101100100 cert4_1011010011011

  have cert5_00100110100 : c 5 [1,1,2,1,1,2,2,1,2,1,1] = true := cert_step 4 [1,1,2,1,1,2,2,1,2,1,1] [1,2,1,1,2,1,2,2,1,1,2,1,1,2,1] [2,1,2,2,1,2,1,1,2,2,1,2,2,1,2] (by decide) (by decide) cert4_010010110010010 cert4_101101001101101

  have cert5_001001101001 : c 5 [1,1,2,1,1,2,2,1,2,1,1,2] = true := cert_step 4 [1,1,2,1,1,2,2,1,2,1,1,2] [1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2] [2,1,2,2,1,2,1,1,2,2,1,2,2,1,2,1,1] (by decide) (by decide) cert4_01001011001001011 cert4_10110100110110100

  have cert5_0010011011 : c 5 [1,1,2,1,1,2,2,1,2,2] = true := cert_step 4 [1,1,2,1,1,2,2,1,2,2] [1,2,1,1,2,1,2,2,1,1,2,1,1,2,2] [2,1,2,2,1,2,1,1,2,2,1,2,2,1,1] (by decide) (by decide) cert4_010010110010011 cert4_101101001101100

  have cert5_001011 : c 5 [1,1,2,1,2,2] = true := cert_step 4 [1,1,2,1,2,2] [1,2,1,1,2,1,1,2,2] [2,1,2,2,1,2,2,1,1] (by decide) (by decide) cert4_010010011 cert4_101101100

  have cert5_0010110 : c 5 [1,1,2,1,2,2,1] = true := cert_step 4 [1,1,2,1,2,2,1] [1,2,1,1,2,1,1,2,2,1] [2,1,2,2,1,2,2,1,1,2] (by decide) (by decide) cert4_0100100110 cert4_1011011001

  have cert5_00101100 : c 5 [1,1,2,1,2,2,1,1] = true := cert_step 4 [1,1,2,1,2,2,1,1] [1,2,1,1,2,1,1,2,2,1,2] [2,1,2,2,1,2,2,1,1,2,1] (by decide) (by decide) cert4_01001001101 cert4_10110110010

  have cert5_001011001 : c 5 [1,1,2,1,2,2,1,1,2] = true := cert_step 4 [1,1,2,1,2,2,1,1,2] [1,2,1,1,2,1,1,2,2,1,2,1,1] [2,1,2,2,1,2,2,1,1,2,1,2,2] (by decide) (by decide) cert4_0100100110100 cert4_1011011001011

  have cert5_00101100100 : c 5 [1,1,2,1,2,2,1,1,2,1,1] = true := cert_step 4 [1,1,2,1,2,2,1,1,2,1,1] [1,2,1,1,2,1,1,2,2,1,2,1,1,2,1] [2,1,2,2,1,2,2,1,1,2,1,2,2,1,2] (by decide) (by decide) cert4_010010011010010 cert4_101101100101101

  have cert5_00110 : c 5 [1,1,2,2,1] = true := cert_step 4 [1,1,2,2,1] [1,2,1,1,2,2,1] [2,1,2,2,1,1,2] (by decide) (by decide) cert4_0100110 cert4_1011001

  have cert5_00110100 : c 5 [1,1,2,2,1,2,1,1] = true := cert_step 4 [1,1,2,2,1,2,1,1] [1,2,1,1,2,2,1,2,2,1,2] [2,1,2,2,1,1,2,1,1,2,1] (by decide) (by decide) cert4_01001101101 cert4_10110010010

  have cert5_001101001 : c 5 [1,1,2,2,1,2,1,1,2] = true := cert_step 4 [1,1,2,2,1,2,1,1,2] [1,2,1,1,2,2,1,2,2,1,2,1,1] [2,1,2,2,1,1,2,1,1,2,1,2,2] (by decide) (by decide) cert4_0100110110100 cert4_1011001001011

  have cert5_0011010010 : c 5 [1,1,2,2,1,2,1,1,2,1] = true := cert_step 4 [1,1,2,2,1,2,1,1,2,1] [1,2,1,1,2,2,1,2,2,1,2,1,1,2] [2,1,2,2,1,1,2,1,1,2,1,2,2,1] (by decide) (by decide) cert4_01001101101001 cert4_10110010010110

  have cert5_0011010010011 : c 5 [1,1,2,2,1,2,1,1,2,1,1,2,2] = true := cert_step 4 [1,1,2,2,1,2,1,1,2,1,1,2,2] [1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1] [2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,1,1,2,2] (by decide) (by decide) cert4_0100110110100101100 cert4_1011001001011010011

  have cert5_001101001001101 : c 5 [1,1,2,2,1,2,1,1,2,1,1,2,2,1,2] = true := cert_step 4 [1,1,2,2,1,2,1,1,2,1,1,2,2,1,2] [1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1] [2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2] (by decide) (by decide) cert4_0100110110100101100100 cert4_1011001001011010011011

  have cert5_00110100101100 : c 5 [1,1,2,2,1,2,1,1,2,1,2,2,1,1] = true := cert_step 4 [1,1,2,2,1,2,1,1,2,1,2,2,1,1] [1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2] [2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1] (by decide) (by decide) cert4_01001101101001001101 cert4_10110010010110110010

  have cert5_0011011 : c 5 [1,1,2,2,1,2,2] = true := cert_step 4 [1,1,2,2,1,2,2] [1,2,1,1,2,2,1,2,2,1,1] [2,1,2,2,1,1,2,1,1,2,2] (by decide) (by decide) cert4_01001101100 cert4_10110010011

  have cert5_001101100 : c 5 [1,1,2,2,1,2,2,1,1] = true := cert_step 4 [1,1,2,2,1,2,2,1,1] [1,2,1,1,2,2,1,2,2,1,1,2,1] [2,1,2,2,1,1,2,1,1,2,2,1,2] (by decide) (by decide) cert4_0100110110010 cert4_1011001001101

  have cert5_00110110010 : c 5 [1,1,2,2,1,2,2,1,1,2,1] = true := cert_step 4 [1,1,2,2,1,2,2,1,1,2,1] [1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1] [2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2] (by decide) (by decide) cert4_0100110110010110 cert4_1011001001101001

  have cert5_001101101 : c 5 [1,1,2,2,1,2,2,1,2] = true := cert_step 4 [1,1,2,2,1,2,2,1,2] [1,2,1,1,2,2,1,2,2,1,1,2,1,1] [2,1,2,2,1,1,2,1,1,2,2,1,2,2] (by decide) (by decide) cert4_01001101100100 cert4_10110010011011

  have cert5_0011011010011 : c 5 [1,1,2,2,1,2,2,1,2,1,1,2,2] = true := cert_step 4 [1,1,2,2,1,2,2,1,2,1,1,2,2] [1,2,1,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1] [2,1,2,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,2] (by decide) (by decide) cert4_01001101100100101100 cert4_10110010011011010011

  have cert5_0100 : c 5 [1,2,1,1] = true := cert_step 4 [1,2,1,1] [1,2,2,1,2] [2,1,1,2,1] (by decide) (by decide) cert4_01101 cert4_10010

  have cert5_01001 : c 5 [1,2,1,1,2] = true := cert_step 4 [1,2,1,1,2] [1,2,2,1,2,1,1] [2,1,1,2,1,2,2] (by decide) (by decide) cert4_0110100 cert4_1001011

  have cert5_010010 : c 5 [1,2,1,1,2,1] = true := cert_step 4 [1,2,1,1,2,1] [1,2,2,1,2,1,1,2] [2,1,1,2,1,2,2,1] (by decide) (by decide) cert4_01101001 cert4_10010110

  have cert5_010010011 : c 5 [1,2,1,1,2,1,1,2,2] = true := cert_step 4 [1,2,1,1,2,1,1,2,2] [1,2,2,1,2,1,1,2,1,2,2,1,1] [2,1,1,2,1,2,2,1,2,1,1,2,2] (by decide) (by decide) cert4_0110100101100 cert4_1001011010011

  have cert5_01001001101 : c 5 [1,2,1,1,2,1,1,2,2,1,2] = true := cert_step 4 [1,2,1,1,2,1,1,2,2,1,2] [1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1] [2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2] (by decide) (by decide) cert4_0110100101100100 cert4_1001011010011011

  have cert5_0100101100 : c 5 [1,2,1,1,2,1,2,2,1,1] = true := cert_step 4 [1,2,1,1,2,1,2,2,1,1] [1,2,2,1,2,1,1,2,1,1,2,2,1,2] [2,1,1,2,1,2,2,1,2,2,1,1,2,1] (by decide) (by decide) cert4_01101001001101 cert4_10010110110010

  have cert5_0100110 : c 5 [1,2,1,1,2,2,1] = true := cert_step 4 [1,2,1,1,2,2,1] [1,2,2,1,2,1,1,2,2,1] [2,1,1,2,1,2,2,1,1,2] (by decide) (by decide) cert4_0110100110 cert4_1001011001

  have cert5_010011011 : c 5 [1,2,1,1,2,2,1,2,2] = true := cert_step 4 [1,2,1,1,2,2,1,2,2] [1,2,2,1,2,1,1,2,2,1,2,2,1,1] [2,1,1,2,1,2,2,1,1,2,1,1,2,2] (by decide) (by decide) cert4_01101001101100 cert4_10010110010011

  have cert5_01001101100 : c 5 [1,2,1,1,2,2,1,2,2,1,1] = true := cert_step 4 [1,2,1,1,2,2,1,2,2,1,1] [1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1] [2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2] (by decide) (by decide) cert4_0110100110110010 cert4_1001011001001101

  have cert5_0100110110010 : c 5 [1,2,1,1,2,2,1,2,2,1,1,2,1] = true := cert_step 4 [1,2,1,1,2,2,1,2,2,1,1,2,1] [1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1] [2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2] (by decide) (by decide) cert4_0110100110110010110 cert4_1001011001001101001

  have cert5_01001101101 : c 5 [1,2,1,1,2,2,1,2,2,1,2] = true := cert_step 4 [1,2,1,1,2,2,1,2,2,1,2] [1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,1] [2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,2] (by decide) (by decide) cert4_01101001101100100 cert4_10010110010011011

  have cert5_010011011010011 : c 5 [1,2,1,1,2,2,1,2,2,1,2,1,1,2,2] = true := cert_step 4 [1,2,1,1,2,2,1,2,2,1,2,1,1,2,2] [1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1] [2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,2] (by decide) (by decide) cert4_01101001101100100101100 cert4_10010110010011011010011

  have cert5_01100 : c 5 [1,2,2,1,1] = true := cert_step 4 [1,2,2,1,1] [1,2,2,1,1,2,1] [2,1,1,2,2,1,2] (by decide) (by decide) cert4_0110010 cert4_1001101

  have cert5_011001 : c 5 [1,2,2,1,1,2] = true := cert_step 4 [1,2,2,1,1,2] [1,2,2,1,1,2,1,2,2] [2,1,1,2,2,1,2,1,1] (by decide) (by decide) cert4_011001011 cert4_100110100

  have cert5_0110010 : c 5 [1,2,2,1,1,2,1] = true := cert_step 4 [1,2,2,1,1,2,1] [1,2,2,1,1,2,1,2,2,1] [2,1,1,2,2,1,2,1,1,2] (by decide) (by decide) cert4_0110010110 cert4_1001101001

  have cert5_01100100 : c 5 [1,2,2,1,1,2,1,1] = true := cert_step 4 [1,2,2,1,1,2,1,1] [1,2,2,1,1,2,1,2,2,1,2] [2,1,1,2,2,1,2,1,1,2,1] (by decide) (by decide) cert4_01100101101 cert4_10011010010

  have cert5_011001011 : c 5 [1,2,2,1,1,2,1,2,2] = true := cert_step 4 [1,2,2,1,1,2,1,2,2] [1,2,2,1,1,2,1,2,2,1,2,2,1,1] [2,1,1,2,2,1,2,1,1,2,1,1,2,2] (by decide) (by decide) cert4_01100101101100 cert4_10011010010011

  have cert5_0110010110 : c 5 [1,2,2,1,1,2,1,2,2,1] = true := cert_step 4 [1,2,2,1,1,2,1,2,2,1] [1,2,2,1,1,2,1,2,2,1,2,2,1,1,2] [2,1,1,2,2,1,2,1,1,2,1,1,2,2,1] (by decide) (by decide) cert4_011001011011001 cert4_100110100100110

  have cert5_01101 : c 5 [1,2,2,1,2] = true := cert_step 4 [1,2,2,1,2] [1,2,2,1,1,2,1,1] [2,1,1,2,2,1,2,2] (by decide) (by decide) cert4_01100100 cert4_10011011

  have cert5_0110100 : c 5 [1,2,2,1,2,1,1] = true := cert_step 4 [1,2,2,1,2,1,1] [1,2,2,1,1,2,1,1,2,1] [2,1,1,2,2,1,2,2,1,2] (by decide) (by decide) cert4_0110010010 cert4_1001101101

  have cert5_01101001 : c 5 [1,2,2,1,2,1,1,2] = true := cert_step 4 [1,2,2,1,2,1,1,2] [1,2,2,1,1,2,1,1,2,1,2,2] [2,1,1,2,2,1,2,2,1,2,1,1] (by decide) (by decide) cert4_011001001011 cert4_100110110100

  have cert5_011010011 : c 5 [1,2,2,1,2,1,1,2,2] = true := cert_step 4 [1,2,2,1,2,1,1,2,2] [1,2,2,1,1,2,1,1,2,1,2,2,1,1] [2,1,1,2,2,1,2,2,1,2,1,1,2,2] (by decide) (by decide) cert4_01100100101100 cert4_10011011010011

  have cert5_0110100110 : c 5 [1,2,2,1,2,1,1,2,2,1] = true := cert_step 4 [1,2,2,1,2,1,1,2,2,1] [1,2,2,1,1,2,1,1,2,1,2,2,1,1,2] [2,1,1,2,2,1,2,2,1,2,1,1,2,2,1] (by decide) (by decide) cert4_011001001011001 cert4_100110110100110

  have cert5_011010011011 : c 5 [1,2,2,1,2,1,1,2,2,1,2,2] = true := cert_step 4 [1,2,2,1,2,1,1,2,2,1,2,2] [1,2,2,1,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2] [2,1,1,2,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1] (by decide) (by decide) cert4_0110010010110010011 cert4_1001101101001101100

  have cert5_10010 : c 5 [2,1,1,2,1] = true := cert_step 4 [2,1,1,2,1] [1,1,2,1,2,2,1] [2,2,1,2,1,1,2] (by decide) (by decide) cert4_0010110 cert4_1101001

  have cert5_1001011 : c 5 [2,1,1,2,1,2,2] = true := cert_step 4 [2,1,1,2,1,2,2] [1,1,2,1,2,2,1,2,2,1,1] [2,2,1,2,1,1,2,1,1,2,2] (by decide) (by decide) cert4_00101101100 cert4_11010010011

  have cert5_10010110 : c 5 [2,1,1,2,1,2,2,1] = true := cert_step 4 [2,1,1,2,1,2,2,1] [1,1,2,1,2,2,1,2,2,1,1,2] [2,2,1,2,1,1,2,1,1,2,2,1] (by decide) (by decide) cert4_001011011001 cert4_110100100110

  have cert5_100101100 : c 5 [2,1,1,2,1,2,2,1,1] = true := cert_step 4 [2,1,1,2,1,2,2,1,1] [1,1,2,1,2,2,1,2,2,1,1,2,1] [2,2,1,2,1,1,2,1,1,2,2,1,2] (by decide) (by decide) cert4_0010110110010 cert4_1101001001101

  have cert5_1001011001 : c 5 [2,1,1,2,1,2,2,1,1,2] = true := cert_step 4 [2,1,1,2,1,2,2,1,1,2] [1,1,2,1,2,2,1,2,2,1,1,2,1,2,2] [2,2,1,2,1,1,2,1,1,2,2,1,2,1,1] (by decide) (by decide) cert4_001011011001011 cert4_110100100110100

  have cert5_100101100100 : c 5 [2,1,1,2,1,2,2,1,1,2,1,1] = true := cert_step 4 [2,1,1,2,1,2,2,1,1,2,1,1] [1,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2] [2,2,1,2,1,1,2,1,1,2,2,1,2,1,1,2,1] (by decide) (by decide) cert4_00101101100101101 cert4_11010010011010010

  have cert5_10011 : c 5 [2,1,1,2,2] = true := cert_step 4 [2,1,1,2,2] [1,1,2,1,2,2,1,1] [2,2,1,2,1,1,2,2] (by decide) (by decide) cert4_00101100 cert4_11010011

  have cert5_100110 : c 5 [2,1,1,2,2,1] = true := cert_step 4 [2,1,1,2,2,1] [1,1,2,1,2,2,1,1,2] [2,2,1,2,1,1,2,2,1] (by decide) (by decide) cert4_001011001 cert4_110100110

  have cert5_1001101 : c 5 [2,1,1,2,2,1,2] = true := cert_step 4 [2,1,1,2,2,1,2] [1,1,2,1,2,2,1,1,2,1,1] [2,2,1,2,1,1,2,2,1,2,2] (by decide) (by decide) cert4_00101100100 cert4_11010011011

  have cert5_100110100 : c 5 [2,1,1,2,2,1,2,1,1] = true := cert_step 4 [2,1,1,2,2,1,2,1,1] [1,1,2,1,2,2,1,1,2,1,1,2,1] [2,2,1,2,1,1,2,2,1,2,2,1,2] (by decide) (by decide) cert4_0010110010010 cert4_1101001101101

  have cert5_1001101001 : c 5 [2,1,1,2,2,1,2,1,1,2] = true := cert_step 4 [2,1,1,2,2,1,2,1,1,2] [1,1,2,1,2,2,1,1,2,1,1,2,1,2,2] [2,2,1,2,1,1,2,2,1,2,2,1,2,1,1] (by decide) (by decide) cert4_001011001001011 cert4_110100110110100

  have cert5_10011011 : c 5 [2,1,1,2,2,1,2,2] = true := cert_step 4 [2,1,1,2,2,1,2,2] [1,1,2,1,2,2,1,1,2,1,1,2,2] [2,2,1,2,1,1,2,2,1,2,2,1,1] (by decide) (by decide) cert4_0010110010011 cert4_1101001101100

  have cert5_1011 : c 5 [2,1,2,2] = true := cert_step 4 [2,1,2,2] [1,1,2,1,1,2,2] [2,2,1,2,2,1,1] (by decide) (by decide) cert4_0010011 cert4_1101100

  have cert5_10110 : c 5 [2,1,2,2,1] = true := cert_step 4 [2,1,2,2,1] [1,1,2,1,1,2,2,1] [2,2,1,2,2,1,1,2] (by decide) (by decide) cert4_00100110 cert4_11011001

  have cert5_1011001 : c 5 [2,1,2,2,1,1,2] = true := cert_step 4 [2,1,2,2,1,1,2] [1,1,2,1,1,2,2,1,2,1,1] [2,2,1,2,2,1,1,2,1,2,2] (by decide) (by decide) cert4_00100110100 cert4_11011001011

  have cert5_101100100 : c 5 [2,1,2,2,1,1,2,1,1] = true := cert_step 4 [2,1,2,2,1,1,2,1,1] [1,1,2,1,1,2,2,1,2,1,1,2,1] [2,2,1,2,2,1,1,2,1,2,2,1,2] (by decide) (by decide) cert4_0010011010010 cert4_1101100101101

  have cert5_10110010010 : c 5 [2,1,2,2,1,1,2,1,1,2,1] = true := cert_step 4 [2,1,2,2,1,1,2,1,1,2,1] [1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1] [2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2] (by decide) (by decide) cert4_0010011010010110 cert4_1101100101101001

  have cert5_101100100101100 : c 5 [2,1,2,2,1,1,2,1,1,2,1,2,2,1,1] = true := cert_step 4 [2,1,2,2,1,1,2,1,1,2,1,2,2,1,1] [1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1] [2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2] (by decide) (by decide) cert4_0010011010010110110010 cert4_1101100101101001001101

  have cert5_10110010011 : c 5 [2,1,2,2,1,1,2,1,1,2,2] = true := cert_step 4 [2,1,2,2,1,1,2,1,1,2,2] [1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,1] [2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2] (by decide) (by decide) cert4_00100110100101100 cert4_11011001011010011

  have cert5_1011001001101 : c 5 [2,1,2,2,1,1,2,1,1,2,2,1,2] = true := cert_step 4 [2,1,2,2,1,1,2,1,1,2,2,1,2] [1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1] [2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2] (by decide) (by decide) cert4_00100110100101100100 cert4_11011001011010011011

  have cert5_101101 : c 5 [2,1,2,2,1,2] = true := cert_step 4 [2,1,2,2,1,2] [1,1,2,1,1,2,2,1,2,2] [2,2,1,2,2,1,1,2,1,1] (by decide) (by decide) cert4_0010011011 cert4_1101100100

  have cert5_1011010011 : c 5 [2,1,2,2,1,2,1,1,2,2] = true := cert_step 4 [2,1,2,2,1,2,1,1,2,2] [1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,2] [2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1] (by decide) (by decide) cert4_0010011011010011 cert4_1101100100101100

  have cert5_101101100 : c 5 [2,1,2,2,1,2,2,1,1] = true := cert_step 4 [2,1,2,2,1,2,2,1,1] [1,1,2,1,1,2,2,1,2,2,1,1,2,1] [2,2,1,2,2,1,1,2,1,1,2,2,1,2] (by decide) (by decide) cert4_00100110110010 cert4_11011001001101

  have cert5_10110110010 : c 5 [2,1,2,2,1,2,2,1,1,2,1] = true := cert_step 4 [2,1,2,2,1,2,2,1,1,2,1] [1,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1] [2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2] (by decide) (by decide) cert4_00100110110010110 cert4_11011001001101001

  have cert5_11001 : c 5 [2,2,1,1,2] = true := cert_step 4 [2,2,1,1,2] [1,1,2,2,1,2,1,1] [2,2,1,1,2,1,2,2] (by decide) (by decide) cert4_00110100 cert4_11001011

  have cert5_1100100 : c 5 [2,2,1,1,2,1,1] = true := cert_step 4 [2,2,1,1,2,1,1] [1,1,2,2,1,2,1,1,2,1] [2,2,1,1,2,1,2,2,1,2] (by decide) (by decide) cert4_0011010010 cert4_1100101101

  have cert5_110010010 : c 5 [2,2,1,1,2,1,1,2,1] = true := cert_step 4 [2,2,1,1,2,1,1,2,1] [1,1,2,2,1,2,1,1,2,1,2,2,1] [2,2,1,1,2,1,2,2,1,2,1,1,2] (by decide) (by decide) cert4_0011010010110 cert4_1100101101001

  have cert5_1100100101100 : c 5 [2,2,1,1,2,1,1,2,1,2,2,1,1] = true := cert_step 4 [2,2,1,1,2,1,1,2,1,2,2,1,1] [1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1] [2,2,1,1,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2] (by decide) (by decide) cert4_0011010010110110010 cert4_1100101101001001101

  have cert5_110010011 : c 5 [2,2,1,1,2,1,1,2,2] = true := cert_step 4 [2,2,1,1,2,1,1,2,2] [1,1,2,2,1,2,1,1,2,1,2,2,1,1] [2,2,1,1,2,1,2,2,1,2,1,1,2,2] (by decide) (by decide) cert4_00110100101100 cert4_11001011010011

  have cert5_11001001101 : c 5 [2,2,1,1,2,1,1,2,2,1,2] = true := cert_step 4 [2,2,1,1,2,1,1,2,2,1,2] [1,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1] [2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2] (by decide) (by decide) cert4_00110100101100100 cert4_11001011010011011

  have cert5_11001011 : c 5 [2,2,1,1,2,1,2,2] = true := cert_step 4 [2,2,1,1,2,1,2,2] [1,1,2,2,1,2,1,1,2,1,1,2,2] [2,2,1,1,2,1,2,2,1,2,2,1,1] (by decide) (by decide) cert4_0011010010011 cert4_1100101101100

  have cert5_110010110 : c 5 [2,2,1,1,2,1,2,2,1] = true := cert_step 4 [2,2,1,1,2,1,2,2,1] [1,1,2,2,1,2,1,1,2,1,1,2,2,1] [2,2,1,1,2,1,2,2,1,2,2,1,1,2] (by decide) (by decide) cert4_00110100100110 cert4_11001011011001

  have cert5_1100101101 : c 5 [2,2,1,1,2,1,2,2,1,2] = true := cert_step 4 [2,2,1,1,2,1,2,2,1,2] [1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2] [2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1] (by decide) (by decide) cert4_0011010010011011 cert4_1100101101100100

  have cert5_11001011010011 : c 5 [2,2,1,1,2,1,2,2,1,2,1,1,2,2] = true := cert_step 4 [2,2,1,1,2,1,2,2,1,2,1,1,2,2] [1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,2] [2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1] (by decide) (by decide) cert4_0011010010011011010011 cert4_1100101101100100101100

  have cert5_1100101101100 : c 5 [2,2,1,1,2,1,2,2,1,2,2,1,1] = true := cert_step 4 [2,2,1,1,2,1,2,2,1,2,2,1,1] [1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,1,2,1] [2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2] (by decide) (by decide) cert4_00110100100110110010 cert4_11001011011001001101

  have cert5_110010110110010 : c 5 [2,2,1,1,2,1,2,2,1,2,2,1,1,2,1] = true := cert_step 4 [2,2,1,1,2,1,2,2,1,2,2,1,1,2,1] [1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1] [2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2] (by decide) (by decide) cert4_00110100100110110010110 cert4_11001011011001001101001

  have cert5_1101 : c 5 [2,2,1,2] = true := cert_step 4 [2,2,1,2] [1,1,2,2,1,2,2] [2,2,1,1,2,1,1] (by decide) (by decide) cert4_0011011 cert4_1100100

  have cert5_110100 : c 5 [2,2,1,2,1,1] = true := cert_step 4 [2,2,1,2,1,1] [1,1,2,2,1,2,2,1,2] [2,2,1,1,2,1,1,2,1] (by decide) (by decide) cert4_001101101 cert4_110010010

  have cert5_1101001 : c 5 [2,2,1,2,1,1,2] = true := cert_step 4 [2,2,1,2,1,1,2] [1,1,2,2,1,2,2,1,2,1,1] [2,2,1,1,2,1,1,2,1,2,2] (by decide) (by decide) cert4_00110110100 cert4_11001001011

  have cert5_11010011 : c 5 [2,2,1,2,1,1,2,2] = true := cert_step 4 [2,2,1,2,1,1,2,2] [1,1,2,2,1,2,2,1,2,1,1,2,2] [2,2,1,1,2,1,1,2,1,2,2,1,1] (by decide) (by decide) cert4_0011011010011 cert4_1100100101100

  have cert5_110100110 : c 5 [2,2,1,2,1,1,2,2,1] = true := cert_step 4 [2,2,1,2,1,1,2,2,1] [1,1,2,2,1,2,2,1,2,1,1,2,2,1] [2,2,1,1,2,1,1,2,1,2,2,1,1,2] (by decide) (by decide) cert4_00110110100110 cert4_11001001011001

  have cert5_11010011011 : c 5 [2,2,1,2,1,1,2,2,1,2,2] = true := cert_step 4 [2,2,1,2,1,1,2,2,1,2,2] [1,1,2,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1] [2,2,1,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2] (by decide) (by decide) cert4_001101101001101100 cert4_110010010110010011

  have cert5_1101100 : c 5 [2,2,1,2,2,1,1] = true := cert_step 4 [2,2,1,2,2,1,1] [1,1,2,2,1,2,2,1,1,2,1] [2,2,1,1,2,1,1,2,2,1,2] (by decide) (by decide) cert4_00110110010 cert4_11001001101

  have cert5_11011001 : c 5 [2,2,1,2,2,1,1,2] = true := cert_step 4 [2,2,1,2,2,1,1,2] [1,1,2,2,1,2,2,1,1,2,1,2,2] [2,2,1,1,2,1,1,2,2,1,2,1,1] (by decide) (by decide) cert4_0011011001011 cert4_1100100110100

  have cert5_110110010 : c 5 [2,2,1,2,2,1,1,2,1] = true := cert_step 4 [2,2,1,2,2,1,1,2,1] [1,1,2,2,1,2,2,1,1,2,1,2,2,1] [2,2,1,1,2,1,1,2,2,1,2,1,1,2] (by decide) (by decide) cert4_00110110010110 cert4_11001001101001

  have cert5_1101100100 : c 5 [2,2,1,2,2,1,1,2,1,1] = true := cert_step 4 [2,2,1,2,2,1,1,2,1,1] [1,1,2,2,1,2,2,1,1,2,1,2,2,1,2] [2,2,1,1,2,1,1,2,2,1,2,1,1,2,1] (by decide) (by decide) cert4_001101100101101 cert4_110010011010010

  have cert5_11011001011 : c 5 [2,2,1,2,2,1,1,2,1,2,2] = true := cert_step 4 [2,2,1,2,2,1,1,2,1,2,2] [1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,1] [2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2] (by decide) (by decide) cert4_001101100101101100 cert4_110010011010010011

  have cert5_110110010110 : c 5 [2,2,1,2,2,1,1,2,1,2,2,1] = true := cert_step 4 [2,2,1,2,2,1,1,2,1,2,2,1] [1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,1,2] [2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1] (by decide) (by decide) cert4_0011011001011011001 cert4_1100100110100100110

  have cert6_001 : c 6 [1,1,2] = true := cert_step 5 [1,1,2] [1,2,1,1] [2,1,2,2] (by decide) (by decide) cert5_0100 cert5_1011

  have cert6_0010 : c 6 [1,1,2,1] = true := cert_step 5 [1,1,2,1] [1,2,1,1,2] [2,1,2,2,1] (by decide) (by decide) cert5_01001 cert5_10110

  have cert6_00100 : c 6 [1,1,2,1,1] = true := cert_step 5 [1,1,2,1,1] [1,2,1,1,2,1] [2,1,2,2,1,2] (by decide) (by decide) cert5_010010 cert5_101101

  have cert6_0010011 : c 6 [1,1,2,1,1,2,2] = true := cert_step 5 [1,1,2,1,1,2,2] [1,2,1,1,2,1,2,2,1,1] [2,1,2,2,1,2,1,1,2,2] (by decide) (by decide) cert5_0100101100 cert5_1011010011

  have cert6_001011 : c 6 [1,1,2,1,2,2] = true := cert_step 5 [1,1,2,1,2,2] [1,2,1,1,2,1,1,2,2] [2,1,2,2,1,2,2,1,1] (by decide) (by decide) cert5_010010011 cert5_101101100

  have cert6_00101100 : c 6 [1,1,2,1,2,2,1,1] = true := cert_step 5 [1,1,2,1,2,2,1,1] [1,2,1,1,2,1,1,2,2,1,2] [2,1,2,2,1,2,2,1,1,2,1] (by decide) (by decide) cert5_01001001101 cert5_10110110010

  have cert6_00110 : c 6 [1,1,2,2,1] = true := cert_step 5 [1,1,2,2,1] [1,2,1,1,2,2,1] [2,1,2,2,1,1,2] (by decide) (by decide) cert5_0100110 cert5_1011001

  have cert6_001101 : c 6 [1,1,2,2,1,2] = true := cert_step 5 [1,1,2,2,1,2] [1,2,1,1,2,2,1,2,2] [2,1,2,2,1,1,2,1,1] (by decide) (by decide) cert5_010011011 cert5_101100100

  have cert6_00110100 : c 6 [1,1,2,2,1,2,1,1] = true := cert_step 5 [1,1,2,2,1,2,1,1] [1,2,1,1,2,2,1,2,2,1,2] [2,1,2,2,1,1,2,1,1,2,1] (by decide) (by decide) cert5_01001101101 cert5_10110010010

  have cert6_0011010011 : c 6 [1,1,2,2,1,2,1,1,2,2] = true := cert_step 5 [1,1,2,2,1,2,1,1,2,2] [1,2,1,1,2,2,1,2,2,1,2,1,1,2,2] [2,1,2,2,1,1,2,1,1,2,1,2,2,1,1] (by decide) (by decide) cert5_010011011010011 cert5_101100100101100

  have cert6_0011011 : c 6 [1,1,2,2,1,2,2] = true := cert_step 5 [1,1,2,2,1,2,2] [1,2,1,1,2,2,1,2,2,1,1] [2,1,2,2,1,1,2,1,1,2,2] (by decide) (by decide) cert5_01001101100 cert5_10110010011

  have cert6_001101100 : c 6 [1,1,2,2,1,2,2,1,1] = true := cert_step 5 [1,1,2,2,1,2,2,1,1] [1,2,1,1,2,2,1,2,2,1,1,2,1] [2,1,2,2,1,1,2,1,1,2,2,1,2] (by decide) (by decide) cert5_0100110110010 cert5_1011001001101

  have cert6_0100 : c 6 [1,2,1,1] = true := cert_step 5 [1,2,1,1] [1,2,2,1,2] [2,1,1,2,1] (by decide) (by decide) cert5_01101 cert5_10010

  have cert6_01001 : c 6 [1,2,1,1,2] = true := cert_step 5 [1,2,1,1,2] [1,2,2,1,2,1,1] [2,1,1,2,1,2,2] (by decide) (by decide) cert5_0110100 cert5_1001011

  have cert6_010010 : c 6 [1,2,1,1,2,1] = true := cert_step 5 [1,2,1,1,2,1] [1,2,2,1,2,1,1,2] [2,1,1,2,1,2,2,1] (by decide) (by decide) cert5_01101001 cert5_10010110

  have cert6_010011 : c 6 [1,2,1,1,2,2] = true := cert_step 5 [1,2,1,1,2,2] [1,2,2,1,2,1,1,2,2] [2,1,1,2,1,2,2,1,1] (by decide) (by decide) cert5_011010011 cert5_100101100

  have cert6_0100110 : c 6 [1,2,1,1,2,2,1] = true := cert_step 5 [1,2,1,1,2,2,1] [1,2,2,1,2,1,1,2,2,1] [2,1,1,2,1,2,2,1,1,2] (by decide) (by decide) cert5_0110100110 cert5_1001011001

  have cert6_01001101 : c 6 [1,2,1,1,2,2,1,2] = true := cert_step 5 [1,2,1,1,2,2,1,2] [1,2,2,1,2,1,1,2,2,1,2,2] [2,1,1,2,1,2,2,1,1,2,1,1] (by decide) (by decide) cert5_011010011011 cert5_100101100100

  have cert6_011 : c 6 [1,2,2] = true := cert_step 5 [1,2,2] [1,2,2,1,1] [2,1,1,2,2] (by decide) (by decide) cert5_01100 cert5_10011

  have cert6_0110 : c 6 [1,2,2,1] = true := cert_step 5 [1,2,2,1] [1,2,2,1,1,2] [2,1,1,2,2,1] (by decide) (by decide) cert5_011001 cert5_100110

  have cert6_01100 : c 6 [1,2,2,1,1] = true := cert_step 5 [1,2,2,1,1] [1,2,2,1,1,2,1] [2,1,1,2,2,1,2] (by decide) (by decide) cert5_0110010 cert5_1001101

  have cert6_011001 : c 6 [1,2,2,1,1,2] = true := cert_step 5 [1,2,2,1,1,2] [1,2,2,1,1,2,1,2,2] [2,1,1,2,2,1,2,1,1] (by decide) (by decide) cert5_011001011 cert5_100110100

  have cert6_0110010 : c 6 [1,2,2,1,1,2,1] = true := cert_step 5 [1,2,2,1,1,2,1] [1,2,2,1,1,2,1,2,2,1] [2,1,1,2,2,1,2,1,1,2] (by decide) (by decide) cert5_0110010110 cert5_1001101001

  have cert6_01101 : c 6 [1,2,2,1,2] = true := cert_step 5 [1,2,2,1,2] [1,2,2,1,1,2,1,1] [2,1,1,2,2,1,2,2] (by decide) (by decide) cert5_01100100 cert5_10011011

  have cert6_100 : c 6 [2,1,1] = true := cert_step 5 [2,1,1] [1,1,2,1] [2,2,1,2] (by decide) (by decide) cert5_0010 cert5_1101

  have cert6_1001 : c 6 [2,1,1,2] = true := cert_step 5 [2,1,1,2] [1,1,2,1,2,2] [2,2,1,2,1,1] (by decide) (by decide) cert5_001011 cert5_110100

  have cert6_10010 : c 6 [2,1,1,2,1] = true := cert_step 5 [2,1,1,2,1] [1,1,2,1,2,2,1] [2,2,1,2,1,1,2] (by decide) (by decide) cert5_0010110 cert5_1101001

  have cert6_10011 : c 6 [2,1,1,2,2] = true := cert_step 5 [2,1,1,2,2] [1,1,2,1,2,2,1,1] [2,2,1,2,1,1,2,2] (by decide) (by decide) cert5_00101100 cert5_11010011

  have cert6_100110 : c 6 [2,1,1,2,2,1] = true := cert_step 5 [2,1,1,2,2,1] [1,1,2,1,2,2,1,1,2] [2,2,1,2,1,1,2,2,1] (by decide) (by decide) cert5_001011001 cert5_110100110

  have cert6_1001101 : c 6 [2,1,1,2,2,1,2] = true := cert_step 5 [2,1,1,2,2,1,2] [1,1,2,1,2,2,1,1,2,1,1] [2,2,1,2,1,1,2,2,1,2,2] (by decide) (by decide) cert5_00101100100 cert5_11010011011

  have cert6_1011 : c 6 [2,1,2,2] = true := cert_step 5 [2,1,2,2] [1,1,2,1,1,2,2] [2,2,1,2,2,1,1] (by decide) (by decide) cert5_0010011 cert5_1101100

  have cert6_10110 : c 6 [2,1,2,2,1] = true := cert_step 5 [2,1,2,2,1] [1,1,2,1,1,2,2,1] [2,2,1,2,2,1,1,2] (by decide) (by decide) cert5_00100110 cert5_11011001

  have cert6_101100 : c 6 [2,1,2,2,1,1] = true := cert_step 5 [2,1,2,2,1,1] [1,1,2,1,1,2,2,1,2] [2,2,1,2,2,1,1,2,1] (by decide) (by decide) cert5_001001101 cert5_110110010

  have cert6_1011001 : c 6 [2,1,2,2,1,1,2] = true := cert_step 5 [2,1,2,2,1,1,2] [1,1,2,1,1,2,2,1,2,1,1] [2,2,1,2,2,1,1,2,1,2,2] (by decide) (by decide) cert5_00100110100 cert5_11011001011

  have cert6_10110010 : c 6 [2,1,2,2,1,1,2,1] = true := cert_step 5 [2,1,2,2,1,1,2,1] [1,1,2,1,1,2,2,1,2,1,1,2] [2,2,1,2,2,1,1,2,1,2,2,1] (by decide) (by decide) cert5_001001101001 cert5_110110010110

  have cert6_101101 : c 6 [2,1,2,2,1,2] = true := cert_step 5 [2,1,2,2,1,2] [1,1,2,1,1,2,2,1,2,2] [2,2,1,2,2,1,1,2,1,1] (by decide) (by decide) cert5_0010011011 cert5_1101100100

  have cert6_110 : c 6 [2,2,1] = true := cert_step 5 [2,2,1] [1,1,2,2,1] [2,2,1,1,2] (by decide) (by decide) cert5_00110 cert5_11001

  have cert6_11001 : c 6 [2,2,1,1,2] = true := cert_step 5 [2,2,1,1,2] [1,1,2,2,1,2,1,1] [2,2,1,1,2,1,2,2] (by decide) (by decide) cert5_00110100 cert5_11001011

  have cert6_110010 : c 6 [2,2,1,1,2,1] = true := cert_step 5 [2,2,1,1,2,1] [1,1,2,2,1,2,1,1,2] [2,2,1,1,2,1,2,2,1] (by decide) (by decide) cert5_001101001 cert5_110010110

  have cert6_1100100 : c 6 [2,2,1,1,2,1,1] = true := cert_step 5 [2,2,1,1,2,1,1] [1,1,2,2,1,2,1,1,2,1] [2,2,1,1,2,1,2,2,1,2] (by decide) (by decide) cert5_0011010010 cert5_1100101101

  have cert6_110010011 : c 6 [2,2,1,1,2,1,1,2,2] = true := cert_step 5 [2,2,1,1,2,1,1,2,2] [1,1,2,2,1,2,1,1,2,1,2,2,1,1] [2,2,1,1,2,1,2,2,1,2,1,1,2,2] (by decide) (by decide) cert5_00110100101100 cert5_11001011010011

  have cert6_11001011 : c 6 [2,2,1,1,2,1,2,2] = true := cert_step 5 [2,2,1,1,2,1,2,2] [1,1,2,2,1,2,1,1,2,1,1,2,2] [2,2,1,1,2,1,2,2,1,2,2,1,1] (by decide) (by decide) cert5_0011010010011 cert5_1100101101100

  have cert6_1100101100 : c 6 [2,2,1,1,2,1,2,2,1,1] = true := cert_step 5 [2,2,1,1,2,1,2,2,1,1] [1,1,2,2,1,2,1,1,2,1,1,2,2,1,2] [2,2,1,1,2,1,2,2,1,2,2,1,1,2,1] (by decide) (by decide) cert5_001101001001101 cert5_110010110110010

  have cert6_1101 : c 6 [2,2,1,2] = true := cert_step 5 [2,2,1,2] [1,1,2,2,1,2,2] [2,2,1,1,2,1,1] (by decide) (by decide) cert5_0011011 cert5_1100100

  have cert6_110100 : c 6 [2,2,1,2,1,1] = true := cert_step 5 [2,2,1,2,1,1] [1,1,2,2,1,2,2,1,2] [2,2,1,1,2,1,1,2,1] (by decide) (by decide) cert5_001101101 cert5_110010010

  have cert6_11010011 : c 6 [2,2,1,2,1,1,2,2] = true := cert_step 5 [2,2,1,2,1,1,2,2] [1,1,2,2,1,2,2,1,2,1,1,2,2] [2,2,1,1,2,1,1,2,1,2,2,1,1] (by decide) (by decide) cert5_0011011010011 cert5_1100100101100

  have cert6_11011 : c 6 [2,2,1,2,2] = true := cert_step 5 [2,2,1,2,2] [1,1,2,2,1,2,2,1,1] [2,2,1,1,2,1,1,2,2] (by decide) (by decide) cert5_001101100 cert5_110010011

  have cert6_1101100 : c 6 [2,2,1,2,2,1,1] = true := cert_step 5 [2,2,1,2,2,1,1] [1,1,2,2,1,2,2,1,1,2,1] [2,2,1,1,2,1,1,2,2,1,2] (by decide) (by decide) cert5_00110110010 cert5_11001001101

  have cert7_001 : c 7 [1,1,2] = true := cert_step 6 [1,1,2] [1,2,1,1] [2,1,2,2] (by decide) (by decide) cert6_0100 cert6_1011

  have cert7_0010 : c 7 [1,1,2,1] = true := cert_step 6 [1,1,2,1] [1,2,1,1,2] [2,1,2,2,1] (by decide) (by decide) cert6_01001 cert6_10110

  have cert7_00100 : c 7 [1,1,2,1,1] = true := cert_step 6 [1,1,2,1,1] [1,2,1,1,2,1] [2,1,2,2,1,2] (by decide) (by decide) cert6_010010 cert6_101101

  have cert7_0011 : c 7 [1,1,2,2] = true := cert_step 6 [1,1,2,2] [1,2,1,1,2,2] [2,1,2,2,1,1] (by decide) (by decide) cert6_010011 cert6_101100

  have cert7_00110 : c 7 [1,1,2,2,1] = true := cert_step 6 [1,1,2,2,1] [1,2,1,1,2,2,1] [2,1,2,2,1,1,2] (by decide) (by decide) cert6_0100110 cert6_1011001

  have cert7_001100 : c 7 [1,1,2,2,1,1] = true := cert_step 6 [1,1,2,2,1,1] [1,2,1,1,2,2,1,2] [2,1,2,2,1,1,2,1] (by decide) (by decide) cert6_01001101 cert6_10110010

  have cert7_01 : c 7 [1,2] = true := cert_step 6 [1,2] [1,2,2] [2,1,1] (by decide) (by decide) cert6_011 cert6_100

  have cert7_010 : c 7 [1,2,1] = true := cert_step 6 [1,2,1] [1,2,2,1] [2,1,1,2] (by decide) (by decide) cert6_0110 cert6_1001

  have cert7_0100 : c 7 [1,2,1,1] = true := cert_step 6 [1,2,1,1] [1,2,2,1,2] [2,1,1,2,1] (by decide) (by decide) cert6_01101 cert6_10010

  have cert7_011 : c 7 [1,2,2] = true := cert_step 6 [1,2,2] [1,2,2,1,1] [2,1,1,2,2] (by decide) (by decide) cert6_01100 cert6_10011

  have cert7_0110 : c 7 [1,2,2,1] = true := cert_step 6 [1,2,2,1] [1,2,2,1,1,2] [2,1,1,2,2,1] (by decide) (by decide) cert6_011001 cert6_100110

  have cert7_01100 : c 7 [1,2,2,1,1] = true := cert_step 6 [1,2,2,1,1] [1,2,2,1,1,2,1] [2,1,1,2,2,1,2] (by decide) (by decide) cert6_0110010 cert6_1001101

  have cert7_10 : c 7 [2,1] = true := cert_step 6 [2,1] [1,1,2] [2,2,1] (by decide) (by decide) cert6_001 cert6_110

  have cert7_100 : c 7 [2,1,1] = true := cert_step 6 [2,1,1] [1,1,2,1] [2,2,1,2] (by decide) (by decide) cert6_0010 cert6_1101

  have cert7_1001 : c 7 [2,1,1,2] = true := cert_step 6 [2,1,1,2] [1,1,2,1,2,2] [2,2,1,2,1,1] (by decide) (by decide) cert6_001011 cert6_110100

  have cert7_10011 : c 7 [2,1,1,2,2] = true := cert_step 6 [2,1,1,2,2] [1,1,2,1,2,2,1,1] [2,2,1,2,1,1,2,2] (by decide) (by decide) cert6_00101100 cert6_11010011

  have cert7_101 : c 7 [2,1,2] = true := cert_step 6 [2,1,2] [1,1,2,1,1] [2,2,1,2,2] (by decide) (by decide) cert6_00100 cert6_11011

  have cert7_1011 : c 7 [2,1,2,2] = true := cert_step 6 [2,1,2,2] [1,1,2,1,1,2,2] [2,2,1,2,2,1,1] (by decide) (by decide) cert6_0010011 cert6_1101100

  have cert7_110 : c 7 [2,2,1] = true := cert_step 6 [2,2,1] [1,1,2,2,1] [2,2,1,1,2] (by decide) (by decide) cert6_00110 cert6_11001

  have cert7_1100 : c 7 [2,2,1,1] = true := cert_step 6 [2,2,1,1] [1,1,2,2,1,2] [2,2,1,1,2,1] (by decide) (by decide) cert6_001101 cert6_110010

  have cert7_11001 : c 7 [2,2,1,1,2] = true := cert_step 6 [2,2,1,1,2] [1,1,2,2,1,2,1,1] [2,2,1,1,2,1,2,2] (by decide) (by decide) cert6_00110100 cert6_11001011

  have cert7_110011 : c 7 [2,2,1,1,2,2] = true := cert_step 6 [2,2,1,1,2,2] [1,1,2,2,1,2,1,1,2,2] [2,2,1,1,2,1,2,2,1,1] (by decide) (by decide) cert6_0011010011 cert6_1100101100

  have cert7_1101 : c 7 [2,2,1,2] = true := cert_step 6 [2,2,1,2] [1,1,2,2,1,2,2] [2,2,1,1,2,1,1] (by decide) (by decide) cert6_0011011 cert6_1100100

  have cert7_11011 : c 7 [2,2,1,2,2] = true := cert_step 6 [2,2,1,2,2] [1,1,2,2,1,2,2,1,1] [2,2,1,1,2,1,1,2,2] (by decide) (by decide) cert6_001101100 cert6_110010011

  have table11 : c 8 [1,1] = true := cert_step 7 [1,1] [1,2] [2,1] (by decide) (by decide) cert7_01 cert7_10

  have table111 : c 8 [1,1,1] = true := cert_step 7 [1,1,1] [1,2,1] [2,1,2] (by decide) (by decide) cert7_010 cert7_101

  have table112 : c 8 [1,1,2] = true := cert_step 7 [1,1,2] [1,2,1,1] [2,1,2,2] (by decide) (by decide) cert7_0100 cert7_1011

  have table12 : c 8 [1,2] = true := cert_step 7 [1,2] [1,2,2] [2,1,1] (by decide) (by decide) cert7_011 cert7_100

  have table121 : c 8 [1,2,1] = true := cert_step 7 [1,2,1] [1,2,2,1] [2,1,1,2] (by decide) (by decide) cert7_0110 cert7_1001

  have table122 : c 8 [1,2,2] = true := cert_step 7 [1,2,2] [1,2,2,1,1] [2,1,1,2,2] (by decide) (by decide) cert7_01100 cert7_10011

  have table21 : c 8 [2,1] = true := cert_step 7 [2,1] [1,1,2] [2,2,1] (by decide) (by decide) cert7_001 cert7_110

  have table211 : c 8 [2,1,1] = true := cert_step 7 [2,1,1] [1,1,2,1] [2,2,1,2] (by decide) (by decide) cert7_0010 cert7_1101

  have table212 : c 8 [2,1,2] = true := cert_step 7 [2,1,2] [1,1,2,1,1] [2,2,1,2,2] (by decide) (by decide) cert7_00100 cert7_11011

  have table22 : c 8 [2,2] = true := cert_step 7 [2,2] [1,1,2,2] [2,2,1,1] (by decide) (by decide) cert7_0011 cert7_1100

  have table221 : c 8 [2,2,1] = true := cert_step 7 [2,2,1] [1,1,2,2,1] [2,2,1,1,2] (by decide) (by decide) cert7_00110 cert7_11001

  have table222 : c 8 [2,2,2] = true := cert_step 7 [2,2,2] [1,1,2,2,1,1] [2,2,1,1,2,2] (by decide) (by decide) cert7_001100 cert7_110011
  obtain ⟨x, y, rest, rfl⟩ : ∃ x y rest, w=x::y::rest := by
    cases w with
    | nil => simp at lo
    | cons x rem =>
      cases rem with
      | nil => simp at lo
      | cons y rest => exact ⟨x,y,rest,rfl⟩
  have hx := hw x (by simp)
  have hy := hw y (by simp)
  cases rest with
  | nil =>
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact table11
    · exact table12
    · exact table21
    · exact table22
  | cons z rem =>
    have endw : rem=[] := by apply List.length_eq_zero_iff.mp; simp at hi; omega
    subst rem
    have hz := hw z (by simp)
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl
    · exact table111
    · exact table112
    · exact table121
    · exact table122
    · exact table211
    · exact table212
    · exact table221
    · exact table222

/-- The density of twos after eight expansions lies between 17/38 and 21/38
for every binary input word of length at least two and every starting-letter history. -/
theorem eight (w : List ℕ) (hw : ∀ a∈w, a=1 ∨ a=2) (long : 2 ≤ w.length)
    (ss : List Bool) (hs : ss.length = 8) :
    let v := ss.foldl (fun q s => expand (if s then 2 else 1) q) w
    17*v.length ≤ 38*v.count 2 ∧ 38*v.count 2 ≤ 21*v.length := by
  let P := fun v : List ℕ => 17*v.length ≤ 38*v.count 2 ∧ 38*v.count 2 ≤ 21*v.length
  let c := Nat.rec (motive:=fun _ => List ℕ → Bool)
    (fun q => decide (17*q.length ≤ 38*q.count 2 ∧ 38*q.count 2 ≤ 21*q.length))
    (fun _ v q => v (expand 1 q) && v (expand 2 q))
  have follow (v : List ℕ) (ts : List Bool) (h : c ts.length v = true) :
      P (ts.foldl (fun q s => expand (if s then 2 else 1) q) v) := by
    induction ts generalizing v with
    | nil => exact of_decide_eq_true h
    | cons t ts ih =>
      change (c ts.length (expand 1 v) && c ts.length (expand 2 v)) = true at h
      rw [Bool.and_eq_true] at h
      cases t
      · exact ih _ h.1
      · exact ih _ h.2
  apply KolakoskiTest.from_small (P:=P) (d:=8) _ _ w hw long ss hs
  · intro u v hu hv
    dsimp [P] at *
    simp only [List.length_append,List.count_append,Nat.mul_add]
    exact ⟨Nat.add_le_add hu.1 hv.1,Nat.add_le_add hu.2 hv.2⟩
  · intro v hv hlo hhi ts ht
    apply follow
    rw [ht]
    exact short_table v hv hlo hhi

end KolakoskiBounds

namespace KolakoskiBounds
open OMA.S_oeis_a111081

/-- Bounds on the number of twos and on two successive lengths of the registered
generations. The first statement applies after eight expansions of a word of length at least two. -/
theorem generation_bounds (n : ℕ) (hn : 10 ≤ n) :
    (17 * (generation n).length ≤ 38 * (generation n).count 2 ∧
      38 * (generation n).count 2 ≤ 21 * (generation n).length) ∧
    (55 * (generation n).length ≤ 38 * (generation (n+1)).length ∧
      38 * (generation (n+1)).length ≤ 59 * (generation n).length) := by
  have expand_length (s : ℕ) (w : List ℕ) : (expand s w).length = w.sum := by
    induction w generalizing s with
    | nil => rfl
    | cons x xs ih => simp [expand, ih]
  have sum_binary (w : List ℕ) (hw : ∀ x ∈ w, x = 1 ∨ x = 2) :
      w.sum = w.length + w.count 2 := by
    induction w with
    | nil => simp
    | cons x xs ih =>
      have h := ih (fun i hi => hw i (List.mem_cons_of_mem _ hi))
      rcases hw x List.mem_cons_self with rfl|rfl <;> simp [h] <;> omega
  have length_eq (k : ℕ) : (generation (k+1)).length = (generation k).length+(generation k).count 2 :=
    (expand_length _ (generation k)).trans (sum_binary _ (KolakoskiTest.generation_binary k))
  obtain ⟨k,rfl⟩ : ∃ k, n=k+8 := ⟨n-8,by omega⟩
  have mon : Monotone (fun k => (generation k).length) :=
    monotone_nat_of_le_succ (fun j => by rw [length_eq]; omega)
  have large : 2 ≤ (generation k).length :=
    (show 2 ≤ (generation 2).length by decide).trans (mon (by omega : 2≤k))
  obtain ⟨ss,hlen,hword⟩ := KolakoskiTest.generation_is_fold k 8
  have counts := eight (generation k) (KolakoskiTest.generation_binary k) large ss hlen
  dsimp only at counts
  rw [←hword] at counts
  refine ⟨counts,?_⟩
  rw [length_eq (k+8)]
  omega

end KolakoskiBounds

namespace KolakoskiBounds
open OMA.S_oeis_a111081

/-- Both endpoints of the eight-expansion bound are attained, even with the
single starting word [1,2]. The last choice interchanges the two letters. -/
theorem eight_extremes :
    let step := fun (w : List ℕ) (s : Bool) => expand (if s then 2 else 1) w
    let common := [true,false,false,true,true,false,true]
    let lo := (common++[false]).foldl step [1,2]
    let hi := (common++[true]).foldl step [1,2]
    lo.length = 38 ∧ lo.count 2 = 17 ∧ hi.length = 38 ∧ hi.count 2 = 21 := by
  decide +kernel

end KolakoskiBounds

namespace KolakoskiTest
open OMA.S_oeis_a111081

/-- Any square-summable discrepancy envelope on the finite depth tests bounds
the actual tail of relative imbalances: generation two is the test word [1,1]. -/
theorem summable_from_width (hw : ∃ e : ℕ → ℝ, (∀ d, 0 ≤ e d) ∧ Summable (fun d => e d ^ 2) ∧
    ∀ (d : ℕ) (w : List ℕ), (∀ a ∈ w, a = 1 ∨ a = 2) → 2 ≤ w.length → w.length ≤ 3 →
      ∀ ss : List Bool, ss.length = d →
        let v := ss.foldl (fun q s => OMA.S_oeis_a111081.expand (if s then 2 else 1) q) w
        |(v.count 2 : ℝ) - (v.count 1 : ℝ)| ≤ e d * (v.length : ℝ)) :
    Summable (fun k : ℕ => ((((generation k).count 2 : ℝ) - ((generation k).count 1 : ℝ)) /
      (3 * ((generation k).length : ℝ))) ^ 2) := by
  obtain ⟨e,he,hes,htest⟩ := hw
  let b (k : ℕ) : ℝ := (((generation k).count 2 : ℝ) - ((generation k).count 1 : ℝ)) /
    (3 * ((generation k).length : ℝ))
  change Summable (fun k => b k ^ 2)
  apply (summable_nat_add_iff 2).mp
  apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) _ hes
  intro n
  obtain ⟨ss,hss,hgen⟩ := generation_is_fold 2 n
  have hwtest := htest n (generation 2) (generation_binary 2) (by decide) (by decide) ss hss
  dsimp only at hwtest
  rw [← hgen, Nat.add_comm 2 n] at hwtest
  let L : ℝ := (generation (n+2)).length
  let E : ℝ := ((generation (n+2)).count 2 : ℝ) - ((generation (n+2)).count 1 : ℝ)
  change |E| ≤ e n*L at hwtest
  have hL : 0≤L := Nat.cast_nonneg _
  have bound : |b (n+2)| ≤ e n := by
    change |E/(3*L)| ≤ e n
    rcases hL.eq_or_lt with z|pos
    · rw [← z]; simpa using he n
    · rw [abs_div,abs_of_pos (by positivity : 0<3*L),div_le_iff₀ (by positivity)]
      calc
        |E| ≤ e n*L := hwtest
        _ ≤ e n*(3*L) := mul_le_mul_of_nonneg_left (by linarith) (he n)
  exact (sq_abs (b (n+2))) ▸ pow_le_pow_left₀ (abs_nonneg _) bound 2

end KolakoskiTest

namespace Kolakoski

/-- The signed logarithmic correction is quadratic throughout the full range of
relative imbalances of a word in the letters one and two. -/
theorem log_imbalance_bound (x : ℝ) (hx : -(1/3:ℝ) ≤ x) :
    |Real.log (1+x)-x| ≤ (3/2:ℝ)*x^2 := by
  have h : 0<1+x := by linarith
  have hi := Real.log_le_sub_one_of_pos h
  have lo := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at lo
  rw [abs_of_nonpos (by linarith : Real.log (1+x)-x ≤ 0)]
  have u : (1+x)⁻¹-(1:ℝ)+x = x^2/(1+x) := by field_simp; ring
  have e : x^2/(1+x) ≤ (3/2:ℝ)*x^2 := by
    apply (div_le_iff₀ h).mpr
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ x+1/3 by linarith)]
  linarith

end Kolakoski

namespace Kolakoski
open Filter Topology

/-- If the relative imbalances have a finite sum of squares, subtracting the
linear term from the logarithm gives an absolutely summable error. -/
theorem summable_log_error (b : ℕ → ℝ) (lower : ∀ n, -(1/3:ℝ) ≤ b n)
    (square : Summable (fun n => b n^2)) :
    Summable (fun n => Real.log (1+b n)-b n) := by
  apply Summable.of_norm_bounded (square.mul_left (3/2:ℝ))
  intro n
  simpa only [Real.norm_eq_abs] using log_imbalance_bound (b n) (lower n)

/-- Ordered partial sums allow signed cancellations even when their absolute
values are not summable. -/
theorem signed_partial_iff_log (b : ℕ → ℝ) (lower : ∀ n, -(1/3:ℝ) ≤ b n)
    (square : Summable (fun n => b n^2)) :
    (∃ x : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range n, b k) atTop (𝓝 x)) ↔
    (∃ y : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range n, Real.log (1+b k)) atTop (𝓝 y)) := by
  let err := fun k => Real.log (1+b k)-b k
  have he : Tendsto (fun n => ∑ k ∈ Finset.range n, err k) atTop (𝓝 (∑' k, err k)) :=
    (summable_log_error b lower square).hasSum.tendsto_sum_nat
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x + ∑' k, err k,?_⟩
    convert hx.add he using 1
    funext n
    simp [err,Finset.sum_sub_distrib]
  · rintro ⟨y,hy⟩
    refine ⟨y - ∑' k, err k,?_⟩
    convert hy.sub he using 1
    funext n
    simp [err,Finset.sum_sub_distrib]

/-- Exact positive-limit criterion for a positive sequence with consecutive ratio 1+b. -/
theorem log_limit_iff (r b : ℕ → ℝ) (start : 0 < r 0) (lower : ∀ n, -(1/3:ℝ) ≤ b n)
    (step : ∀ n, r (n+1)=r n*(1+b n)) :
    (∃ y : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range n, Real.log (1+b k)) atTop (𝓝 y)) ↔
    (∃ c : ℝ, 0<c ∧ Tendsto r atTop (𝓝 c)) := by
  have hp (n : ℕ) : 0<1+b n := by linarith [lower n]
  have pos (n : ℕ) : 0<r n := by
    induction n with
    | zero => exact start
    | succ n ih => rw [step]; exact mul_pos ih (hp n)
  have lg (n : ℕ) : Real.log (r n) = Real.log (r 0)+∑ k ∈ Finset.range n, Real.log (1+b k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [step,Real.log_mul (pos n).ne' (hp n).ne',ih,Finset.sum_range_succ,add_assoc]
  constructor
  · rintro ⟨y,hy⟩
    have lim := Real.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x:=Real.log (r 0))).add hy)
    refine ⟨Real.exp (Real.log (r 0)+y),Real.exp_pos _,?_⟩
    convert lim using 1
    funext n
    exact (Real.exp_log (pos n)).symm.trans (congrArg Real.exp (lg n))
  · rintro ⟨c,hc,h⟩
    have lim := ((Real.continuousAt_log hc.ne').tendsto.comp h).sub
        (tendsto_const_nhds (x:=Real.log (r 0)))
    refine ⟨Real.log c-Real.log (r 0),?_⟩
    convert lim using 1
    funext n
    change _ = Real.log (r n)-Real.log (r 0)
    rw [lg]
    ring

end Kolakoski

namespace Kolakoski
open Filter Topology

/-- The scale in the registered asymptotic is the positive limit of the normalized lengths. -/
theorem normalized_ratio_iff (l : ℕ → ℝ) :
    (∃ c : ℝ, 0<c ∧ Tendsto (fun n => l n/(3/2:ℝ)^(n+1)) atTop (𝓝 c)) ↔
    (∃ c : ℝ, 0<c ∧ Tendsto (fun n => l n/(c*(3/2:ℝ)^(n+1))) atTop (𝓝 1)) := by
  constructor
  · rintro ⟨c,hc,hl⟩
    have he := hl.div_const c
    rw [div_self hc.ne'] at he
    refine ⟨c,hc,?_⟩
    simpa only [div_div,mul_comm (_^( _+1)) c] using he
  · rintro ⟨c,hc,hl⟩
    have he := hl.mul_const c
    rw [one_mul] at he
    refine ⟨c,hc,?_⟩
    convert he using 1
    funext n
    field_simp

/-- With square-summable relative imbalances, ordinary convergence of their signed
partial sums is both sufficient and necessary for this positive growth asymptotic. -/
theorem signed_criterion (l b : ℕ → ℝ) (positive : 0<l 0)
    (lower : ∀ n, -(1/3:ℝ) ≤ b n)
    (step : ∀ n, l (n+1)=(3/2:ℝ)*l n*(1+b n))
    (square : Summable (fun n => b n^2)) :
    (∃ x : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range n, b k) atTop (𝓝 x)) ↔
    (∃ c : ℝ, 0<c ∧ Tendsto (fun n => l n/(c*(3/2:ℝ)^(n+1))) atTop (𝓝 1)) := by
  let r := fun n => l n/(3/2:ℝ)^(n+1)
  have gt : 0<r 0 := by dsimp [r]; positivity
  have ratio (n : ℕ) : r (n+1)=r n*(1+b n) := by
    dsimp [r]
    rw [step,pow_succ (3/2:ℝ) (n+1)]
    ring
  exact ((signed_partial_iff_log b lower square).trans (log_limit_iff r b gt lower ratio)).trans
    (normalized_ratio_iff l)

end Kolakoski

namespace Kolakoski
open Filter Topology

/-- The logarithmic error controls the square in both directions on the range
of relative imbalances. The square root makes the lower bound elementary. -/
theorem square_le_nine_log_error {x : ℝ} (h : |x| ≤ 1/3) :
    x^2 ≤ 9*(x-Real.log (1+x)) := by
  obtain ⟨hx,hx'⟩ := abs_le.mp h
  have pos : 0<1+x := by linarith
  let u := Real.sqrt (1+x)
  have u0 : 0<u := Real.sqrt_pos.2 pos
  have hsq : u^2=1+x := Real.sq_sqrt pos.le
  have u2 : u≤2 := by nlinarith
  have hlog := Real.log_le_sub_one_of_pos u0
  change Real.log (Real.sqrt (1+x)) ≤ u-1 at hlog
  rw [Real.log_sqrt pos.le] at hlog
  have gap : (u-1)^2 ≤ x-Real.log (1+x) := by nlinarith
  have eq : x=(u-1)*(u+1) := by nlinarith
  calc
    x^2 = (u-1)^2*(u+1)^2 := by conv_lhs => rw [eq, mul_pow]
    _ ≤ (u-1)^2*9 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith [mul_nonneg (show 0 ≤ 2-u by linarith) (show 0 ≤ u+4 by linarith)]
    _ ≤ 9*(x-Real.log (1+x)) := by linarith

/-- Under convergence of the ordinary signed partial sums, the positive product
criterion holds exactly when the sum of squares is finite. -/
theorem log_limit_iff_summable_squares (b : ℕ → ℝ) (bound : ∀ k, |b k| ≤ 1/3)
    (linear : ∃ x : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range n, b k) atTop (𝓝 x)) :
    (∃ y : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range n, Real.log (1+b k)) atTop (𝓝 y)) ↔
      Summable (fun k => b k^2) := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨x,hx⟩ := linear
    let e := fun k => b k-Real.log (1+b k)
    have he (k : ℕ) : 0≤e k := by
      have := square_le_nine_log_error (bound k)
      dsimp [e]
      nlinarith [sq_nonneg (b k)]
    have lim : Tendsto (fun n => ∑ k ∈ Finset.range n, e k) atTop (𝓝 (x-y)) := by
      simpa only [e, Finset.sum_sub_distrib] using (hx.sub hy)
    have ser : Summable e := ⟨x-y,(hasSum_iff_tendsto_nat_of_nonneg he _).mpr lim⟩
    exact Summable.of_nonneg_of_le (fun k => sq_nonneg (b k))
      (fun k => square_le_nine_log_error (bound k)) (ser.mul_left 9)
  · intro sq
    exact (signed_partial_iff_log b (fun k=>(abs_le.mp (bound k)).1) sq).mp linear

end Kolakoski

namespace Kolakoski
open Filter Topology

theorem sharp_criterion (l b : ℕ → ℝ) (positive : 0<l 0)
    (bound : ∀ n, |b n| ≤ 1/3)
    (step : ∀ n, l (n+1)=(3/2:ℝ)*l n*(1+b n))
    (linear : ∃ x : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range n, b k) atTop (𝓝 x)) :
    (∃ c : ℝ, 0<c ∧ Tendsto (fun n => l n/(c*(3/2:ℝ)^(n+1))) atTop (𝓝 1)) ↔
      Summable (fun n => b n^2) := by
  let r := fun n => l n/(3/2:ℝ)^(n+1)
  have pos : 0<r 0 := by dsimp [r]; positivity
  have ratio (n : ℕ) : r (n+1)=r n*(1+b n) := by
    dsimp [r]
    rw [step,pow_succ (3/2:ℝ) (n+1)]
    ring
  exact ((normalized_ratio_iff l).symm.trans
    (log_limit_iff r b pos (fun k => (abs_le.mp (bound k)).1) ratio).symm).trans
    (log_limit_iff_summable_squares b bound linear)
end Kolakoski

namespace A111081Analytic
open Filter Topology OMA.S_oeis_a111081

/-- Once one of the two imbalance conditions holds, the other is equivalent to
the registered positive asymptotic. Partial sums use the actual order of generations. -/
theorem registered_imbalance_tests :
    let b (k : ℕ) : ℝ := (((generation k).count 2 : ℝ) - ((generation k).count 1 : ℝ)) /
      (3 * ((generation k).length : ℝ))
    (Summable (fun k => b k^2) → ((∃ x : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range n, b k) atTop (𝓝 x)) ↔ (type_of% @OMA.S_oeis_a111081.main))) ∧
    ((∃ x : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range n, b k) atTop (𝓝 x)) → ((type_of% @OMA.S_oeis_a111081.main) ↔ Summable (fun k => b k^2))) := by
  let lengths (k : ℕ) := (generation k).length
  let b (k : ℕ) : ℝ := (((generation k).count 2 : ℝ) - ((generation k).count 1 : ℝ)) /
    (3 * (lengths k : ℝ))
  have expand_length (s : ℕ) (w : List ℕ) : (expand s w).length = w.sum := by
    induction w generalizing s with
    | nil => rfl
    | cons x xs ih => simp [expand, ih]

  have expand_binary {s : ℕ} (hs : s = 1 ∨ s = 2) (w : List ℕ) :
      ∀ x ∈ expand s w, x = 1 ∨ x = 2 := by
    induction w generalizing s with
    | nil => simp [expand]
    | cons r w ih =>
      intro x hx
      rw [expand, List.mem_append] at hx
      rcases hx with h | h
      · have := (List.mem_replicate.mp h).2
        exact this ▸ hs
      · exact ih (by omega) x h

  have generation_binary (k : ℕ) : ∀ x ∈ generation k, x = 1 ∨ x = 2 := by
    induction k with
    | zero => simp [generation]
    | succ k ih =>
      rw [generation]
      apply expand_binary
      have hlast : (generation k).reverse.headD 1 = 1 ∨
          (generation k).reverse.headD 1 = 2 := by
        cases h : (generation k).reverse with
        | nil => simp
        | cons x xs =>
          simpa using ih x (List.mem_reverse.mp (show x ∈ (generation k).reverse by simp [h]))
      omega

  have word_counts (w : List ℕ) (hw : ∀ x ∈ w, x = 1 ∨ x = 2) :
      w.length = w.count 1 + w.count 2 ∧ w.sum = w.count 1 + 2 * w.count 2 := by
    induction w with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨hlen, hsum⟩ := ih (fun i hi => hw i (List.mem_cons_of_mem _ hi))
      rcases hw x List.mem_cons_self with rfl | rfl <;>
        simp [hlen, hsum] <;> omega

  have length_eq (k : ℕ) : lengths (k+1) = lengths k + (generation k).count 2 := by
    obtain ⟨hlen, hsum⟩ := word_counts _ (generation_binary k)
    change (expand _ (generation k)).length = (generation k).length + _
    rw [expand_length, hsum, hlen]
    omega

  have lengths_pos (k : ℕ) : 0 < lengths k := by
    induction k with
    | zero => exact Nat.zero_lt_succ _
    | succ k ih => rw [length_eq]; omega

  have b_bound (k : ℕ) : |b k| ≤ 1/3 := by
    have h := (word_counts _ (generation_binary k)).1
    change lengths k = _ at h
    have hh : (lengths k : ℝ) = ((generation k).count 1 : ℝ) + ((generation k).count 2 : ℝ) := by
      exact_mod_cast h
    have len : (0:ℝ) < lengths k := by exact_mod_cast lengths_pos k
    dsimp only [b]
    rw [abs_div, abs_of_pos (by positivity : 0 < 3 * (lengths k:ℝ)), div_le_iff₀ (by positivity),
      abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) ((generation k).count 1),
      Nat.cast_nonneg (α:=ℝ) ((generation k).count 2)]

  have imbalance_ratio (k : ℕ) :
      (lengths (k+1) : ℝ) = (3/2:ℝ)*(lengths k : ℝ)*(1+b k) := by
    have len : (lengths k : ℝ) ≠ 0 := by exact_mod_cast (lengths_pos k).ne'
    have sum := (word_counts _ (generation_binary k)).1
    change lengths k = _ at sum
    have h : (lengths k : ℝ) = ((generation k).count 1 : ℝ) + ((generation k).count 2 : ℝ) := by
      exact_mod_cast sum
    dsimp only [b]
    rw [length_eq, Nat.cast_add]
    field_simp
    linear_combination -h
  have h0 : 0 < (lengths 0 : ℝ) := by exact_mod_cast lengths_pos 0
  constructor
  · intro square
    exact Kolakoski.signed_criterion (fun k => (lengths k:ℝ)) b h0
      (fun k => (abs_le.mp (b_bound k)).1) imbalance_ratio square
  · intro linear
    exact Kolakoski.sharp_criterion (fun k => (lengths k:ℝ)) b h0 b_bound imbalance_ratio linear

theorem registered_signed_iff :
    let b (k : ℕ) : ℝ := (((generation k).count 2 : ℝ) - ((generation k).count 1 : ℝ)) /
      (3 * ((generation k).length : ℝ))
    Summable (fun k => b k^2) →
      ((∃ x : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range n, b k) atTop (𝓝 x)) ↔
        type_of% @OMA.S_oeis_a111081.main) := registered_imbalance_tests.1

theorem registered_square_iff :
    let b (k : ℕ) : ℝ := (((generation k).count 2 : ℝ) - ((generation k).count 1 : ℝ)) /
      (3 * ((generation k).length : ℝ))
    (∃ x : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range n, b k) atTop (𝓝 x)) → ((type_of% @OMA.S_oeis_a111081.main) ↔ Summable (fun k => b k^2)) := registered_imbalance_tests.2

end A111081Analytic

namespace KolakoskiPrefix
open Filter Topology OMA.S_oeis_a111081

/-- A stable first-order filter transfers convergence in both directions. -/
theorem geometric_filter (x y : ℕ → ℝ) (c : ℝ)
    (step : ∀ n, y (n+1) = (2/3:ℝ)*y n + x (n+1)) :
    Tendsto x atTop (𝓝 c) ↔ Tendsto y atTop (𝓝 (3*c)) := by
  constructor
  · intro hx
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hx (ε/6) (by positivity)
    have bound (t : ℕ) :
        |y (N+t)-3*c| ≤ (2/3:ℝ)^t * |y N - 3*c| + ε/2 := by
      induction t with
      | zero => simp; linarith
      | succ t ih =>
        have small := hN (N+t+1) (by omega)
        rw [Real.dist_eq] at small
        have hstep : y (N+(t+1))-3*c =
            (2/3:ℝ)*(y (N+t)-3*c)+(x (N+t+1)-c) := by
          rw [← Nat.add_assoc,step]
          ring
        rw [hstep]
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2/3:ℝ)),pow_succ]
        linarith
    have decay : Tendsto (fun t : ℕ => (2/3:ℝ)^t * |y N-3*c|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2/3:ℝ))
        (by norm_num : (2/3:ℝ) < 1)).mul_const |y N-3*c|
    obtain ⟨T,hT⟩ := Metric.tendsto_atTop.mp decay (ε/2) (by positivity)
    refine ⟨N+T, fun n hn => ?_⟩
    have hsmall := hT (n-N) (by omega)
    rw [Real.dist_eq, sub_zero,abs_of_nonneg (by positivity)] at hsmall
    have hbound := bound (n-N)
    rw [show N+(n-N)=n by omega] at hbound
    rw [Real.dist_eq]
    linarith
  · intro hy
    have h1 := (tendsto_add_atTop_iff_nat (f:=y) 1).mpr hy
    have h2 := h1.sub (hy.const_mul (2/3:ℝ))
    apply (tendsto_add_atTop_iff_nat (f:=x) 1).mp
    convert h2 using 1
    · funext n
      rw [step]
      ring
    · ring_nf

private theorem normalize_scale (s : ℕ → ℝ) (c : ℝ) (hc : c ≠ 0) :
    Tendsto (fun n : ℕ => s n / (c * (3/2:ℝ)^(n+1))) atTop (𝓝 1) ↔
    Tendsto (fun n : ℕ => s n / (3/2:ℝ)^(n+1)) atTop (𝓝 c) := by
  constructor
  · intro h
    have e := h.mul_const c
    rw [one_mul] at e
    convert e using 1
    funext n
    field_simp
  · intro h
    have e := h.div_const c
    rw [div_self hc] at e
    simpa only [div_div,mul_comm (_^(_+1)) c] using e

/-- The registered generations and the classical seed-two growth stages have
equivalent asymptotics, with an exact factor of three in their constants.
The prefix identity is the observation recorded in OEIS A111081, and the
seed-two substitution is the definition of OEIS A042942. -/
theorem stages_and_limits :
    let W (n : ℕ) := Nat.rec [2] (fun _ s => expand 2 s) n
    let K (n : ℕ) := Nat.rec [1,2] (fun _ s => expand 1 s) n
    (∀ n : ℕ, ∃ rest : List ℕ, (List.range (n+1)).flatMap generation = 1::rest ∧
      K n = 1::2::rest ∧ W n = 2::rest) ∧
    (∀ n : ℕ, (W n).length = ∑ k ∈ Finset.range (n+1), (generation k).length) ∧
    (∀ c : ℝ, 0 < c →
      (Tendsto (fun k : ℕ => (generation k).length / (c*(3/2:ℝ)^(k+1))) atTop (𝓝 1) ↔
       Tendsto (fun k : ℕ => (W k).length / ((3*c)*(3/2:ℝ)^(k+1))) atTop (𝓝 1))) := by
  intro seedTwo classical
  let later (n : ℕ) : List ℕ := Nat.rec ([] : List ℕ) (fun k prev => prev ++ generation (k+1)) n
  let after (a : ℕ) (w : List ℕ) := w.foldl (fun b _ => 3-b) a
  have expand_join (a : ℕ) (v w : List ℕ) :
      expand a (v ++ w) = expand a v ++ expand (after a v) w := by
    induction v generalizing a with
    | nil => rfl
    | cons i l ih => simp only [List.cons_append, expand, ih,after,List.append_assoc,List.foldl_cons]

  let alphabet (l : List ℕ) : Prop := ∀ k ∈ l, k = 1 ∨ k = 2

  have after_last (a : ℕ) (w : List ℕ) (hn : w ≠ [])
      (hw : alphabet w) : after a w = 3 - (expand a w).reverse.headD 1 := by
    induction w generalizing a with
    | nil => contradiction
    | cons i l ih =>
      have hi := hw i (by simp)
      by_cases hl : l = []
      · subst l
        rcases hi with rfl | rfl <;> rfl
      · have hwl : alphabet l := fun k hk => hw k (by simp [hk])
        have he : expand (3-a) l ≠ [] := by
          obtain ⟨j,t,rfl⟩ := List.exists_cons_of_ne_nil hl
          rcases hwl j (by simp) with rfl | rfl <;> simp [expand]
        change after (3-a) l = _
        rw [ih _ hl hwl, expand,List.reverse_append]
        cases e : (expand (3-a) l).reverse with
        | nil => exact False.elim (he (by simpa using e))
        | cons j ys => rfl

  have expand_good (a : ℕ) (w : List ℕ) (ha : a=1 ∨ a=2) :
      alphabet (expand a w) := by
    induction w generalizing a with
    | nil => simp [expand,alphabet]
    | cons i l ih =>
      have hc : 3-a=1 ∨ 3-a=2 := by omega
      intro t ht
      rw [expand,List.mem_append] at ht
      rcases ht with h | h
      · rcases List.mem_replicate.mp h with ⟨_,rfl⟩
        exact ha
      · exact ih _ hc _ h

  have expand_nonempty (a : ℕ) (w : List ℕ) (hw : alphabet w) (h : w ≠ []) :
      expand a w ≠ [] := by
    obtain ⟨i,l,rfl⟩ := List.exists_cons_of_ne_nil h
    rcases hw i (by simp) with rfl | rfl <;> simp [expand]

  have last_good (w : List ℕ) (hw : alphabet w) (h : w ≠ []) :
      w.reverse.headD 1 = 1 ∨ w.reverse.headD 1 = 2 := by
    cases e : w.reverse with
    | nil => exact False.elim (h (by simpa using e))
    | cons j l =>
      apply hw
      rw [← List.mem_reverse,e]
      simp

  have generation_good (n : ℕ) : alphabet (generation n) ∧ generation n ≠ [] := by
    induction n with
    | zero => simp [alphabet,generation]
    | succ n ih =>
      obtain ⟨h,g⟩ := ih
      have hh := last_good _ h g
      exact ⟨expand_good _ _ (by omega),expand_nonempty _ _ h g⟩

  have seed_good (n : ℕ) : alphabet (seedTwo n) ∧ seedTwo n ≠ [] := by
    induction n with
    | zero => change alphabet [2] ∧ [2] ≠ []; simp [alphabet]
    | succ n ih => exact ⟨expand_good _ _ (by decide),expand_nonempty _ _ ih.1 ih.2⟩

  have seed_step (n : ℕ) : seedTwo (n+1) = seedTwo n ++ generation (n+1) := by
    induction n with
    | zero => decide
    | succ n ih =>
      change expand 2 (seedTwo (n+1)) = _
      rw [ih,expand_join,after_last _ _ (seed_good n).2 (seed_good n).1]
      change seedTwo (n+1) ++ expand (3 - (seedTwo (n+1)).reverse.headD 1) (generation (n+1)) = _
      conv_rhs => rw [← ih]
      congr 1
      change expand _ _ = expand (3 - (generation (n+1)).reverse.headD 1) _
      rw [ih,List.reverse_append]
      have h := (generation_good (n+1)).2
      cases e : (generation (n+1)).reverse with
      | nil => exact False.elim (h (by simpa using e))
      | cons j ys => rfl

  have seed_eq (n : ℕ) : seedTwo n = 2 :: later n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [seed_step,ih]; rfl

  have classical_eq (n : ℕ) : classical n = 1 :: 2 :: later n := by
    have H (k : ℕ) : classical k = 1 :: seedTwo k := by
      induction k with
      | zero => rfl
      | succ k ih => change expand 1 (classical k) = _; rw [ih]; rfl
    rw [H,seed_eq]

  have seed_length (n : ℕ) :
      (seedTwo n).length = ∑ k ∈ Finset.range (n+1), (generation k).length := by
    induction n with
    | zero => decide
    | succ n ih => rw [seed_step,List.length_append,ih,Finset.sum_range_succ (n := n+1)]

  have classical_length (n : ℕ) :
      (classical n).length = 1 + ∑ k ∈ Finset.range (n+1), (generation k).length := by
    rw [classical_eq,← seed_length,seed_eq]
    simp [Nat.add_comm]

  have cumulative_prefix (n : ℕ) :
      ∃ rest : List ℕ, (List.range (n+1)).flatMap generation = 1 :: rest ∧
        classical n = 1 :: 2 :: rest ∧ seedTwo n = 2 :: rest := by
    refine ⟨later n, ?_, classical_eq n, seed_eq n⟩
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ (n := n+1),List.flatMap_append,ih]; simp [later]

  refine ⟨cumulative_prefix,seed_length,fun c hc => ?_⟩
  apply (normalize_scale _ _ hc.ne').trans
  apply Iff.trans _ (normalize_scale _ _ (by positivity)).symm
  apply geometric_filter
  intro n
  rw [seed_step,List.length_append,Nat.cast_add,pow_succ (3/2:ℝ) (n+1)]
  ring
end KolakoskiPrefix

namespace OMA.R_oeis_a111081_R1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a111081.main := by
  intro width cancellation
  exact (A111081Analytic.registered_signed_iff (KolakoskiTest.summable_from_width width)).mp cancellation

end OMA.R_oeis_a111081_R1
