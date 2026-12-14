import OMAReductions.R_mo_363834_R2

-- Step mo-363834.R2.H1 of Sun's circular adjacent sums conjecture
-- Credit: @lastguru-net

/-!
Prime-order groups, all subset sizes at least three. The parent reduction
by @marbin2050 supplies the small cases. The odd traversal, primitive root
and three-hole argument are from our earlier reduction in PR #268537.

For n = 2k and at least five holes, sort the labels and lift them
periodically to the integers. Interleaving the sorted halves leaves
only a possible collision at the closing edge. If every rotation fails,
all adjacent sums appear in the fine sequence of interleaved sums.
Some distance-two sum must be missing, since otherwise the gap sequence
has a period incompatible with prime order.

Local path replacements around a missed sum force four equal gaps.
Choose a minimum such gap. Matching all shorter gaps pins the missed
sum to the middle of a single fine gap. Longer replacements propagate
the equalities toward that gap from both sides. The exceptional paths
and the final contradiction are checked directly using integer arithmetic.
-/

namespace SunPrime

/-- Two sums spanning the median have the same residue only if their natural
number sums agree, because all such sums lie in an interval of length below p. -/
lemma odd_span {p : ℕ} [NeZero p] {x y u v : ZMod p}
    (h₁ : x.val ≤ v.val) (h₂ : u.val ≤ y.val) (he : x + y = u + v) :
    x.val + y.val = u.val + v.val := by
  have ht := congrArg ZMod.val he
  have hy := y.val_lt
  have hv := v.val_lt
  rcases lt_or_ge (x.val + y.val) p with hxy | hxy
  · rw [ZMod.val_add_of_lt hxy] at ht
    rcases lt_or_ge (u.val + v.val) p with huv | huv
    · rwa [ZMod.val_add_of_lt huv] at ht
    · rw [ZMod.val_add_of_le huv] at ht
      omega
  · rw [ZMod.val_add_of_le hxy] at ht
    rcases lt_or_ge (u.val + v.val) p with huv | huv
    · rw [ZMod.val_add_of_lt huv] at ht
      omega
    · rw [ZMod.val_add_of_le huv] at ht
      omega

/-- The unordered pairs of indices at distances k or k+1 form a chain in the
componentwise order. Every such pair spans index k. -/
lemma odd_pair {p k : ℕ} [NeZero p] {x : Fin (2*k+1) → ZMod p}
    (hx : StrictMono (fun i => (x i).val)) {a b u v : Fin (2*k+1)}
    (hab : a.val + k ≤ b.val ∧ b.val ≤ a.val + k + 1)
    (huv : u.val + k ≤ v.val ∧ v.val ≤ u.val + k + 1)
    (he : x a + x b = x u + x v) : a = u ∧ b = v := by
  have hh := odd_span (hx.monotone (show a ≤ v by omega))
    (hx.monotone (show u ≤ b by omega)) he
  rcases lt_trichotomy a u with hau|hau|hau
  · have hb : b ≤ v := by omega
    exact False.elim ((add_lt_add_of_lt_of_le (hx hau) (hx.monotone hb)).ne hh)
  · subst u
    exact ⟨rfl,hx.injective (Nat.add_left_cancel hh)⟩
  · have hb : v ≤ b := by omega
    exact False.elim ((add_lt_add_of_lt_of_le (hx hau) (hx.monotone hb)).ne hh.symm)

open scoped Fin.CommRing

lemma odd_labels {p k : ℕ} [NeZero p] (hk : 0 < k) (x : Fin (2*k+1) → ZMod p)
    (hx : StrictMono (fun i => (x i).val)) :
    ∃ e : Equiv.Perm (Fin (2*k+1)),
      Function.Injective (fun i => x (e i) + x (e (finRotate _ i))) := by
  let t : Fin (2*k+1) := ⟨k+1, by omega⟩
  have htt : t+t = 1 := by
    apply Fin.ext
    rw [Fin.val_add_eq_ite,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 2*k+1)]
    dsimp [t]
    split <;> omega
  have hi : Function.Injective (fun i => t*i) := by
    intro i j h
    change t*i = t*j at h
    have hh := congrArg (fun z => z + z) h
    simpa only [← add_mul,htt,one_mul] using hh
  let e := Equiv.ofBijective (fun i => t*i)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩)
  let a := fun i => min i (i+t)
  let b := fun i => max i (i+t)
  have he (i : Fin (2*k+1)) : e (finRotate _ i) = e i + t := by
    change t * finRotate _ i = t*i + t
    rw [finRotate_apply,mul_add,mul_one]
  have hsum (i : Fin (2*k+1)) : x i + x (i+t) = x (a i) + x (b i) := by
    rcases le_total i (i+t) with h|h
    · rw [show a i = i from min_eq_left h,show b i = i+t from max_eq_right h]
    · rw [show a i = i+t from min_eq_right h,show b i = i from max_eq_left h,add_comm]
  have hcoord (i : Fin (2*k+1)) :
      ((a i).val = i.val ∧ (b i).val = i.val+k+1) ∨
      ((a i).val+k = i.val ∧ (b i).val = i.val) := by
    have hu := Fin.val_add_eq_ite i t
    change (i+t).val = if 2*k+1 ≤ i.val+(k+1) then i.val+(k+1)-(2*k+1)
      else i.val+(k+1) at hu
    rcases le_total i (i+t) with h|h
    · rw [show a i = i from min_eq_left h,show b i = i+t from max_eq_right h]
      split at hu <;> omega
    · rw [show a i = i+t from min_eq_right h,show b i = i from max_eq_left h]
      split at hu <;> omega
  have hab (i : Fin (2*k+1)) :
      (a i).val+k ≤ (b i).val ∧ (b i).val ≤ (a i).val+k+1 := by
    have := hcoord i
    omega
  refine ⟨e,?_⟩
  intro i j h
  dsimp only at h
  rw [he i, he j, hsum, hsum] at h
  obtain ⟨ha,hb⟩ := odd_pair hx (hab (e i)) (hab (e j)) h
  apply e.injective
  have hi' := hcoord (e i)
  have hj' := hcoord (e j)
  rw [ha,hb] at hi'
  omega

theorem odd_case {G : Type} [AddCommGroup G] [Fintype G]
    (hp : (Fintype.card G).Prime) (A : Finset G) (hn : 7 ≤ A.card)
    (ho : Odd A.card) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  have : Fact (Fintype.card G).Prime := ⟨hp⟩
  have : NeZero (Nat.card G) := ⟨by rw [Nat.card_eq_fintype_card]; exact hp.ne_zero⟩
  let e := (zmodAddCyclicAddEquiv (isAddCyclic_of_prime_card
    (Nat.card_eq_fintype_card (α := G)))).symm
  let : LinearOrder A := LinearOrder.lift' (fun a : A => (e a).val)
    ((ZMod.val_injective _).comp (e.injective.comp Subtype.val_injective))
  obtain ⟨k,hk⟩ := ho
  let s : Fin (2*k+1) ≃o A := Fintype.orderIsoFinOfCardEq A ((Fintype.card_coe A).trans hk)
  obtain ⟨r,hr⟩ := odd_labels (by omega : 0 < k) (fun i => e (s i)) s.strictMono
  rw [hk]
  refine ⟨r.trans s.toEquiv, ?_⟩
  intro i j h
  apply hr
  have h' := congrArg e h
  rw [map_add, map_add] at h'
  exact h'

end SunPrime

namespace SunPrime

/-- Translate the omitted element to zero and cycle through powers of a
generator g of the nonzero residues. Each sum has variable part (1+g)g^i. -/
theorem almost_case {G : Type} [AddCommGroup G] [Fintype G]
    (hp : (Fintype.card G).Prime) (A : Finset G) (hn : 7 ≤ A.card)
    (ho : A.card + 1 = Fintype.card G) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  classical
  have : Fact (Nat.card G).Prime := ⟨by rwa [Nat.card_eq_fintype_card]⟩
  let e := (zmodAddCyclicAddEquiv (isAddCyclic_of_prime_card
    (rfl : Nat.card G = Nat.card G))).symm
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp
    (show Aᶜ.card = 1 by rw [Finset.card_compl]; omega)
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod (Nat.card G))ˣ)
  let g : ZMod (Nat.card G) := u
  have hg : orderOf g = A.card := by
    rw [show g = (u : ZMod (Nat.card G)) from rfl, orderOf_units, hu,
      Nat.card_eq_fintype_card, ZMod.card_units, Nat.card_eq_fintype_card]
    omega
  have hplus : 1 + g ≠ 0 := by
    intro he
    have hne := pow_ne_one_of_lt_orderOf (x := g) (n := 2) (by decide) (by omega)
    rw [← add_eq_zero_iff_neg_eq.mp he] at hne
    exact hne (by ring)
  have hg₀ : g ≠ 0 := u.ne_zero
  have hmem (i : Fin A.card) : e.symm (e m + g^i.val) ∈ A := by
    by_contra h
    have he := Finset.mem_compl.mpr h
    rw [hm, Finset.mem_singleton, e.symm_apply_eq] at he
    exact pow_ne_zero i.val hg₀ (add_left_cancel (he.trans (add_zero _).symm))
  let v : Fin A.card → A := fun i => ⟨e.symm (e m + g^i.val), hmem i⟩
  have hv (i : Fin A.card) : e (v i) = e m + g^i.val := e.apply_symm_apply _
  have unique {i j : Fin A.card} (he : g^i.val = g^j.val) : i = j :=
    Fin.ext (pow_injOn_Iio_orderOf (x := g) (show i.val < orderOf g by rw [hg]; exact i.isLt)
      (show j.val < orderOf g by rw [hg]; exact j.isLt) he)
  have hi : Function.Injective v := by
    intro i j he
    apply unique
    apply add_left_cancel (a := e m)
    rw [← hv, ← hv, he]
  have hrot (i : Fin A.card) : g^(finRotate _ i).val = g^i.val * g := by
    have : NeZero A.card := ⟨by omega⟩
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < A.card)]
    exact (show g^((i.val+1) % A.card) = g^(i.val+1) by
      simpa only [hg] using pow_mod_orderOf g (i.val+1)).trans (pow_succ _ _)
  have hsum (i : Fin A.card) :
      e ((v i : G) + (v (finRotate _ i) : G)) = e m + e m + g^i.val * (1+g) := by
    rw [map_add, hv, hv, hrot]
    ring
  refine ⟨Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi, by rw [Fintype.card_fin, Fintype.card_coe]⟩), ?_⟩
  intro i j he
  apply unique
  apply mul_right_cancel₀ hplus
  apply add_left_cancel (a := e m + e m)
  rw [← hsum, ← hsum]
  exact congrArg e he

end SunPrime

namespace SunPrime

/-- Edges at distances k−1 and k between the two halves form a chain in
the componentwise order. Their sums distinguish the edges even modulo p. -/
lemma even_pair {p k : ℕ} [NeZero p] {x : Fin (2*k) → ZMod p}
    (hx : StrictMono (fun i => (x i).val)) {a b u v : Fin (2*k)}
    (ha : a.val < k) (hb : k ≤ b.val) (hab : a.val + k ≤ b.val + 1) (hba : b.val ≤ a.val + k)
    (hu : u.val < k) (hv : k ≤ v.val) (huv : u.val + k ≤ v.val + 1) (hvu : v.val ≤ u.val + k)
    (he : x a + x b = x u + x v) : a = u ∧ b = v := by
  have hh := odd_span (hx.monotone (show a ≤ v from ha.le.trans hv))
    (hx.monotone (show u ≤ b from hu.le.trans hb)) he
  rcases lt_trichotomy a u with hau|hau|hau
  · have hb' : b ≤ v := by omega
    exact False.elim ((add_lt_add_of_lt_of_le (hx hau) (hx.monotone hb')).ne hh)
  · subst u
    exact ⟨rfl,hx.injective (Nat.add_left_cancel hh)⟩
  · have hb' : v ≤ b := by omega
    exact False.elim ((add_lt_add_of_lt_of_le (hx hau) (hx.monotone hb')).ne hh.symm)

/-- Alternate the two sorted halves, using the hypothesis on the closing edge. -/
theorem even_labels {p k : ℕ} [NeZero p] (hk : 4 ≤ k) (x : Fin (2*k) → ZMod p)
    (hx : StrictMono (fun i => (x i).val))
    (hne : ∀ a b : Fin (2*k), a.val < k → k ≤ b.val → a.val+k ≤ b.val+1 → b.val ≤ a.val+k →
      x ⟨0, by omega⟩ + x ⟨2*k-1, by omega⟩ ≠ x a + x b) :
    ∃ e : Equiv.Perm (Fin (2*k)),
      Function.Injective (fun i => x (e i) + x (e (finRotate _ i))) := by
  let f : Fin (2*k) → Fin (2*k) := fun i =>
    ⟨if i.val % 2 = 0 then i.val / 2 else i.val / 2 + k, by split <;> omega⟩
  have hf (i : Fin (2*k)) :
      (i.val % 2 = 0 ∧ (f i).val = i.val / 2) ∨
      (i.val % 2 = 1 ∧ (f i).val = i.val / 2 + k) := by
    dsimp [f]
    split <;> omega
  have hi : Function.Injective f := by
    intro i j h
    have := hf i
    have := hf j
    omega
  have hc (i : Fin (2*k)) :
      (i.val+1 = 2*k ∧ x (f i) + x (f (finRotate _ i)) = x ⟨0, by omega⟩ + x ⟨2*k-1, by omega⟩) ∨
      (∃ a b : Fin (2*k), a.val < k ∧ k ≤ b.val ∧ a.val+k ≤ b.val+1 ∧ b.val ≤ a.val+k ∧
        a.val+b.val = k+i.val ∧ x (f i) + x (f (finRotate _ i)) = x a + x b) := by
    have : NeZero (2*k) := ⟨by omega⟩
    have hr : (finRotate _ i).val = if i.val+1 < 2*k then i.val+1 else 0 := by
      rw [finRotate_apply, Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2*k)]
      split <;> split <;> omega
    have hfi := hf i
    have hfr := hf (finRotate _ i)
    split at hr
    · right
      by_cases h : i.val % 2 = 0
      · exact ⟨f i, f (finRotate _ i), by omega, by omega, by omega, by omega, by omega, rfl⟩
      · exact ⟨f (finRotate _ i), f i, by omega, by omega, by omega, by omega, by omega,
          add_comm _ _⟩
    · left
      refine ⟨by omega, ?_⟩
      rw [add_comm]
      congr 2 <;> apply Fin.ext <;> dsimp only <;> omega
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩),?_⟩
  intro i j h
  change x (f i) + x (f (finRotate _ i)) = x (f j) + x (f (finRotate _ j)) at h
  rcases hc i with ⟨hi',he⟩ | ⟨a,b,ha,hb,hab,hba,hs,he⟩ <;>
    rcases hc j with ⟨hj',he'⟩ | ⟨u,v,hu,hv,huv,hvu,hs',he'⟩
  · omega
  · exact False.elim (hne u v hu hv huv hvu (he.symm.trans (h.trans he')))
  · exact False.elim (hne a b ha hb hab hba (he'.symm.trans (h.symm.trans he)))
  · obtain ⟨rfl,rfl⟩ := even_pair hx ha hb hab hba hu hv huv hvu (he.symm.trans (h.trans he'))
    omega

end SunPrime

namespace SunPrime

/-- Cut immediately after t and translate so the endpoints of the sorted
path are 0 and p−1. The two sides of the wrap give natural sums strictly
below and strictly above p−1, respectively. -/
theorem median_case {p k : ℕ} [NeZero p] (hk : 4 ≤ k)
    (x : Fin (2*k) → ZMod p) (hx : StrictMono (fun i => (x i).val))
    (hu : ∀ i, (x i).val + 3 ≤ p) (t : ℕ)
    (ht : 2*t+2 ≤ p + (x ⟨k-1, by omega⟩).val ∧
      p + (x ⟨k-1, by omega⟩).val ≤ 2*t+3)
    (ha : ∃ i, (x i).val = t) (hb : ∃ i, (x i).val = t+1) :
    ∃ e : Equiv.Perm (Fin (2*k)),
      Function.Injective (fun i => x (e i) + x (e (finRotate _ i))) := by
  obtain ⟨j,hj⟩ := ha
  obtain ⟨l,hl⟩ := hb
  let m : Fin (2*k) := ⟨k-1, by omega⟩
  have hm : m.val = k-1 := rfl
  change 2*t+2 ≤ p + (x m).val ∧ p + (x m).val ≤ 2*t+3 at ht
  have hmj : m < j := by
    by_contra! h
    have := hx.monotone h
    have := hu l
    omega
  have hjl : j < l := by
    by_contra! h
    have := hx.monotone h
    omega
  have adj : l.val = j.val+1 := by
    by_contra h
    let z : Fin (2*k) := ⟨j.val+1,by omega⟩
    have hz : z.val = j.val+1 := rfl
    have h1 : (x j).val < (x z).val := hx (show j < z by omega)
    have h2 : (x z).val < (x l).val := hx (show z < l by omega)
    omega
  let s := 2*k-l.val
  have hs : 1 ≤ s ∧ s ≤ k := by unfold s; omega
  let f : Fin (2*k) → Fin (2*k) := fun i =>
    ⟨if i.val < s then i.val+l.val else i.val-s, by unfold s; split <;> omega⟩
  have fl (i : Fin (2*k)) (hi : i.val < s) : (f i).val = i.val+l.val := if_pos hi
  have fr (i : Fin (2*k)) (hi : s ≤ i.val) : (f i).val = i.val-s := if_neg hi.not_gt
  let w (i : Fin (2*k)) := x (f i) - x l
  have hv (i : Fin (2*k)) :
      (w i).val + (t+1) = (x (f i)).val ∨
      (w i).val + (t+1) = p + (x (f i)).val := by
    have he : w i + x l = x (f i) := sub_add_cancel _ _
    have h := congrArg ZMod.val he
    rcases lt_or_ge ((w i).val + (x l).val) p with h'|h'
    · rw [ZMod.val_add_of_lt h',hl] at h
      exact .inl h
    · rw [ZMod.val_add_of_le h',hl] at h
      omega
  have wl (i : Fin (2*k)) (hi : i.val < s) :
      (w i).val + (t+1) = (x (f i)).val := by
    have hle : l ≤ f i := by have := fl i hi; omega
    have := hx.monotone hle
    have := (w i).val_lt
    have := hv i
    omega
  have wr (i : Fin (2*k)) (hi : s ≤ i.val) :
      (w i).val + (t+1) = p + (x (f i)).val := by
    have hlt : f i < l := by have := fr i hi; unfold s at this; omega
    have h1 : (x (f i)).val < (x l).val := hx hlt
    have := hv i
    omega
  have hw : StrictMono (fun i => (w i).val) := by
    intro i u hiu
    change (w i).val < (w u).val
    rcases lt_or_ge u.val s with hu'|hu'
    · have hi : i.val < s := by omega
      have hfi := fl i hi
      have hfu := fl u hu'
      have hlt : (x (f i)).val < (x (f u)).val := hx (show f i < f u by omega)
      have := wl i hi
      have := wl u hu'
      omega
    rcases lt_or_ge i.val s with hi|hi
    · have := wl i hi
      have := wr u hu'
      have := hu (f i)
      omega
    · have hfi := fr i hi
      have hfu := fr u hu'
      have hlt : (x (f i)).val < (x (f u)).val := hx (show f i < f u by omega)
      have := wr i hi
      have := wr u hu'
      omega
  let z : Fin (2*k) := ⟨0,by omega⟩
  let e : Fin (2*k) := ⟨2*k-1,by omega⟩
  have hz : z.val = 0 := rfl
  have he : e.val = 2*k-1 := rfl
  have hz' : (w z).val = 0 := by
    have h0 := fl z (by omega)
    have hf : f z = l := by omega
    simp [w,hf]
  have he' : (w e).val + 1 = p := by
    have he1 := fr e (by omega)
    have hf : f e = j := by unfold s at he1; omega
    have h := wr e (by omega)
    rw [hf,hj] at h
    omega
  have close (a b : Fin (2*k)) (_ : a.val < k) (hb : k ≤ b.val)
      (hab : a.val+k ≤ b.val+1) (hba : b.val ≤ a.val+k) :
      w z + w e ≠ w a + w b := by
    intro eq
    have hsum := odd_span (hw.monotone (show z ≤ b by omega))
      (hw.monotone (show a ≤ e by omega)) eq
    have hbr := fr b (by omega)
    have hbw := wr b (by omega)
    rcases lt_or_ge a.val s with ha|ha
    · have := hx.monotone (show f b ≤ m by omega)
      have := hu (f a)
      have := wl a ha
      omega
    · have := hx.monotone (show m ≤ f b by omega)
      have := wr a ha
      omega
  obtain ⟨g,hg⟩ := even_labels hk w hw close
  have hf : Function.Injective f := by
    intro i u h
    apply hw.injective
    simp only [w,h]
  let q := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf,rfl⟩)
  refine ⟨g.trans q,?_⟩
  intro i u h
  change x (f (g i)) + x (f (g (finRotate _ i))) =
    x (f (g u)) + x (f (g (finRotate _ u))) at h
  apply hg
  dsimp only [w]
  rw [sub_add_sub_comm,sub_add_sub_comm,h]

end SunPrime

namespace SunPrime

private theorem indices {n : ℕ} (f : Fin n → ℕ) (hf : StrictMono f)
    (a b : Fin n) (hab : a ≤ b) : f a + b.val ≤ f b + a.val := by
  suffices ∀ d : ℕ, ∀ b : Fin n, b.val = a.val + d → f a + d ≤ f b by
    have := this (b.val - a.val) b (by omega)
    omega
  intro d
  induction d with
  | zero =>
    intro i hi
    rw [show i = a by omega]; simp
  | succ d ih =>
    intro i hi
    let j : Fin n := ⟨a.val+d, by omega⟩
    have h := ih j rfl
    have h' := hf (show j < i by change a.val + d < i.val; omega)
    omega

private theorem force_gap {p k : ℕ} [NeZero p] (hk : 4 ≤ k)
    (x : Fin (2*k) → ZMod p) (hx : StrictMono (fun i => (x i).val))
    (hu : ∀ i, (x i).val + 3 ≤ p)
    (hbad : ¬∃ e : Equiv.Perm (Fin (2*k)),
      Function.Injective (fun i => x (e i) + x (e (finRotate _ i)))) :
    ∃ r : ℕ, r+3 ≤ p ∧ p+2 ≤ 2*(r+2) ∧
        2*k + 2*p ≤ 4*(r+2) ∧ 4*(r+2) ≤ 4*p - 2*k + 2 ∧
        ∀ i, (x i).val ≠ r := by
  let a : Fin (2*k) := ⟨k-1,by omega⟩
  let b : Fin (2*k) := ⟨2*k-1,by omega⟩
  let c : Fin (2*k) := ⟨0,by omega⟩
  have H := indices _ hx a b (by change k-1 ≤ 2*k-1; omega)
  have L := indices _ hx c a (by change 0 ≤ k-1; omega)
  have ub := hu b
  have ha : a.val = k-1 := rfl
  have hb : b.val = 2*k-1 := rfl
  have hc : c.val = 0 := rfl
  let t := (p+(x a).val-2)/2
  have ht : 2*t+2 ≤ p + (x a).val ∧ p + (x a).val ≤ 2*t+3 := by
    dsimp [t]; omega
  by_cases he : ∃ i, (x i).val = t
  · refine ⟨t+1, by omega, by omega, by omega, by omega, ?_⟩
    intro i hi
    exact hbad (median_case hk x hx hu t ht he ⟨i,hi⟩)
  · exact ⟨t, by omega, by omega, by omega, by omega, fun i h => he ⟨i,h⟩⟩

private theorem away {p : ℕ} [NeZero p] (x : ZMod p)
    (h1 : x+1 ≠ 0) (h2 : x+2 ≠ 0) : x.val + 3 ≤ p := by
  have hx := x.val_lt
  by_contra h
  rcases (show x.val + 1 = p ∨ x.val + 2 = p by omega) with e|e
  · apply h1
    have := congrArg (fun n : ℕ => (n : ZMod p)) e
    simpa using this
  · apply h2
    have := congrArg (fun n : ℕ => (n : ZMod p)) e
    simpa using this

theorem ratios {G : Type} [AddCommGroup G] {p k : ℕ} [Fact p.Prime] (hp : Odd p)
    (e : G ≃+ ZMod p) (A : Finset G) (hk : 4 ≤ k) (hA : A.card = 2*k)
    (hbad : ¬∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)))
    (u : ZMod p) (hu : u ∈ (A.image e)ᶜ) (v : ZMod p) (hv : v ∈ (A.image e)ᶜ) (hne : v ≠ u) :
    ∃ w ∈ (A.image e)ᶜ, p + 2 ≤ 2*((w-u)/(v-u)).val ∧ w ≠ u ∧
      (2*p+A.card ≤ 4*((w-u)/(v-u)).val ∧ 4*((w-u)/(v-u)).val ≤ 4*p-A.card+2) ∧
      ∃ d : ℤ, Odd d ∧ d.natAbs ≤ p-A.card+2 ∧ 4*(w-u) = (d : ZMod p)*(v-u) := by
  classical
  have hd := sub_ne_zero.mpr hne
  let g (a : A) := (e a - u)/(v-u)-2
  have hg : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    apply e.injective
    exact sub_left_injective (b := u) ((div_left_inj' hd).mp (sub_left_injective (b := 2) hab))
  let : LinearOrder A := LinearOrder.lift' (fun a : A => (g a).val)
    ((ZMod.val_injective _).comp hg)
  let s : Fin (2*k) ≃o A := Fintype.orderIsoFinOfCardEq A ((Fintype.card_coe A).trans hA)
  let x (i : Fin (2*k)) := g (s i)
  have hx : StrictMono (fun i => (x i).val) := s.strictMono
  have h2 (i : Fin (2*k)) : (x i).val + 3 ≤ p := by
    have mem : e (s i) ∈ A.image e := Finset.mem_image_of_mem e (s i).property
    apply away
    · intro he
      change (e (s i) - u)/(v-u) - 2 + 1 = 0 at he
      have hh : (e (s i) - u)/(v-u) = 1 := by linear_combination he
      rw [div_eq_iff hd, one_mul, sub_left_inj] at hh
      exact Finset.mem_compl.mp hv (hh ▸ mem)
    · intro he
      change (e (s i) - u)/(v-u) - 2 + 2 = 0 at he
      rw [sub_add_cancel, div_eq_iff hd,zero_mul,sub_eq_zero] at he
      exact Finset.mem_compl.mp hu (he ▸ mem)
  have hb : ¬∃ f : Equiv.Perm (Fin (2*k)),
      Function.Injective (fun i => x (f i) + x (f (finRotate _ i))) := by
    rintro ⟨f,hf⟩
    apply hbad
    rw [hA]
    refine ⟨f.trans s.toEquiv, ?_⟩
    intro i j he
    have he' := congrArg e he
    rw [map_add,map_add] at he'
    apply hf
    dsimp only [x,g,Equiv.trans_apply,OrderIso.coe_toEquiv] at he' ⊢
    linear_combination he' / (v-u)
  obtain ⟨r,hr,hl,hlo,hhi,hout⟩ := force_gap hk x hx h2 hb
  let w : ZMod p := ((r+2 : ℕ) : ZMod p) * (v-u) + u
  have hw : (w-u)/(v-u) = ((r+2 : ℕ) : ZMod p) := by
    dsimp [w]; rw [add_sub_cancel_right,mul_div_cancel_right₀ _ hd]
  have hw' : ((w-u)/(v-u)).val = r+2 := by rw [hw,ZMod.val_natCast_of_lt (by omega)]
  have hw0 : w ≠ u := by
    intro he
    rw [he, sub_self, zero_div, ZMod.val_zero] at hw'
    omega
  have hmem : w ∈ (A.image e)ᶜ := by
    apply Finset.mem_compl.mpr
    intro hm
    obtain ⟨a,ha,ha'⟩ := Finset.mem_image.mp hm
    obtain ⟨i,hi⟩ := s.surjective ⟨a,ha⟩
    apply hout i
    dsimp only [x,g]
    rw [hi]
    change ((e a-u)/(v-u)-2).val = r
    rw [ha',hw,Nat.cast_add,Nat.cast_ofNat,add_sub_cancel_right,ZMod.val_natCast_of_lt (by omega)]
  refine ⟨w,hmem,by rwa [hw'],hw0,by rw [hw']; omega,4*(r+2:ℕ)-(3:ℤ)*p,?_,?_,?_⟩
  · rw [Int.odd_iff]
    rw [Nat.odd_iff] at hp
    omega
  · omega
  · have hh := (div_eq_iff hd).mp hw
    push_cast
    rw [ZMod.natCast_self,hh]
    push_cast
    ring

end SunPrime

namespace SunPrime

/-- Reversing two holes replaces a normalized coordinate t by 1−t.
The same third hole cannot have a large coordinate in both directions. -/
theorem four_holes {p : ℕ} [Fact p.Prime] (B : Finset (ZMod p)) (h : 3 ≤ B.card)
    (H : ∀ u ∈ B, ∀ v ∈ B, v ≠ u → ∃ w ∈ B, p+2 ≤ 2*((w-u)/(v-u)).val) :
    4 ≤ B.card := by
  have hp := (Fact.out : p.Prime).one_lt
  have : Fact (1 < p) := ⟨hp⟩
  have distinct {u v w : ZMod p} (hvu : v ≠ u)
      (hw : p+2 ≤ 2*((w-u)/(v-u)).val) : w ≠ u ∧ w ≠ v := by
    constructor
    · rintro rfl
      rw [sub_self, zero_div, ZMod.val_zero] at hw
      omega
    · rintro rfl
      rw [div_self (sub_ne_zero.mpr hvu), ZMod.val_one] at hw
      omega
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
  obtain ⟨w,hw,hw'⟩ := H u hu v hv huv.symm
  obtain ⟨z,hz,hz'⟩ := H v hv u hu huv
  obtain ⟨hwu,hwv⟩ := distinct huv.symm hw'
  obtain ⟨hzv,hzu⟩ := distinct huv hz'
  have hzw : z ≠ w := by
    rintro rfl
    have hs : (z-u)/(v-u) + (z-v)/(u-v) = 1 := by
      rw [show u-v = -(v-u) by abel, div_neg, ← sub_eq_add_neg, ← sub_div,
        show z-u-(z-v) = v-u by abel, div_self (sub_ne_zero.mpr huv.symm)]
    have he := ZMod.val_add_of_le
      (show p ≤ ((z-u)/(v-u)).val + ((z-v)/(u-v)).val by omega)
    rw [hs,ZMod.val_one] at he
    omega
  have hs : ({z,w,u,v} : Finset (ZMod p)) ⊆ B := by
    simp [Finset.insert_subset_iff,hu,hv,hw,hz]
  have hc := Finset.card_le_card hs
  simpa [Finset.card_insert_of_notMem,hzw,hzu,hzv,hwu,hwv,huv] using hc

end SunPrime

namespace SunGap
def fine (k : ℤ) (x : ℤ → ℤ) (l : ℤ) := x ((l+1)/2) + x (l/2+k)
def coarse (p : ℤ) (x : ℤ → ℤ) (l : ℤ) := x (l/2) + x (l/2+1+l%2) + p
def gap (x : ℤ → ℤ) (i : ℤ) := x (i+1)-x i
def hit (k : ℤ) (x : ℤ → ℤ) (y : ℤ) := ∃ l, fine k x l = y
structure Lift (k p : ℤ) (x : ℤ → ℤ) : Prop where
  hk : 4 ≤ k
  hp : 2*k+5 ≤ p
  prime : p.toNat.Prime
  mono : StrictMono x
  period : ∀ i, x (i+2*k) = x i + p
theorem f0 (k : ℤ) (x : ℤ → ℤ) (i : ℤ) :
    fine k x (2*i) = x i + x (i+k) := by
  unfold fine
  congr 2 <;> omega
theorem f1 (k : ℤ) (x : ℤ → ℤ) (i : ℤ) :
    fine k x (2*i+1) = x (i+1) + x (i+k) := by
  unfold fine
  congr 2 <;> omega
theorem e0 (p : ℤ) (x : ℤ → ℤ) (i : ℤ) :
    coarse p x (2*i) = x i + x (i+1) + p := by
  unfold coarse
  congr 3 <;> omega
theorem e1 (p : ℤ) (x : ℤ → ℤ) (i : ℤ) :
    coarse p x (2*i+1) = x i + x (i+2) + p := by
  unfold coarse
  congr 3 <;> omega
variable {k p : ℤ} {x : ℤ → ℤ}
theorem Lift.fm (h : Lift k p x) : StrictMono (fine k x) := by
  intro i j lt
  unfold fine
  by_cases e : (i+1)/2 < (j+1)/2
  · exact add_lt_add_of_lt_of_le (h.mono e) (h.mono.monotone (by omega))
  · exact add_lt_add_of_le_of_lt (h.mono.monotone (by omega)) (h.mono (by omega))
theorem Lift.em (h : Lift k p x) : StrictMono (coarse p x) := by
  intro i j lt
  unfold coarse
  apply add_lt_add_left
  by_cases e : i/2 < j/2
  · exact add_lt_add_of_lt_of_le (h.mono e) (h.mono.monotone (by omega))
  · exact add_lt_add_of_le_of_lt (h.mono.monotone (by omega)) (h.mono (by omega))
theorem Lift.fp (h : Lift k p x) (i : ℤ) : fine k x (i+4*k) = fine k x i + 2*p := by
  unfold fine
  rw [show (i+4*k+1)/2 = (i+1)/2 + 2*k by omega,
      show (i+4*k)/2+k = i/2+k + 2*k by omega,h.period,h.period]
  omega
theorem Lift.ep (h : Lift k p x) (i : ℤ) : coarse p x (i+4*k) = coarse p x i + 2*p := by
  unfold coarse
  rw [show (i+4*k)/2+1+(i+4*k)%2 = i/2+1+i%2 + 2*k by omega,
      show (i+4*k)/2 = i/2 + 2*k by omega,h.period,h.period]
  omega
end SunGap

namespace SunGap
open Finset
def Bad (k p : ℤ) (x : ℤ → ℤ) :=
  ∀ f : Fin (2*k).toNat → ℤ, (∀ i, ∃ l, f i = x l) →
    Function.Injective (fun i => (f i : ZMod p.toNat)) →
    ¬Function.Injective (fun i => ((f i + f (finRotate _ i) : ℤ) : ZMod p.toNat))
noncomputable def block (k r : ℤ) := Icc 0 r ∪ Icc k (k+r)
inductive Walk (k p : ℤ) (x : ℤ → ℤ) : ℤ → Finset ℤ → Finset ℤ → Prop where
| base : Walk k p x k {k} ∅
| step {b V S} (w : Walk k p x b V S) (i y : ℤ) (hi : i ∉ V) (hy : y ∉ S)
    (e : y = x b + x i ∨ y = x b + x i + p) :
    Walk k p x i (insert i V) (insert y S)
def Blocked (k p : ℤ) (x : ℤ → ℤ) :=
  ∀ (r : ℤ), 2 ≤ r → r < k → ∀ S, Walk k p x (k+r) (block k r) S →
    (∀ y ∈ S, y = coarse p x 1 ∨ (fine k x 0 ≤ y ∧ y ≤ fine k x (2*r))) → False
def PairUniform (k : ℤ) (x : ℤ → ℤ) (i a : ℤ) := gap x i = a ∧ gap x (k+i) = a
def Regular (k : ℤ) (x : ℤ → ℤ) (J a : ℤ) :=
  ∀ i, 0 ≤ i → i < J → PairUniform k x i a
end SunGap

namespace SunGap

def rev (x : ℤ → ℤ) (i : ℤ) := -x (2-i)

def Mid (k p : ℤ) (x : ℤ → ℤ) (J a : ℤ) :=
  (gap x J = 2*a ∧ coarse p x 1 = fine k x (2*J) + a) ∨
  (gap x (k+J) = 2*a ∧ coarse p x 1 = fine k x (2*J+1) + a)

variable {k p : ℤ} {x : ℤ → ℤ}

theorem Lift.flip (h : Lift k p x) : Lift k p (rev x) := by
  refine ⟨h.hk,h.hp,h.prime,?_,?_⟩
  · intro i j ij
    exact neg_lt_neg (h.mono (show 2-j < 2-i by omega))
  · intro i
    have H := h.period (2-(i+2*k))
    rw [show 2-(i+2*k)+2*k = 2-i by omega] at H
    unfold rev
    omega

theorem Lift.flipFine (h : Lift k p x) (l : ℤ) :
    fine k (rev x) l = 2*p - fine k x (2*k+4-l) := by
  unfold fine rev
  rw [show (2*k+4-l+1)/2 = 2-(l/2+k)+2*k by omega,
      show (2*k+4-l)/2+k = 2-((l+1)/2)+2*k by omega,
      h.period,h.period]
  omega

theorem Lift.flipT (h : Lift k p x) :
    coarse p (rev x) 1 = 2*p - coarse p x 1 := by
  cases h
  norm_num [coarse,rev]
  omega

theorem Lift.flipGap (h : Lift k p x) (i : ℤ) :
    gap (rev x) i = gap x (1-i) := by
  cases h
  unfold gap rev
  rw [show 2-(i+1)=1-i by omega,show 1-i+1=2-i by omega]
  omega

theorem Lift.flipMiss (h : Lift k p x) (hm : ¬hit k x (coarse p x 1)) :
    ¬hit k (rev x) (coarse p (rev x) 1) := by
  rintro ⟨i,hi⟩
  rw [h.flipT,h.flipFine] at hi
  exact hm ⟨_,sub_right_inj.mp hi⟩

theorem Lift.flipMid (h : Lift k p x) (a J : ℤ) (hm : Mid k p x J a) :
    Mid k p (rev x) (k+1-J) a := by
  have pg (i : ℤ) : gap x (i+2*k) = gap x i := by
    unfold gap
    rw [show i+2*k+1=i+1+2*k by omega,h.period,h.period]
    omega
  rcases hm with ⟨hg,ht⟩|⟨hg,ht⟩
  · right
    constructor
    · rw [h.flipGap,← pg,show 1-(k+(k+1-J))+2*k=J by omega,hg]
    · rw [h.flipT,h.flipFine,show 2*k+4-(2*(k+1-J)+1)=2*J+1 by omega,ht,f0,f1]
      unfold gap at hg
      omega
  · left
    constructor
    · rw [h.flipGap,← pg,show 1-(k+1-J)+2*k=k+J by omega,hg]
    · rw [h.flipT,h.flipFine,show 2*k+4-2*(k+1-J)=2*(J+1) by omega,ht,f0,f1,
        show J+1+k=k+J+1 by omega,show J+k=k+J by omega]
      unfold gap at hg
      omega

end SunGap

namespace SunGap

private theorem eq_of_close {a b p : ℤ} (hp : 0 ≤ p) (h1 : a < b+p) (h2 : b < a+p)
    (he : (a : ZMod p.toNat) = (b : ZMod p.toNat)) : a = b := by
  have hd : (p.toNat : ℤ) ∣ a-b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, he, sub_self]
  rw [Int.toNat_of_nonneg hp] at hd
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega))

theorem Lift.inj {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x) {i j : ℤ}
    (hij : i < j) (hji : j < i+2*k) : (x i : ZMod p.toNat) ≠ (x j : ZMod p.toNat) := by
  have hl := h.mono hij
  have hu := h.mono hji
  rw [h.period] at hu
  exact fun he => hl.ne (eq_of_close (by omega) (by omega) hu he)

private theorem next_index {k : ℤ} (hk : 4 ≤ k) (j : Fin (2*k).toNat) :
    ((finRotate _ j).val : ℤ) = if (j.val : ℤ)+1 < 2*k then (j.val : ℤ)+1 else 0 := by
  have : NeZero (2*k).toNat := ⟨by omega⟩
  rw [finRotate_apply, Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < (2*k).toNat)]
  split <;> split <;> omega

/-- Starting at i+1, alternate the two halves of the sorted labels.
    All sums lie in one window of width p, and only the closing edge
    can repeat a sum. -/
theorem seam {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x)
    (bad : ∀ f : Fin (2*k).toNat → ℤ, (∀ i, ∃ l, f i = x l) →
      Function.Injective (fun i => (f i : ZMod p.toNat)) →
      ¬Function.Injective (fun i => ((f i + f (finRotate _ i) : ℤ) : ZMod p.toNat)))
    (i : ℤ) : hit k x (coarse p x (2*i)) := by
  have hk := h.hk
  have hp := h.hp
  let idx (j : Fin (2*k).toNat) : ℤ :=
    i+1 + (j.val : ℤ)/2 + if (j.val : ℤ)%2 = 0 then 0 else k
  let f (j : Fin (2*k).toNat) := x (idx j)
  have hidx (j : Fin (2*k).toNat) :
      i+1 ≤ idx j ∧ idx j ≤ i+2*k := by
    unfold idx
    split <;> omega
  have hinj : Function.Injective (fun j => (f j : ZMod p.toNat)) := by
    intro a b hab
    have ha := hidx a
    have hb := hidx b
    have he : idx a = idx b := by
      rcases lt_trichotomy (idx a) (idx b) with hlt | he | hlt
      · exact (h.inj hlt (by omega) hab).elim
      · exact he
      · exact (h.inj hlt (by omega) hab.symm).elim
    unfold idx at he
    split_ifs at he <;> omega
  let s (j : Fin (2*k).toNat) := f j + f (finRotate _ j)
  have hsum (j : Fin (2*k).toNat) :
      ((j.val : ℤ)+1 = 2*k ∧ s j = coarse p x (2*i)) ∨
      ((j.val : ℤ)+1 < 2*k ∧ s j = fine k x (2*i+2+j.val)) := by
    have hr := next_index hk j
    split at hr
    · rename_i hlt
      refine .inr ⟨hlt,?_⟩
      unfold s f idx fine
      by_cases hpar : (j.val : ℤ)%2 = 0
      · congr 2 <;> split_ifs <;> omega
      · rw [add_comm (x _)]
        congr 2 <;> split_ifs <;> omega
    · refine .inl ⟨by omega,?_⟩
      have hlast : idx j = i+2*k := by unfold idx; split <;> omega
      have hfirst : idx (finRotate _ j) = i+1 := by unfold idx; split <;> omega
      unfold s f
      rw [hlast,hfirst,h.period,e0]
      omega
  have hw (j : Fin (2*k).toNat) :
      fine k x (2*i) < s j ∧ s j ≤ fine k x (2*i) + p := by
    rcases hsum j with ⟨_,he⟩ | ⟨hj,he⟩
    · rw [he,e0,f0]
      have h1 := h.mono (show i+k < i+1+2*k by omega)
      have h2 := h.mono (show i+1 < i+k by omega)
      rw [h.period] at h1
      omega
    · rw [he]
      refine ⟨h.fm (by omega),?_⟩
      have ht := h.fm.monotone (show 2*i+2+j.val ≤ 2*(i+k) by omega)
      rw [f0,show i+k+k = i+2*k by omega,h.period] at ht
      rw [f0]
      omega
  by_contra hn
  apply bad f (fun j => ⟨idx j,rfl⟩) hinj
  intro a b hab
  have ha := hw a
  have hb := hw b
  have he : s a = s b := eq_of_close (p := p) (by omega) (by omega) (by omega) hab
  rcases hsum a with ⟨hal,ea⟩ | ⟨_,ea⟩ <;> rcases hsum b with ⟨hbl,eb⟩ | ⟨_,eb⟩
  · omega
  · exact (hn ⟨_,eb.symm.trans (he.symm.trans ea)⟩).elim
  · exact (hn ⟨_,ea.symm.trans (he.trans eb)⟩).elim
  · have := h.fm.injective (ea.symm.trans (he.trans eb))
    omega

end SunGap

namespace SunGap
open Finset

private theorem walk_append {f : ℕ → ℤ} {n : ℕ} {S : Finset ℤ} {a : ℤ}
    (hm : ∀ i, i < n → f i ∈ S)
    (hi : ∀ i j, i < n → j < n → f i = f j → i = j) (ha : a ∉ S) :
    let g := fun i => if i = n then a else f i
    (∀ i, i < n+1 → g i ∈ insert a S) ∧
    (∀ i j, i < n+1 → j < n+1 → g i = g j → i = j) := by
  intro g
  constructor
  · intro i h
    unfold g
    split
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (hm i (by omega))
  · intro i j h h' he
    unfold g at he
    split at he <;> split at he
    · omega
    · exact (ha (he.symm ▸ hm j (by omega))).elim
    · exact (ha (he ▸ hm i (by omega))).elim
    · exact hi i j (by omega) (by omega) he

/-- Recover the ordered indices and the chosen representatives of their
consecutive sums. Each sequence is injective on its own index range. -/
private theorem walk_sequence {k p : ℤ} {x : ℤ → ℤ} {b : ℤ} {V S : Finset ℤ}
    (w : Walk k p x b V S) :
    ∃ v s : ℕ → ℤ, 0 < V.card ∧ v 0 = k ∧ v (V.card-1) = b ∧
      (∀ i, i < V.card → v i ∈ V) ∧
      (∀ i j, i < V.card → j < V.card → v i = v j → i = j) ∧
      (∀ i, i < V.card-1 → s i ∈ S) ∧
      (∀ i j, i < V.card-1 → j < V.card-1 → s i = s j → i = j) ∧
      (∀ i, i < V.card-1 → s i = x (v i) + x (v (i+1)) ∨
        s i = x (v i) + x (v (i+1)) + p) := by
  induction w with
  | base =>
    refine ⟨fun _ => k,fun _ => 0,?_⟩
    simp
  | @step b V S w a y ha hy he ih =>
    obtain ⟨v,s,hp,hk,hb,vm,vi,sm,si,hs⟩ := ih
    obtain ⟨vm',vi'⟩ := walk_append vm vi ha
    obtain ⟨sm',si'⟩ := walk_append sm si hy
    rw [show V.card-1+1 = V.card by omega] at sm' si'
    rw [card_insert_of_notMem ha,Nat.add_sub_cancel]
    refine ⟨fun i => if i = V.card then a else v i,
      fun i => if i = V.card-1 then y else s i,
      by omega,by simp [hp.ne,hk],by simp,vm',vi',sm',si',?_⟩
    intro i hi
    dsimp only
    by_cases h : i = V.card-1
    · rw [if_pos h,if_neg hi.ne,if_pos (by omega),h,hb]
      exact he
    · rw [if_neg h,if_neg hi.ne,if_neg (by omega)]
      exact hs i (by omega)

/-- Close a spanning walk. All chosen sums are distinct residues because
they lie in one half-open interval of length p. -/
theorem full_walk {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x) (bad : Bad k p x)
    {b : ℤ} {S : Finset ℤ} (w : Walk k p x b (Finset.Ico 0 (2*k)) S)
    (hn : x b + x k ∉ S)
    (hw : ∀ y ∈ insert (x b + x k) S, fine k x 0 ≤ y ∧ y < fine k x 0 + p) : False := by
  have hk := h.hk
  have hp := h.hp
  have ht := walk_sequence w
  rw [Int.card_Ico,sub_zero] at ht
  obtain ⟨v,s,hpos,hfirst,hlast,vm,vi,sm,si,hs⟩ := ht
  obtain ⟨em,ei⟩ := walk_append sm si hn
  rw [show (2*k).toNat-1+1 = (2*k).toNat by omega] at em ei
  let f (i : Fin (2*k).toNat) := x (v i.val)
  let e (i : Fin (2*k).toNat) := if i.val = (2*k).toNat-1 then x b + x k else s i.val
  have hinj : Function.Injective (fun i => (f i : ZMod p.toNat)) := by
    intro i j he
    have hi := mem_Ico.mp (vm i.val i.isLt)
    have hj := mem_Ico.mp (vm j.val j.isLt)
    rcases lt_trichotomy (v i.val) (v j.val) with hl | hq | hl
    · exact (h.inj hl (by omega) he).elim
    · exact Fin.ext (vi _ _ i.isLt j.isLt hq)
    · exact (h.inj hl (by omega) he.symm).elim
  have edge (i : Fin (2*k).toNat) :
      ((f i + f (finRotate _ i) : ℤ) : ZMod p.toNat) = (e i : ZMod p.toNat) := by
    have : NeZero (2*k).toNat := ⟨by omega⟩
    unfold f e
    rw [finRotate_apply,Fin.val_add_eq_ite,Fin.val_one',
      Nat.mod_eq_of_lt (by omega : 1 < (2*k).toNat)]
    by_cases hi : i.val = (2*k).toNat-1
    · rw [if_pos (by omega),if_pos hi,show i.val+1-(2*k).toNat = 0 by omega,hi,hfirst,hlast]
    · rw [if_neg (by omega),if_neg hi]
      rcases hs i.val (by omega) with hh|hh
      · rw [hh]
      · have hp0 : (p : ZMod p.toNat) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by rw [Int.toNat_of_nonneg (by omega)])
        rw [hh,Int.cast_add _ p,hp0,add_zero]
  apply bad f (fun i => ⟨v i.val,rfl⟩) hinj
  intro i j he
  dsimp only at he
  rw [edge,edge] at he
  have hi := hw (e i) (em _ i.isLt)
  have hj := hw (e j) (em _ j.isLt)
  have hd : (p.toNat : ℤ) ∣ e i - e j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,he,sub_self]
  rw [Int.toNat_of_nonneg (by omega)] at hd
  have heq := sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega))
  exact Fin.ext (ei _ _ i.isLt j.isLt heq)

end SunGap

namespace SunGap
open Finset

private theorem next_fine_free {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x)
    (hm : ¬hit k x (coarse p x 1)) {r : ℤ} {S : Finset ℤ}
    (hs : ∀ y ∈ S, y = coarse p x 1 ∨ (fine k x 0 ≤ y ∧ y ≤ fine k x (2*r)))
    {j : ℤ} (hj : 2*r < j) : fine k x j ∉ S := by
  intro hy
  rcases hs _ hy with he | he
  · exact hm ⟨j,he⟩
  · exact (h.fm hj).not_ge he.2

/-- After a repaired segment, append alternating labels from the two halves.
    The two new sums are consecutive fine sums strictly beyond the old block. -/
private theorem extend_block {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x)
    (hm : ¬hit k x (coarse p x 1)) {r : ℤ} (hr : 2 ≤ r) (hlt : r+1 < k)
    {S : Finset ℤ} (w : Walk k p x (k+r) (block k r) S)
    (hs : ∀ y ∈ S, y = coarse p x 1 ∨ (fine k x 0 ≤ y ∧ y ≤ fine k x (2*r))) :
    ∃ T, Walk k p x (k+(r+1)) (block k (r+1)) T ∧
      ∀ y ∈ T, y = coarse p x 1 ∨ (fine k x 0 ≤ y ∧ y ≤ fine k x (2*(r+1))) := by
  have w1 := w.step (r+1) (fine k x (2*r+1))
    (by simp only [block,mem_union,mem_Icc]; omega)
    (next_fine_free h hm hs (by omega))
    (.inl (by rw [f1,add_comm r k,add_comm (x _)]))
  have w2 := w1.step (k+(r+1)) (fine k x (2*(r+1)))
    (by simp only [mem_insert,block,mem_union,mem_Icc]; omega)
    (by
      rw [mem_insert]
      exact not_or.mpr ⟨(h.fm (show 2*r+1 < 2*(r+1) by omega)).ne',
        next_fine_free h hm hs (by omega)⟩)
    (.inl (by rw [f0,add_comm (r+1) k]))
  have hblock : insert (k+(r+1)) (insert (r+1) (block k r)) = block k (r+1) := by
    ext a
    simp only [mem_insert, block, mem_union, mem_Icc]
    omega
  rw [hblock] at w2
  refine ⟨_,w2,?_⟩
  intro y hy
  simp only [mem_insert] at hy
  rcases hy with rfl | rfl | hy
  · exact .inr ⟨h.fm.monotone (by omega), le_rfl⟩
  · exact .inr ⟨h.fm.monotone (by omega), h.fm.monotone (by omega)⟩
  · exact (hs y hy).imp_right fun hy => ⟨hy.1,hy.2.trans (h.fm.monotone (by omega))⟩

/-- A repaired walk extends through the remaining columns and closes
    with the last fine sum. Every representative lies in [F₀,F₀+p). -/
theorem blocked {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x) (bad : Bad k p x)
    (hm : ¬hit k x (coarse p x 1)) : Blocked k p x := by
  intro r hr hrk S w hs
  have hk := h.hk
  induction hd : (k-1-r).toNat generalizing r S with
  | succ d ih =>
    obtain ⟨T,wt,ht⟩ := extend_block h hm hr (by omega) w hs
    exact ih (r+1) (by omega) (by omega) T wt ht (by omega)
  | zero =>
    have he : r+1 = k := by omega
    have hu : fine k x (2*k) = fine k x 0 + p := by
      have hzero : fine k x 0 = x 0 + x k := by simpa using f0 k x 0
      rw [f0,show k+k = 0+2*k by omega,h.period,hzero]
      omega
    have hc : x (k+r) + x k = fine k x (2*r+1) := by
      rw [f1,he,add_comm r k,add_comm]
    have hall : block k r = Ico 0 (2*k) := by
      ext a
      simp only [block,mem_union,mem_Icc,mem_Ico]
      omega
    rw [hall] at w
    apply full_walk h bad w
    · rw [hc]
      exact next_fine_free h hm hs (by omega)
    · intro y hy
      rw [hc,mem_insert] at hy
      rw [← hu]
      rcases hy with rfl | hy
      · exact ⟨h.fm.monotone (by omega), h.fm (by omega)⟩
      rcases hs y hy with rfl | hy
      · have hm1 := h.mono (show (2 : ℤ) < k by omega)
        have hm2 := h.mono (show k < 2+2*k by omega)
        rw [h.period] at hm2
        rw [hu]
        unfold fine coarse
        norm_num
        omega
      exact ⟨hy.1, hy.2.trans_lt (h.fm (by omega))⟩

end SunGap

namespace SunGap
open Finset

private theorem start_finish {k p : ℤ} {x : ℤ → ℤ} (B : Blocked k p x) (hk : 4 ≤ k)
    {V S : Finset ℤ} (w : Walk k p x (k+2) V S)
    (hv : V = block k 2)
    (hs : ∀ y ∈ S, y = x 0+x 2+p ∨ (x 0+x k ≤ y ∧ y ≤ x 2+x (k+2))) : False := by
  rw [hv] at w
  apply B 2 le_rfl (by omega) _ w
  simpa [fine,coarse,add_comm] using hs

/-- The path v₀ u₀ u₂ v₁ u₁ v₂ forces the two gaps in column one to agree. -/
theorem start1 {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x) (B : Blocked k p x) :
    gap x 1 = gap x (k+1) := by
  have hk := h.hk
  have u := h.mono (show (0:ℤ) < 1 by decide)
  have v := h.mono (show (1:ℤ) < 2 by decide)
  have s := h.mono (show k < k+1 by omega)
  have t := h.mono (show k+1 < k+2 by omega)
  have z := h.mono (show k+2 < 0+2*k by omega)
  rw [h.period] at z
  by_contra he
  unfold gap at he
  rw [show (1:ℤ)+1=2 by rfl,show k+1+1=k+2 by omega] at he
  have w : Walk k p x k {k} ∅ := .base
  have w := w.step 0 (x k+x 0) (by simp; omega) (by simp) (.inl rfl)
  have w := w.step 2 (x 0+x 2+p) (by simp; omega) (by simp; omega) (.inr rfl)
  have w := w.step (k+1) (x 2+x (k+1)) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 1 (x (k+1)+x 1) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+2) (x 1+x (k+2)) (by simp; omega) (by simp; omega) (.inl rfl)
  refine start_finish B hk w ?_ ?_
  · ext i; simp [block]; omega
  · intro y hy; simp at hy; omega

/-- The path v₀ u₁ v₁ u₂ u₀ v₂ then equates columns zero and one. -/
theorem start2 {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x) (B : Blocked k p x)
    (e0 : gap x 0 = gap x k) (e1 : gap x 1 = gap x (k+1)) :
    gap x 0 = gap x 1 := by
  have hk := h.hk
  have u := h.mono (show (0:ℤ) < 1 by decide)
  have v := h.mono (show (1:ℤ) < 2 by decide)
  have s := h.mono (show k < k+1 by omega)
  have t := h.mono (show k+1 < k+2 by omega)
  have z := h.mono (show k+2 < 0+2*k by omega)
  rw [h.period] at z
  by_contra he
  unfold gap at he e0 e1
  rw [zero_add] at he e0
  rw [show (1:ℤ)+1=2 by rfl] at he e1
  rw [show k+1+1=k+2 by omega] at e1
  have w : Walk k p x k {k} ∅ := .base
  have w := w.step 1 (x k+x 1) (by simp; omega) (by simp) (.inl rfl)
  have w := w.step (k+1) (x 1+x (k+1)) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 2 (x (k+1)+x 2) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 0 (x 2+x 0+p) (by simp; omega) (by simp; omega) (.inr rfl)
  have w := w.step (k+2) (x 0+x (k+2)) (by simp; omega) (by simp; omega) (.inl rfl)
  refine start_finish B hk w ?_ ?_
  · ext i; simp [block]; omega
  · intro y hy; simp at hy; omega

end SunGap

namespace SunGap
variable {k p : ℤ} {x : ℤ → ℤ}

private theorem missed_const {f : ℤ → ℤ} (hf : ∀ i, f (i+1) = f i) (i : ℤ) :
    f i = f 0 := by
  induction i using Int.induction_on with
  | zero => rfl
  | succ i ih => exact (hf _).trans ih
  | pred i ih =>
    have h := hf (- (i:ℤ) - 1)
    rw [sub_add_cancel] at h
    exact h.symm.trans ih

private theorem missed_mul (t c : ℤ) (hs : ∀ i, x (i+t) = x i + c) (n : ℕ) :
    x (n*t) = x 0 + n*c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,hs,ih,add_mul,one_mul,add_assoc]

/-- A shorter gap period would give a nontrivial translation stabilizing
the labels. Its increment C satisfies 2k C = t p. -/
private theorem missed_aperiodic (h : Lift k p x) (t : ℤ) (ht : 0 < t) (ht' : t < 2*k)
    (hg : ∀ i, gap x (i+t) = gap x i) : False := by
  have hk := h.hk
  have hp := h.hp
  let C := x t - x 0
  have hc : ∀ i, x (i+t) = x i + C := by
    have hc' : ∀ i, x (i+1+t) - x (i+1) = x (i+t) - x i := by
      intro i
      have hh := hg i
      unfold gap at hh
      rw [show i+1+t=i+t+1 by omega]
      omega
    intro i
    have H := missed_const (f:=fun i => x (i+t) - x i) hc' i
    dsimp [C] at *
    rw [zero_add] at H
    omega
  have hc0 : 0 < C := sub_pos.mpr (h.mono ht)
  have hcp : C < p := by
    have h1 := h.mono ht'
    have h2 := h.period 0
    rw [zero_add] at h2
    unfold C
    omega
  have H := missed_mul t C hc (2*k).toNat
  have K := missed_mul (2*k) p h.period t.toNat
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ 2*k),mul_comm (2*k) t] at H
  rw [Int.toNat_of_nonneg ht.le] at K
  have eq : 2*k*C = t*p := add_left_cancel (H.symm.trans K)
  have hd : p.toNat ∣ (2*k).toNat*C.toNat := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.natCast_mul,Int.toNat_of_nonneg hc0.le,Int.toNat_of_nonneg (by omega : 0 ≤ 2*k),
      Int.toNat_of_nonneg (by omega : 0 ≤ p),eq]
    exact dvd_mul_left _ _
  rcases h.prime.dvd_mul.mp hd with hd|hd
  · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
  · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd

/-- An inclusion between the two strictly increasing sequences must
be an index shift, since they advance by the same amount in one period. -/
private theorem missed_shift (h : Lift k p x)
    (he : ∀ i, hit k x (coarse p x i)) :
    ∃ s : ℤ, ∀ i, fine k x (i+s) = coarse p x i := by
  unfold hit at he
  choose f hf using he
  have fm : StrictMono f := by
    intro i j ij
    apply h.fm.lt_iff_lt.mp
    rw [hf,hf]
    exact h.em ij
  have fp (i : ℤ) : f (i+4*k) = f i + 4*k := by
    apply h.fm.injective
    rw [hf,h.fp,h.ep,hf]
  have mm : Monotone (fun i => f i - i) := by
    apply monotone_int_of_le_succ
    intro i
    have := fm (show i < i+1 by omega)
    omega
  have hh (i : ℤ) : f (i+1) - (i+1) = f i - i := by
    have hk := h.hk
    have h1 := mm (show i ≤ i+1 by omega)
    have h2 := mm (show i+1 ≤ i+4*k by omega)
    dsimp at h1 h2
    rw [fp] at h2
    omega
  refine ⟨f 0,fun i => ?_⟩
  have eq := missed_const (f:=fun i => f i - i) hh i
  rw [show i+f 0=f i by omega,hf]

private theorem missed_gaps (k p : ℤ) (x : ℤ → ℤ) (i : ℤ) :
    gap (fine k x) (2*i) = gap x i ∧
    gap (fine k x) (2*i+1) = gap x (i+k) ∧
    gap (coarse p x) (2*i) = gap x (i+1) ∧
    gap (coarse p x) (2*i+1) = gap x i := by
  unfold gap
  rw [show 2*i+1+1=2*(i+1) by omega,f0,f1,f0,e0,e1,e0,
    show i+1+k=i+k+1 by omega,show i+1+1=i+2 by omega]
  omega

theorem missed (h : Lift k p x) (G : ∀ i, hit k x (coarse p x (2*i))) :
    ∃ i, ¬hit k x (coarse p x (2*i+1)) := by
  by_contra! no
  have he (i : ℤ) : hit k x (coarse p x i) := by
    rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with e|e
    · rw [e]; exact G _
    · rw [e]; exact no _
  obtain ⟨s,hs⟩ := missed_shift h he
  have inc (i : ℤ) : gap (fine k x) (i+s) = gap (coarse p x) i := by
    unfold gap
    rw [show i+s+1=i+1+s by omega,hs,hs]
  have hk := h.hk
  let r := s/2
  rcases (show s=2*r ∨ s=2*r+1 by unfold r; omega) with e|e
  · apply missed_aperiodic h (k+1) (by omega) (by omega)
    intro i
    have hi := inc (2*(i+k))
    have hj := inc (2*i+1)
    rw [show 2*(i+k)+s=2*(i+r+k) by omega,(missed_gaps k p x _).1,
      (missed_gaps k p x _).2.2.1,add_assoc i k 1] at hi
    rw [show 2*i+1+s=2*(i+r)+1 by omega,(missed_gaps k p x _).2.1,
      (missed_gaps k p x _).2.2.2] at hj
    exact hi.symm.trans hj
  · apply missed_aperiodic h (k-2) (by omega) (by omega)
    intro i
    have hi := inc (2*(i-1))
    have hj := inc (2*(i+(k-2))+1)
    rw [show 2*(i-1)+s=2*(i-1+r)+1 by omega,(missed_gaps k p x _).2.1,
      (missed_gaps k p x _).2.2.1,sub_add_cancel] at hi
    rw [show 2*(i+(k-2))+1+s=2*(i-1+r+k) by omega,(missed_gaps k p x _).1,
      (missed_gaps k p x _).2.2.2] at hj
    exact hj.symm.trans hi

end SunGap

namespace SunGap
open Finset

private theorem pin_last (f : ℤ → ℕ) {a b : ℤ} (hab : a ≤ b) :
    ∑ i ∈ Ico a (b+1), f i = (∑ i ∈ Ico a b, f i) + f b := by
  have he : Ico a (b+1) = insert b (Ico a b) := by
    ext x
    simp only [mem_insert, mem_Ico]
    omega
  rw [he, sum_insert (by simp), add_comm]

private theorem pin_pairs (f : ℤ → ℕ) {n : ℤ} (hn : 0 ≤ n) :
    ∑ i ∈ Ico 0 (2*n), f i = ∑ i ∈ Ico 0 n, (f (2*i) + f (2*i+1)) := by
  induction n, hn using Int.leInduction with
  | base => simp
  | succ n hn ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,
        pin_last f (by omega), pin_last f (by omega), ih, pin_last _ hn, add_assoc]

/-- Every translate of a full period has the same sum. -/
private theorem pin_period (f : ℤ → ℕ) {n : ℤ} (hn : 0 < n)
    (hp : ∀ i, f (i+n) = f i) (a : ℤ) :
    ∑ i ∈ Ico a (a+n), f i = ∑ i ∈ Ico 0 n, f i := by
  have step (t : ℤ) : ∑ i ∈ Ico (t+1) (t+1+n), f i = ∑ i ∈ Ico t (t+n), f i := by
    have he : Ico t (t+n) = insert t (Ico (t+1) (t+n)) :=
      (insert_Ico_add_one_left_eq_Ico (by omega)).symm
    rw [show t+1+n = t+n+1 by omega, pin_last f (by omega), hp, he,
      sum_insert (by simp), add_comm]
  induction a using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ t _ ih => exact (step t).trans ih
  | pred t _ ih =>
    have h := step (t-1)
    rw [sub_add_cancel] at h
    exact h.symm.trans ih

private theorem pin_count {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x) (l a : ℤ) :
    ((Ico l (l+4*k)).filter fun i => gap (fine k x) i < a).card =
      ((Ico 0 (4*k)).filter fun i => gap (coarse p x) i < a).card := by
  have hk := h.hk
  let s (t : ℤ) : ℕ := if t < a then 1 else 0
  have gp (i : ℤ) : s (gap x (i+2*k)) = s (gap x i) := by
    unfold gap
    rw [show i+2*k+1 = i+1+2*k by omega, h.period, h.period, add_sub_add_right_eq_sub]
  have fp (i : ℤ) : s (gap (fine k x) (i+4*k)) = s (gap (fine k x) i) := by
    unfold gap
    rw [show i+4*k+1 = i+1+4*k by omega, h.fp, h.fp, add_sub_add_right_eq_sub]
  have shift (b : ℤ) : (∑ i ∈ Ico 0 (2*k), s (gap x (i+b))) =
      ∑ i ∈ Ico 0 (2*k), s (gap x i) := by
    rw [sum_Ico_add' (fun i => s (gap x i)), zero_add, add_comm (2*k)]
    exact pin_period _ (by omega) gp b
  have fe (i : ℤ) : gap (fine k x) (2*i) = gap x i := by
    unfold gap
    rw [f1,f0]
    omega
  have fo (i : ℤ) : gap (fine k x) (2*i+1) = gap x (i+k) := by
    unfold gap
    rw [show 2*i+1+1 = 2*(i+1) by omega, f0, f1,
      show i+1+k = i+k+1 by omega]
    omega
  have ce (i : ℤ) : gap (coarse p x) (2*i) = gap x (i+1) := by
    unfold gap
    rw [e1,e0,show i+1+1 = i+2 by omega]
    omega
  have co (i : ℤ) : gap (coarse p x) (2*i+1) = gap x i := by
    unfold gap
    rw [show 2*i+1+1 = 2*(i+1) by omega,e0,e1,show i+1+1 = i+2 by omega]
    omega
  rw [card_filter,card_filter]
  change ∑ i ∈ Ico l (l+4*k), s (gap (fine k x) i) =
    ∑ i ∈ Ico 0 (4*k), s (gap (coarse p x) i)
  rw [pin_period _ (by omega) fp, show 4*k = 2*(2*k) by omega,
      pin_pairs (n := 2*k) _ (by omega), pin_pairs (n := 2*k) _ (by omega)]
  simp only [fe,fo,ce,co,sum_add_distrib]
  rw [shift,shift]

/-- Both endpoints of any sufficiently short coarse gap appear in the fine list. -/
private theorem pin_endpoints {k p : ℤ} {x : ℤ → ℤ}
    (G : ∀ i, hit k x (coarse p x (2*i)))
    (L : ∀ i, ¬hit k x (coarse p x (2*i+1)) →
      gap x i = gap x (i+1) ∧ gap x 0 ≤ gap x i)
    {j : ℤ} (hj : gap (coarse p x) j < gap x 0) :
    hit k x (coarse p x j) ∧ hit k x (coarse p x (j+1)) := by
  obtain ⟨i, rfl|rfl⟩ : ∃ i, j = 2*i ∨ j = 2*i+1 := ⟨j/2, by omega⟩
  · refine ⟨G i, ?_⟩
    by_contra hm
    obtain ⟨he,hle⟩ := L i hm
    unfold gap at he hle hj
    rw [e1,e0] at hj
    rw [show i+1+1 = i+2 by omega] at he
    omega
  · rw [show 2*i+1+1 = 2*(i+1) by omega]
    refine ⟨?_,G (i+1)⟩
    by_contra hm
    have hle := (L i hm).2
    unfold gap at hle hj
    rw [show 2*i+1+1 = 2*(i+1) by omega,e0,e1,show i+1+1 = i+2 by omega] at hj
    omega

/-- Inject short coarse gaps into short fine gaps by matching their left
endpoints. Equality of the two counts makes the map surjective. -/
private theorem pin_surj {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x)
    (G : ∀ i, hit k x (coarse p x (2*i)))
    (L : ∀ i, ¬hit k x (coarse p x (2*i+1)) →
      gap x i = gap x (i+1) ∧ gap x 0 ≤ gap x i)
    {l : ℤ} (hl : fine k x l = coarse p x 0) :
    ∀ j ∈ Ico l (l+4*k), gap (fine k x) j < gap x 0 →
      ∃ i, gap (coarse p x) i < gap x 0 ∧ fine k x j = coarse p x i := by
  let S := (Ico 0 (4*k)).filter fun i => gap (coarse p x) i < gap x 0
  let T := (Ico l (l+4*k)).filter fun j => gap (fine k x) j < gap x 0
  have pick : ∀ i ∈ S, ∃ j ∈ T, fine k x j = coarse p x i := by
    intro i hi
    obtain ⟨hI,hg⟩ := mem_filter.mp hi
    obtain ⟨hi0,hik⟩ := mem_Ico.mp hI
    obtain ⟨⟨j,hj⟩,⟨r,hr⟩⟩ := pin_endpoints G L hg
    have hlt : j < r := h.fm.lt_iff_lt.mp (by rw [hj,hr]; exact h.em (by omega))
    refine ⟨j,mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩,?_⟩,hj⟩
    · apply h.fm.le_iff_le.mp
      rw [hl,hj]
      exact h.em.monotone hi0
    · apply h.fm.lt_iff_lt.mp
      rw [hj,h.fp,hl,← h.ep 0,zero_add]
      exact h.em hik
    · have hle : fine k x (j+1) ≤ fine k x r := h.fm.monotone (by omega)
      unfold gap at hg ⊢
      omega
  choose! f hf he using pick
  have hinj : Set.InjOn f ↑S := by
    intro i hi j hj hij
    apply h.em.injective
    rw [← he i hi,← he j hj,hij]
  have hsurj := surjOn_of_injOn_of_card_le f
    (show Set.MapsTo f ↑S ↑T from fun i hi => hf i hi) hinj
    (pin_count h l (gap x 0)).le
  intro j hj hg
  obtain ⟨i,hi,heq⟩ := hsurj (show j ∈ T from mem_filter.mpr ⟨hj,hg⟩)
  exact ⟨i,(mem_filter.mp hi).2,by rw [← heq,he i hi]⟩

/-- For a missed odd term minimizing its adjacent gap, the surrounding
even terms are consecutive in the fine sequence. -/
theorem pinned {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x)
    (G : ∀ i, hit k x (coarse p x (2*i)))
    (L : ∀ i, ¬hit k x (coarse p x (2*i+1)) →
      gap x i = gap x (i+1) ∧ gap x 0 ≤ gap x i)
    (M : ¬hit k x (coarse p x 1)) :
    ∃ l, fine k x l = coarse p x 0 ∧ fine k x (l+1) = coarse p x 2 := by
  have hk := h.hk
  obtain ⟨l,hl⟩ : hit k x (coarse p x 0) := by simpa using G 0
  obtain ⟨u,hu⟩ : hit k x (coarse p x 2) := by simpa using G 1
  have hg : gap x 0 = gap x (0+1) := (L 0 (by simpa using M)).1
  have h0 : gap (coarse p x) 0 = gap x 0 := by
    norm_num [gap,coarse] at hg ⊢
    omega
  have h1 : gap (coarse p x) 1 = gap x 0 := by
    norm_num [gap,coarse]
  have hlu : l < u := h.fm.lt_iff_lt.mp (by rw [hl,hu]; exact h.em (by decide))
  have hut : u < l+4*k := by
    apply h.fm.lt_iff_lt.mp
    rw [hu,h.fp,hl,← h.ep 0]
    exact h.em (by omega)
  -- A short fine gap here would correspond to one of the two coarse
  -- gaps in the interval, but both have exactly the threshold length.
  have long (j : ℤ) (hj : l ≤ j) (hj' : j < u) : gap x 0 ≤ gap (fine k x) j := by
    by_contra! hsmall
    obtain ⟨i,hi,he⟩ := pin_surj h G L hl j
      (mem_Ico.mpr ⟨hj,hj'.trans hut⟩) hsmall
    have hi0 : 0 ≤ i := h.em.le_iff_le.mp (by rw [← hl,← he]; exact h.fm.monotone hj)
    have hi2 : i < 2 := h.em.lt_iff_lt.mp (by rw [← he,← hu]; exact h.fm hj')
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> omega
  refine ⟨l,hl,?_⟩
  by_cases e : l+1 = u
  · rw [e,hu]
  -- A second fine gap forces the missing midpoint to occur.
  have hfirst := long l le_rfl hlu
  have hsecond := long (l+1) (by omega) (by omega)
  have hle : fine k x (l+1+1) ≤ fine k x u := h.fm.monotone (by omega)
  exfalso
  apply M
  refine ⟨l+1,?_⟩
  unfold gap at h0 h1 hfirst hsecond
  norm_num at h0 h1 hfirst hsecond
  omega

end SunGap

namespace SunGap
variable {k p : ℤ} {x : ℤ → ℤ}
def shift (x : ℤ → ℤ) (i j : ℤ) := x (i+j)
theorem Lift.shift (h : Lift k p x) (i : ℤ) : Lift k p (SunGap.shift x i) := by
  refine ⟨h.hk,h.hp,h.prime,?_,?_⟩
  · intro j l lt
    exact h.mono (show i+j < i+l by omega)
  · intro j
    unfold SunGap.shift
    rw [←add_assoc,h.period]
theorem Bad.shift (b : Bad k p x) (i : ℤ) : Bad k p (SunGap.shift x i) := by
  intro f hf
  apply b f
  intro j
  obtain ⟨l,hl⟩ := hf j
  exact ⟨i+l,hl⟩

theorem Bad.flip (b : Bad k p x) : Bad k p (rev x) := by
  intro f hf hi hs
  apply b (fun j => -f j)
  · intro j
    obtain ⟨l,hl⟩ := hf j
    exact ⟨2-l,by rw [hl,rev,neg_neg]⟩
  · intro i j he
    simp only [Int.cast_neg,neg_inj] at he
    exact hi he
  · intro i j he
    simp only [←neg_add,Int.cast_neg,neg_inj] at he
    exact hs he

theorem gap_shift (i j : ℤ) : gap (shift x i) j = gap x (i+j) := by
  simp [shift,gap,add_assoc]
theorem miss_shift (i j : ℤ) (hm : ¬hit k (shift x i) (coarse p (shift x i) (2*j+1))) :
    ¬hit k x (coarse p x (2*(i+j)+1)) := by
  rintro ⟨l,hl⟩
  apply hm
  refine ⟨l-2*i,?_⟩
  rw [e1] at hl ⊢
  unfold fine at hl
  unfold fine shift
  rw [show i+((l-2*i+1)/2) = (l+1)/2 by omega,
      show i+((l-2*i)/2+k) = l/2+k by omega,hl,add_assoc i j 2]
theorem miss_zero (i : ℤ) (hm : ¬hit k x (coarse p x (2*i+1))) :
    ¬hit k (shift x i) (coarse p (shift x i) 1) := by
  rintro ⟨l,hl⟩
  apply hm
  refine ⟨l+2*i,?_⟩
  rw [e1]
  change fine k (shift x i) l = shift x i 0 + shift x i 2 + p at hl
  unfold fine shift at hl
  unfold fine
  rw [show (l+2*i+1)/2 = i+((l+1)/2) by omega,
      show (l+2*i)/2+k = i+(l/2+k) by omega]
  simpa only [add_zero] using hl

def Initial (k p : ℤ) := ∀ y : ℤ → ℤ, Lift k p y → Bad k p y →
  ¬hit k y (coarse p y 1) → Regular k y 2 (gap y 0)

/-- Center a counterexample at a missed midpoint of minimum gap. -/
theorem center (h : Lift k p x) (b : Bad k p x) (init : Initial k p) :
    ∃ (y : ℤ → ℤ) (a J : ℤ), Lift k p y ∧ Bad k p y ∧
    ¬hit k y (coarse p y 1) ∧ Regular k y 2 a ∧ 0 < a ∧
    2 ≤ J ∧ J < k ∧ Mid k p y J a := by
  classical
  have P : ∃ t : ℕ, ∃ i, ¬hit k x (coarse p x (2*i+1)) ∧ (gap x i).toNat = t := by
    obtain ⟨i,hi⟩ := missed h (seam h b)
    exact ⟨_,i,hi,rfl⟩
  obtain ⟨i,hi,he⟩ := Nat.find_spec P
  let y := shift x i
  have H : Lift k p y := h.shift i
  have B : Bad k p y := b.shift i
  have M := miss_zero i hi
  have U := init y H B M
  have L (j : ℤ) (hj : ¬hit k y (coarse p y (2*j+1))) :
      gap y j = gap y (j+1) ∧ gap y 0 ≤ gap y j := by
    have V := init (shift y j) (H.shift j) (B.shift j) (miss_zero j hj)
    have hv := (V 1 (by decide) (by decide)).1
    rw [gap_shift (x := y) j 1,gap_shift (x := y) j 0,add_zero] at hv
    have hh := Nat.find_min' P (m := (gap x (i+j)).toNat) ⟨_,miss_shift i j hj,rfl⟩
    rw [← he] at hh
    refine ⟨hv.symm,?_⟩
    unfold y
    rw [gap_shift,gap_shift,add_zero]
    have hl := h.mono (show i+j < i+j+1 by omega)
    unfold gap at hh ⊢
    omega
  obtain ⟨l,h0,h1⟩ := pinned H (seam H B) L M
  have hk := H.hk
  have pos := H.mono (show 0 < (0:ℤ)+1 by decide)
  have heq := (U 1 (by decide) (by decide)).1
  have foo : coarse p y 1 = fine k y l + gap y 0 ∧
      fine k y (l+1) = fine k y l + 2 * gap y 0 := by
    change fine k y l = coarse p y 0 at h0
    change fine k y (l+1) = coarse p y 2 at h1
    rw [h0,h1]
    norm_num [coarse,gap] at heq ⊢
    omega
  have lt0 : fine k y (2*2) < coarse p y 1 := by
    rw [f0]
    have tmp := H.mono (show 2+k < 0+2*k by omega)
    rw [H.period] at tmp
    change y 2 + y (2+k) < y 0 + y 2 + p
    omega
  have lt1 : coarse p y 1 < fine k y (2*k) := by
    rw [f0, show k+k=0+2*k by omega,H.period]
    have tmp := H.mono (show 2<k by omega)
    change y 0 + y 2 + p < y k + (y 0+p)
    omega
  have hl : 4 ≤ l := by
    by_contra! hlt
    have := H.fm.monotone (show l+1 ≤ 2*2 by omega)
    unfold gap at foo
    omega
  have hu : l < 2*k := by
    by_contra! hlt
    have := H.fm.monotone hlt
    unfold gap at foo
    omega
  refine ⟨y,gap y 0,l/2,H,B,M,U,sub_pos.mpr pos,by omega,by omega,?_⟩
  generalize heJ : l/2 = J
  by_cases ev : l=2*J
  · left
    rw [←ev]
    refine ⟨?_,foo.1⟩
    have hf := foo.2
    rw [show l+1=2*J+1 by omega,f1,ev,f0] at hf
    unfold gap at hf ⊢
    omega
  · right
    have hv : l=2*J+1 := by omega
    rw [←hv]
    refine ⟨?_,foo.1⟩
    have hf := foo.2
    rw [show l+1=2*(J+1) by omega, f0,hv,f1,
        show J+1+k=k+J+1 by omega,show J+k=k+J by omega] at hf
    unfold gap at hf ⊢
    omega

end SunGap

namespace SunGap
open Finset

private theorem pp_Z (k : ℤ) (x : ℤ → ℤ) (j : ℤ) :
    fine k x (2*j) = x j + x (k+j) := by
  rw [f0, add_comm j k]

/-- Auxiliary path through columns 0,...,m, ending just before the
last column in the second row. Only a gap below its largest cross sum
is needed for propagation. -/
private def PP (k p : ℤ) (x : ℤ → ℤ) (m a : ℤ) : Prop :=
  ∃ S, Walk k p x (k+(m-1)) (block k m) S ∧
    ∀ y ∈ S, y = coarse p x 1 ∨ (fine k x 0 ≤ y ∧
      (y ≤ fine k x (2*m)-a ∨ y = fine k x (2*m)))

private theorem pp_base2 {k p a : ℤ} {x : ℤ → ℤ}
    (h : Lift k p x) (ha : 0 < a) (lt : fine k x (2*2) < coarse p x 1)
    (u : Regular k x 2 a) : PP k p x 2 a := by
  have hk := h.hk
  have h0 := u 0 (by decide) (by decide)
  have h1 := u 1 (by decide) (by decide)
  norm_num [PairUniform,gap,add_assoc] at h0 h1
  rw [pp_Z] at lt
  norm_num [coarse] at lt
  have w : Walk k p x k {k} ∅ := .base
  have w := w.step 0 (x k+x 0)
    (by simp; omega) (by simp) (.inl rfl)
  have w := w.step 2 (x 0+x 2+p)
    (by simp; omega) (by simp; omega) (.inr rfl)
  have w := w.step (k+2) (x 2+x (k+2))
    (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 1 (x (k+2)+x 1)
    (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+1) (x 1+x (k+1))
    (by simp; omega) (by simp; omega) (.inl rfl)
  have hv : insert (k+1) (insert 1 (insert (k+2) (insert 2 (insert 0 ({k}))))) = block k 2 := by
    ext i
    simp [block]
    omega
  rw [hv] at w
  refine ⟨_,w,?_⟩
  intro y hy
  simp at hy
  rw [pp_Z]
  norm_num [fine,coarse]
  omega

private theorem pp_base3 {k p a : ℤ} {x : ℤ → ℤ}
    (h : Lift k p x) (ha : 0 < a) (lt : fine k x (2*3) < coarse p x 1)
    (u : Regular k x 3 a) : PP k p x 3 a := by
  have hk := h.hk
  have h0 := u 0 (by decide) (by decide)
  have h1 := u 1 (by decide) (by decide)
  have h2 := u 2 (by decide) (by decide)
  norm_num [PairUniform,gap,add_assoc] at h0 h1 h2
  rw [pp_Z] at lt
  norm_num [coarse] at lt
  have w : Walk k p x k {k} ∅ := .base
  have w := w.step 0 (x k+x 0)
    (by simp; omega) (by simp) (.inl rfl)
  have w := w.step 2 (x 0+x 2+p)
    (by simp; omega) (by simp; omega) (.inr rfl)
  have w := w.step (k+1) (x 2+x (k+1))
    (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 1 (x (k+1)+x 1)
    (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+3) (x 1+x (k+3))
    (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 3 (x (k+3)+x 3)
    (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+2) (x 3+x (k+2))
    (by simp; omega) (by simp; omega) (.inl rfl)
  have hv : insert (k+2) (insert 3 (insert (k+3) (insert 1 (insert (k+1) (insert 2 (insert 0 ({k}))))))) = block k 3 := by
    ext i
    simp [block]
    omega
  rw [hv] at w
  refine ⟨_,w,?_⟩
  intro y hy
  simp at hy
  rw [pp_Z]
  norm_num [fine,coarse]
  omega

private theorem pp_exception {k p a : ℤ} {x : ℤ → ℤ}
    (h : Lift k p x) (B : Blocked k p x) (ha : 0 < a)
    (lt : fine k x (2*3) < coarse p x 1) (u : Regular k x 2 a)
    (hu : gap x 2 = a) (hn : gap x (k+2) ≠ a) :
    gap x (k+2) = 2*a := by
  by_contra he
  have hd := h.mono (show k+2 < k+3 by omega)
  norm_num [gap,add_assoc] at he hu hn
  have hk := h.hk
  have h0 := u 0 (by decide) (by decide)
  have h1 := u 1 (by decide) (by decide)
  norm_num [PairUniform,gap,add_assoc] at h0 h1
  rw [pp_Z] at lt
  norm_num [coarse] at lt
  have w : Walk k p x k {k} ∅ := .base
  have w := w.step 2 (x k+x 2)
    (by simp; omega) (by simp) (.inl rfl)
  have w := w.step 0 (x 2+x 0+p)
    (by simp; omega) (by simp; omega) (.inr rfl)
  have w := w.step (k+1) (x 0+x (k+1))
    (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 3 (x (k+1)+x 3)
    (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+2) (x 3+x (k+2))
    (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 1 (x (k+2)+x 1)
    (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+3) (x 1+x (k+3))
    (by simp; omega) (by simp; omega) (.inl rfl)
  have hv : insert (k+3) (insert 1 (insert (k+2) (insert 3 (insert (k+1) (insert 0 (insert 2 ({k}))))))) = block k 3 := by
    ext i
    simp [block]
    omega
  rw [hv] at w
  apply B 3 (by decide) (by omega) _ w
  intro y hy
  simp at hy
  rw [pp_Z]
  norm_num [fine,coarse]
  omega


/-- Append the columns m+2 and m+1 in reverse order. -/
private theorem pp_add_two {k p a m : ℤ} {x : ℤ → ℤ}
    (h : Lift k p x) (hm : 2 ≤ m) (hk : m+2 < k) (ha : 0 < a)
    (lt : fine k x (2*(m+2)) < coarse p x 1)
    (u : Regular k x (m+2) a) (prev : PP k p x m a) : PP k p x (m+2) a := by
  obtain ⟨S,w,hs⟩ := prev
  have hb := h.fm.monotone (show 0 ≤ 2*m by omega)
  simp only [pp_Z] at hb hs lt
  have h0 := (u (m-1) (by omega) (by omega)).2
  obtain ⟨h1,h2⟩ := u m (by omega) (by omega)
  obtain ⟨h3,h4⟩ := u (m+1) (by omega) (by omega)
  unfold gap at h0 h1 h2 h3 h4
  rw [show k+(m-1)+1 = k+m by omega] at h0
  rw [add_assoc] at h2
  rw [show m+1+1 = m+2 by omega] at h3
  rw [show k+(m+1)+1 = k+(m+2) by omega] at h4
  have free (y : ℤ) (hl : x m+x (k+m) < y) (hu : y ≤ x (m+2)+x (k+(m+2))) :
      y ∉ S := by
    intro hy
    have := hs y hy
    omega
  have w := w.step (m+2) (x (k+(m-1))+x (m+2))
    (by simp only [block, mem_union, mem_Icc]; omega)
    (free (x (k+(m-1))+x (m+2)) (by omega) (by omega)) (.inl rfl)
  have w := w.step (k+(m+2)) (x (m+2)+x (k+(m+2)))
    (by simp only [block, mem_insert, mem_union, mem_Icc]; omega)
    (by simp only [mem_insert, not_or]; exact ⟨by omega, free (x (m+2)+x (k+(m+2))) (by omega) (by omega)⟩) (.inl rfl)
  have w := w.step (m+1) (x (k+(m+2))+x (m+1))
    (by simp only [block, mem_insert, mem_union, mem_Icc]; omega)
    (by simp only [mem_insert, not_or]; exact ⟨by omega, ⟨by omega, free (x (k+(m+2))+x (m+1)) (by omega) (by omega)⟩⟩) (.inl rfl)
  have w := w.step (k+(m+1)) (x (m+1)+x (k+(m+1)))
    (by simp only [block, mem_insert, mem_union, mem_Icc]; omega)
    (by simp only [mem_insert, not_or]; exact ⟨by omega, ⟨by omega, ⟨by omega, free (x (m+1)+x (k+(m+1))) (by omega) (by omega)⟩⟩⟩) (.inl rfl)
  have hv : (insert (k+(m+1)) (insert (m+1) (insert (k+(m+2)) (insert (m+2) (block k m))))) = block k (m+2) := by
    ext i
    simp only [block, mem_insert, mem_union, mem_Icc]
    omega
  rw [hv] at w
  nth_rw 1 [show k+(m+1) = k+(m+2-1) by omega] at w
  refine ⟨_,w,?_⟩
  intro y hy
  rw [pp_Z]
  simp only [mem_insert] at hy
  rcases hy with rfl|rfl|rfl|rfl|hy
  all_goals first | omega | have := hs y hy; omega


private theorem pp_build {k p a m : ℤ} {x : ℤ → ℤ}
    (h : Lift k p x) (hm : 2 ≤ m) (hk : m < k) (ha : 0 < a)
    (lt : fine k x (2*m) < coarse p x 1)
    (u : Regular k x m a) : PP k p x m a := by
  generalize he : (m-2).toNat = n
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    by_cases h2 : m = 2
    · subst m
      exact pp_base2 h ha lt u
    by_cases h3 : m = 3
    · subst m
      exact pp_base3 h ha lt u
    have prev : PP k p x (m-2) a := ih (m-2-2).toNat (by omega) (by omega) (by omega)
      ((h.fm (show 2*(m-2) < 2*m by omega)).trans lt)
      (fun i hi hi' => u i hi (by omega)) rfl
    have eq : m-2+2 = m := by omega
    rw [← eq]
    apply pp_add_two h (by omega) (by omega) ha
    · rwa [eq]
    · rwa [eq]
    · exact prev

/-- Extending the auxiliary path by the next column forces the first
gap of that column to be a. -/
private theorem pp_first {k p a m : ℤ} {x : ℤ → ℤ}
    (h : Lift k p x) (B : Blocked k p x)
    (hm : 2 ≤ m) (hk : m+1 < k) (ha : 0 < a)
    (lt : fine k x (2*(m+1)) < coarse p x 1)
    (u : Regular k x m a) : gap x m = a := by
  by_contra hn
  obtain ⟨S,w,hs⟩ := pp_build h hm (by omega) ha
    ((h.fm (show 2*m < 2*(m+1) by omega)).trans lt) u
  have hb := h.fm.monotone (show 0 ≤ 2*m by omega)
  simp only [pp_Z] at hb hs lt
  have hd := (u (m-1) (by omega) (by omega)).2
  unfold gap at hd hn
  rw [show k+(m-1)+1 = k+m by omega] at hd
  have hc := h.mono (show m < m+1 by omega)
  have he := h.mono (show k+m < k+(m+1) by omega)
  have w := w.step (m+1) (x (k+(m-1))+x (m+1))
    (by simp only [block, mem_union, mem_Icc]; omega)
    (by intro hy; have := hs _ hy; omega) (.inl rfl)
  have w := w.step (k+(m+1)) (x (m+1)+x (k+(m+1)))
    (by simp only [block, mem_insert, mem_union, mem_Icc]; omega)
    (by rw [mem_insert]; rintro (e|hy); · omega
        have := hs _ hy
        omega) (.inl rfl)
  have hv : insert (k+(m+1)) (insert (m+1) (block k m)) = block k (m+1) := by
    ext i
    simp only [block, mem_insert, mem_union, mem_Icc]
    omega
  rw [hv] at w
  apply B (m+1) (by omega) hk _ w
  intro y hy
  rw [pp_Z]
  simp only [mem_insert] at hy
  rcases hy with rfl|rfl|hy
  · omega
  · have hb' := h.fm.monotone (show 0 ≤ 2*(m-1) by omega)
    rw [pp_Z] at hb'
    have := h.mono (show m-1 < m+1 by omega)
    omega
  · have := hs _ hy
    omega

/-- Starting with the auxiliary path one column earlier forces the
second gap of the next column. -/
private theorem pp_second {k p a m : ℤ} {x : ℤ → ℤ}
    (h : Lift k p x) (B : Blocked k p x)
    (hm : 3 ≤ m) (hk : m+1 < k) (ha : 0 < a)
    (lt : fine k x (2*(m+1)) < coarse p x 1)
    (u : Regular k x m a) (hc : gap x m = a) : gap x (k+m) = a := by
  by_contra hn
  obtain ⟨S,w,hs⟩ := pp_build h (show 2 ≤ m-1 by omega) (by omega) ha
    ((h.fm (show 2*(m-1) < 2*(m+1) by omega)).trans lt)
    (fun i hi hi' => u i hi (by omega))
  have hb := h.fm.monotone (show 0 ≤ 2*(m-1) by omega)
  simp only [pp_Z] at hb hs lt
  have h0 := (u (m-1-1) (by omega) (by omega)).2
  obtain ⟨h1,h2⟩ := u (m-1) (by omega) (by omega)
  unfold gap at h0 h1 h2 hc hn
  rw [show k+(m-1-1)+1 = k+(m-1) by omega] at h0
  rw [show m-1+1 = m by omega] at h1
  rw [show k+(m-1)+1 = k+m by omega] at h2
  rw [add_assoc] at hn
  have hd := h.mono (show k+m < k+(m+1) by omega)
  have free (y : ℤ) (hl : x (m-1)+x (k+(m-1)) < y) (hu : y ≤ x (m+1)+x (k+(m+1))) :
      y ∉ S := by
    intro hy
    have := hs y hy
    omega
  have w := w.step (m+1) (x (k+(m-1-1))+x (m+1))
    (by simp only [block, mem_union, mem_Icc]; omega)
    (free (x (k+(m-1-1))+x (m+1)) (by omega) (by omega)) (.inl rfl)
  have w := w.step (k+m) (x (m+1)+x (k+m))
    (by simp only [block, mem_insert, mem_union, mem_Icc]; omega)
    (by simp only [mem_insert, not_or]; exact ⟨by omega, free (x (m+1)+x (k+m)) (by omega) (by omega)⟩) (.inl rfl)
  have w := w.step m (x (k+m)+x m)
    (by simp only [block, mem_insert, mem_union, mem_Icc]; omega)
    (by simp only [mem_insert, not_or]; exact ⟨by omega, ⟨by omega, free (x (k+m)+x m) (by omega) (by omega)⟩⟩) (.inl rfl)
  have w := w.step (k+(m+1)) (x m+x (k+(m+1)))
    (by simp only [block, mem_insert, mem_union, mem_Icc]; omega)
    (by simp only [mem_insert, not_or]; exact ⟨by omega, ⟨by omega, ⟨by omega, free (x m+x (k+(m+1))) (by omega) (by omega)⟩⟩⟩) (.inl rfl)
  have hv : (insert (k+(m+1)) (insert m (insert (k+m) (insert (m+1) (block k (m-1)))))) = block k (m+1) := by
    ext i
    simp only [block, mem_insert, mem_union, mem_Icc]
    omega
  rw [hv] at w
  apply B (m+1) (by omega) hk _ w
  intro y hy
  rw [pp_Z]
  simp only [mem_insert] at hy
  rcases hy with rfl|rfl|rfl|rfl|hy
  all_goals first | omega | have := hs y hy; omega


/-- Uniformity continues up to the pinned column unless the very first
extension has second gap twice as large as usual. -/
theorem propagate {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x) (B : Blocked k p x)
    (J a : ℤ) (hj : 2 ≤ J) (hu : J < k) (ha : 0 < a)
    (lt : fine k x (2*J) < coarse p x 1) (u : Regular k x 2 a) :
    Regular k x J a ∨ (3 ≤ J ∧ gap x 2 = a ∧ gap x (k+2) = 2*a) := by
  suffices H : ∀ m : ℤ, 2 ≤ m → m ≤ J →
      Regular k x m a ∨ (3 ≤ m ∧ gap x 2 = a ∧ gap x (k+2) = 2*a) from H J hj le_rfl
  intro m hm
  induction m, hm using Int.leInduction with
  | base => exact fun _ => .inl u
  | succ m hm ih =>
    intro hle
    rcases ih (by omega) with reg | ⟨hl,he,hf⟩
    · have hlt : fine k x (2*(m+1)) < coarse p x 1 :=
        (h.fm.monotone (show 2*(m+1) ≤ 2*J by omega)).trans_lt lt
      have hc := pp_first h B hm (by omega) ha hlt reg
      by_cases hd : gap x (k+m) = a
      · left
        intro i hi hi'
        rcases lt_or_eq_of_le (show i ≤ m by omega) with h'|rfl
        · exact reg _ hi h'
        · exact ⟨hc,hd⟩
      have he : m = 2 := by
        by_contra hn
        exact hd (pp_second h B (by omega) (by omega) ha hlt reg hc)
      subst m
      exact .inr ⟨by omega,hc,pp_exception h B ha hlt reg hc hd⟩
    · exact .inr ⟨by omega,he,hf⟩

end SunGap

namespace SunGap
open Finset
variable {k p : ℤ} {x : ℤ → ℤ}

private theorem four_finish (B : Blocked k p x) (hk : 4 < k)
    {V S : Finset ℤ} (w : Walk k p x (k+4) V S)
    (hv : V = block k 4)
    (hs : ∀ y ∈ S, y = x 0+x 2+p ∨ (x 0+x k ≤ y ∧ y ≤ x 4+x (k+4))) : False := by
  rw [hv] at w
  apply B 4 (by decide) hk _ w
  simpa [fine,coarse,add_comm] using hs

private theorem fourA (hk : 4 < k) (B : Blocked k p x) (a C D : ℤ)
    (ha : 0 < a) (hc : 0 < C) (hd : 0 < D)
    (u1 : x 1 = x 0 + a) (u2 : x 2 = x 0 + 2*a) (u3 : x 3 = x 0 + 3*a)
    (u4 : x 4 = x 0 + 3*a + C)
    (v1 : x (k+1) = x k + a) (v2 : x (k+2) = x k + 2*a)
    (v3 : x (k+3) = x k + 4*a) (v4 : x (k+4) = x k + 4*a + D)
    (h1 : C ≠ a) (h2 : C ≠ 2*a)
    (T : x 0+x 2+p = x 0+x k+8*a+C ∧ D=2*a ∨
      x 0+x k+7*a+C+D < x 0+x 2+p) : False := by
  have w : Walk k p x k {k} ∅ := .base
  have w := w.step 0 (x k+x 0) (by simp; omega) (by simp) (.inl rfl)
  have w := w.step 2 (x 0+x 2+p) (by simp; omega) (by simp; omega) (.inr rfl)
  have w := w.step (k+3) (x 2+x (k+3)) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 3 (x (k+3)+x 3) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+1) (x 3+x (k+1)) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 1 (x (k+1)+x 1) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+2) (x 1+x (k+2)) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 4 (x (k+2)+x 4) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+4) (x 4+x (k+4)) (by simp; omega) (by simp; omega) (.inl rfl)
  refine four_finish B hk w ?_ ?_
  · ext i; simp [block]; omega
  · intro y hy; simp at hy; omega

private theorem fourB (hk : 4 < k) (B : Blocked k p x) (a C D : ℤ)
    (ha : 0 < a) (hc : 0 < C) (hd : 0 < D)
    (u1 : x 1 = x 0 + a) (u2 : x 2 = x 0 + 2*a) (u3 : x 3 = x 0 + 3*a)
    (u4 : x 4 = x 0 + 3*a + C)
    (v1 : x (k+1) = x k + a) (v2 : x (k+2) = x k + 2*a)
    (v3 : x (k+3) = x k + 4*a) (v4 : x (k+4) = x k + 4*a + D)
    (h1 : C = a ∨ C = 2*a) (h2 : C ≠ D)
    (T : x 0+x 2+p = x 0+x k+8*a ∧ C=2*a ∧ D≠a ∨
      x 0+x k+7*a+C+D < x 0+x 2+p) : False := by
  have w : Walk k p x k {k} ∅ := .base
  have w := w.step 0 (x k+x 0) (by simp; omega) (by simp) (.inl rfl)
  have w := w.step 2 (x 0+x 2+p) (by simp; omega) (by simp; omega) (.inr rfl)
  have w := w.step (k+2) (x 2+x (k+2)) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 1 (x (k+2)+x 1) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+1) (x 1+x (k+1)) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 4 (x (k+1)+x 4) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+3) (x 4+x (k+3)) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 3 (x (k+3)+x 3) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+4) (x 3+x (k+4)) (by simp; omega) (by simp; omega) (.inl rfl)
  refine four_finish B hk w ?_ ?_
  · ext i; simp [block]; omega
  · intro y hy; simp at hy; omega

private theorem fourC (hk : 4 < k) (B : Blocked k p x) (a C D : ℤ)
    (ha : 0 < a) (hd : 0 < D)
    (u1 : x 1 = x 0 + a) (u2 : x 2 = x 0 + 2*a) (u3 : x 3 = x 0 + 3*a)
    (u4 : x 4 = x 0 + 3*a + C)
    (v1 : x (k+1) = x k + a) (v2 : x (k+2) = x k + 2*a)
    (v3 : x (k+3) = x k + 4*a) (v4 : x (k+4) = x k + 4*a + D)
    (h1 : C = a) (h2 : D = a)
    (T : x 0+x k+7*a+C+D < x 0+x 2+p) : False := by
  have w : Walk k p x k {k} ∅ := .base
  have w := w.step 1 (x k+x 1) (by simp; omega) (by simp) (.inl rfl)
  have w := w.step (k+2) (x 1+x (k+2)) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 0 (x (k+2)+x 0) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 2 (x 0+x 2+p) (by simp; omega) (by simp; omega) (.inr rfl)
  have w := w.step (k+3) (x 2+x (k+3)) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 3 (x (k+3)+x 3) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+1) (x 3+x (k+1)) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 4 (x (k+1)+x 4) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+4) (x 4+x (k+4)) (by simp; omega) (by simp; omega) (.inl rfl)
  refine four_finish B hk w ?_ ?_
  · ext i; simp [block]; omega
  · intro y hy; simp at hy; omega

theorem fourPath (h : Lift k p x) (B : Blocked k p x) (J a : ℤ)
    (hj : 3 ≤ J) (hu : J < k) (ha : 0 < a) (u : Regular k x 2 a)
    (c : gap x 2 = a) (d : gap x (k+2) = 2*a) (hm : Mid k p x J a) :
    (J = 3 ∧ (gap x J = a ∨ gap x J = 2*a) ∧ (gap x (k+J) = a ∨ gap x (k+J) = 2*a)) ∨
    (4 ≤ J ∧ gap x 3 = 2*a ∧ gap x (k+3) = 2*a) := by
  let C := gap x 3
  let D := gap x (k+3)
  have hc : 0 < C := sub_pos.mpr (h.mono (by omega))
  have hd : 0 < D := sub_pos.mpr (h.mono (by omega))
  obtain ⟨l0,r0⟩ := u 0 le_rfl (by decide)
  obtain ⟨l1,r1⟩ := u 1 (by decide) (by decide)
  norm_num [gap,add_assoc] at l0 l1 r0 r1 c d
  have u1 : x 1 = x 0 + a := by omega
  have u2 : x 2 = x 0 + 2*a := by omega
  have u3 : x 3 = x 0 + 3*a := by omega
  have u4 : x 4 = x 0 + 3*a + C := by
    have H : C = x 4 - x 3 := rfl
    omega
  have v1 : x (k+1) = x k + a := by omega
  have v2 : x (k+2) = x k + 2*a := by omega
  have v3 : x (k+3) = x k + 4*a := by omega
  have v4 : x (k+4) = x k + 4*a + D := by
    have H : D = x (k+4) - x (k+3) := by
      unfold D gap
      rw [show k+3+1=k+4 by omega]
    omega
  rcases hj.eq_or_lt with hJ|hJ
  · subst J
    left
    refine ⟨rfl,?_⟩
    change (C=a ∨ C=2*a) ∧ (D=a ∨ D=2*a)
    have H : (C=2*a ∧ x 0+x 2+p = x 0+x k+8*a) ∨
        (D=2*a ∧ x 0+x 2+p = x 0+x k+8*a+C) := by
      rcases hm with ⟨he,ht⟩|⟨he,ht⟩
      · refine Or.inl ⟨he,?_⟩
        rw [f0,add_comm 3 k] at ht
        norm_num [coarse] at ht
        omega
      · refine Or.inr ⟨he,?_⟩
        rw [f1,add_comm 3 k] at ht
        norm_num [coarse] at ht
        omega
    by_cases hk : k = 4
    · have hlast := h.period 0
      rw [show 0+2*k=k+4 by omega] at hlast
      omega
    have hk' : 4 < k := by omega
    rcases H with ⟨hC,hT⟩|⟨hD,hT⟩
    · refine ⟨Or.inr hC,?_⟩
      by_contra! hne
      exact fourB hk' B a C D ha hc hd u1 u2 u3 u4 v1 v2 v3 v4
        (Or.inr hC) (by omega) (Or.inl ⟨hT,hC,hne.1⟩)
    · refine ⟨?_,Or.inr hD⟩
      by_contra! hne
      exact fourA hk' B a C D ha hc hd u1 u2 u3 u4 v1 v2 v3 v4
        hne.1 hne.2 (Or.inl ⟨hT,hD⟩)
  · have hk : 4 < k := by omega
    have hT : x 0+x k+7*a+C+D < x 0+x 2+p := by
      have hF : fine k x (2*4) < coarse p x 1 := by
        rcases hm with ⟨_,ht⟩|⟨_,ht⟩
        · exact lt_of_le_of_lt (h.fm.monotone (by omega : 2*4 ≤ 2*J)) (by omega)
        · exact lt_of_le_of_lt (h.fm.monotone (by omega : 2*4 ≤ 2*J+1)) (by omega)
      rw [f0,add_comm 4 k] at hF
      norm_num [coarse] at hF
      omega
    have hC : C=a ∨ C=2*a := by
      by_contra! hne
      exact fourA hk B a C D ha hc hd u1 u2 u3 u4 v1 v2 v3 v4
        hne.1 hne.2 (Or.inr hT)
    have hD : C=D := by
      by_contra hne
      exact fourB hk B a C D ha hc hd u1 u2 u3 u4 v1 v2 v3 v4
        hC hne (Or.inr hT)
    right
    change 4 ≤ J ∧ C=2*a ∧ D=2*a
    rcases hC with hC|hC
    · exact (fourC hk B a C D ha hd u1 u2 u3 u4 v1 v2 v3 v4
        hC (hD.symm.trans hC) hT).elim
    · omega

end SunGap

namespace SunGap
open Finset
variable {k p : ℤ} {x : ℤ → ℤ}

private theorem five_finish (B : Blocked k p x) (hk : 5 < k)
    {V S : Finset ℤ} (w : Walk k p x (k+5) V S)
    (hv : V = block k 5)
    (hs : ∀ y ∈ S, y = x 0+x 2+p ∨ (x 0+x k ≤ y ∧ y ≤ x 5+x (k+5))) : False := by
  rw [hv] at w
  apply B 5 (by decide) hk _ w
  simpa [fine,coarse,add_comm] using hs

/- The two paths differ in the penultimate cross sum, which has offset
6a+e or 7a+e from the initial sum. Their forbidden values of e are disjoint. -/
set_option maxHeartbeats 1500000 in
private theorem five_walks (hk : 5 < k) (B : Blocked k p x) (a e : ℤ)
    (ha : 0 < a) (he : 0 < e) (hf : x (k+4) < x (k+5))
    (u1 : x 1 = x 0 + a) (u2 : x 2 = x 0 + 2*a) (u3 : x 3 = x 0 + 3*a)
    (u4 : x 4 = x 0 + 5*a) (u5 : x 5 = x 4 + e)
    (v1 : x (k+1) = x k + a) (v2 : x (k+2) = x k + 2*a)
    (v3 : x (k+3) = x k + 4*a) (v4 : x (k+4) = x k + 6*a)
    (ht4 : x 4 + x (k+4) < x 0+x 2+p) (ht2 : x 5 + x (k+2) < x 0+x 2+p)
    (ht5 : x 5 + x (k+5) ≠ x 0+x 2+p) : False := by
  have w : Walk k p x k {k} ∅ := .base
  have w := w.step 0 (x k+x 0) (by simp; omega) (by simp) (.inl rfl)
  have w := w.step 2 (x 0+x 2+p) (by simp; omega) (by simp; omega) (.inr rfl)
  by_cases h : e = a ∨ e = 3*a ∨ e = 5*a
  · -- E
    have w := w.step (k+3) (x 2+x (k+3)) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step 1 (x (k+3)+x 1) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step (k+1) (x 1+x (k+1)) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step 3 (x (k+1)+x 3) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step (k+4) (x 3+x (k+4)) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step 4 (x (k+4)+x 4) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step (k+2) (x 4+x (k+2)) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step 5 (x (k+2)+x 5) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step (k+5) (x 5+x (k+5)) (by simp; omega) (by simp; omega) (.inl rfl)
    refine five_finish B hk w ?_ ?_
    · ext i; simp [block]; omega
    · intro y hy; simp at hy; omega
  · -- D
    have w := w.step (k+2) (x 2+x (k+2)) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step 1 (x (k+2)+x 1) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step (k+3) (x 1+x (k+3)) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step 3 (x (k+3)+x 3) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step (k+4) (x 3+x (k+4)) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step 4 (x (k+4)+x 4) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step (k+1) (x 4+x (k+1)) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step 5 (x (k+1)+x 5) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step (k+5) (x 5+x (k+5)) (by simp; omega) (by simp; omega) (.inl rfl)
    refine five_finish B hk w ?_ ?_
    · ext i; simp [block]; omega
    · intro y hy; simp at hy; omega

/-- For five columns the second seam sum falls strictly between the ninth
and tenth fine sums. For more columns one of the two paths closes the cycle. -/
theorem fivePath {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x) (B : Blocked k p x)
    (G : ∀ i, hit k x (coarse p x (2*i))) (J a : ℤ)
    (hj : 4 ≤ J) (hu : J < k) (ha : 0 < a) (u : Regular k x 2 a)
    (c : gap x 2 = a) (d : gap x (k+2) = 2*a)
    (c3 : gap x 3 = 2*a) (d3 : gap x (k+3) = 2*a) (hm : Mid k p x J a) : False := by
  obtain ⟨c0,d0⟩ := u 0 le_rfl (by decide)
  obtain ⟨c1,d1⟩ := u 1 (by decide) (by decide)
  norm_num [gap,add_assoc] at c0 d0 c1 d1 c d c3 d3
  have u2 : x 2 = x 0 + 2*a := by omega
  have u3 : x 3 = x 0 + 3*a := by omega
  have u4 : x 4 = x 0 + 5*a := by omega
  have v2 : x (k+2) = x k + 2*a := by omega
  have v3 : x (k+3) = x k + 4*a := by omega
  have v4 : x (k+4) = x k + 6*a := by omega
  have e := h.mono (show (4:ℤ) < 5 by decide)
  have f := h.mono (show k+4 < k+5 by omega)
  rcases eq_or_lt_of_le (show 5 ≤ k by omega) with he|hk
  · subst k
    have hJ : J = 4 := by omega
    subst J
    have per := h.period 0
    norm_num [Mid,gap,coarse,fine] at hm per v4
    obtain ⟨l,hl⟩ := G 2
    rcases lt_or_ge l 10 with hr|hr
    · have hle := h.fm.monotone (show l ≤ 9 by omega)
      rw [hl] at hle
      norm_num [coarse,fine] at hle
      omega
    · have hle := h.fm.monotone hr
      rw [hl] at hle
      norm_num [coarse,fine] at hle
      omega
  apply five_walks hk B a (x 5-x 4) ha (by omega) f (by omega) u2 u3 u4
    (by omega) (by omega) v2 v3 v4
  all_goals
    rcases eq_or_lt_of_le hj with he|hl
    · subst J
      norm_num [Mid,gap,coarse,fine,add_assoc,add_comm 4 k] at hm
      omega
    · have hlt : fine k x (2*5) < coarse p x 1 := by
        rcases hm with ⟨_,ht⟩|⟨_,ht⟩
        · have hh := h.fm.monotone (show 2*5 ≤ 2*J by omega)
          omega
        · have hh := h.fm.monotone (show 2*5 ≤ 2*J+1 by omega)
          omega
      rw [f0, add_comm 5 k] at hlt
      norm_num [coarse] at hlt
      omega

end SunGap

namespace SunGap
variable {k p : ℤ} {x : ℤ → ℤ}

/-- A string of equal gaps gives the distance between its endpoints. -/
private theorem normal_run (a i j : ℤ) (hij : i ≤ j)
    (hu : ∀ z, i ≤ z → z < j → gap x z = a) : x j = x i + (j-i)*a := by
  induction j, hij using Int.leInduction with
  | base => simp
  | succ j hij ih =>
    have hg := hu j hij (by omega)
    unfold gap at hg
    have hh := ih (fun z hz h => hu z hz (by omega))
    linear_combination hg + hh

/-- A gap of size at least five cannot be the only gap larger than two.
The even coarse sums cannot jump over this fine interval. -/
private theorem normal_jump (h : Lift k p x) (G : ∀ i, hit k x (coarse p x (2*i)))
    (t : ℤ) (ht : 0 ≤ t) (ht' : t < 2*k) (big : 4 < gap x t)
    (hs : ∀ i, 0 ≤ i → i < 2*k → i ≠ t → gap x i ≤ 2) : False := by
  have hk := h.hk
  have small (i : ℤ) (lo : t - 2*k < i) (hi : i < t) : gap x i ≤ 2 := by
    by_cases hz : 0 ≤ i
    · exact hs i hz (by omega) (by omega)
    have h' := hs (i+2*k) (by omega) (by omega) (by omega)
    unfold gap at h' ⊢
    rw [show i+2*k+1 = i+1+2*k by omega,h.period,h.period] at h'
    omega
  have start : coarse p x (2*(t-2*k+1)) ≤ fine k x (2*t) := by
    rw [e0,f0]
    have h₁ := h.mono (show t - 2*k + 1 < t by omega)
    have h₂ := h.mono (show t - 2*k + 1 + 1 + 2*k < t+k by omega)
    rw [h.period] at h₂
    omega
  have step (i : ℤ) (lo : t-2*k+1 ≤ i) (hi : i ≤ t-1) :
      coarse p x (2*i) ≤ fine k x (2*t) := by
    induction i, lo using Int.leInduction with
    | base => exact start
    | succ i lo ih =>
      have prev := ih (by omega)
      have s₁ := small i (by omega) (by omega)
      have s₂ := small (i+1) (by omega) (by omega)
      have bound : coarse p x (2*(i+1)) < fine k x (2*t+1) := by
        unfold gap at big s₁ s₂
        rw [e0,f0] at prev
        rw [e0,f1]
        omega
      obtain ⟨l,hl⟩ := G (i+1)
      rw [← hl] at bound ⊢
      exact h.fm.monotone (Int.lt_add_one_iff.mp (h.fm.lt_iff_lt.mp bound))
  have last := step (t-1) (by omega) (by omega)
  rw [e0,f0,show t-1+1=t by omega] at last
  have hh := h.mono (show t+k < t-1+2*k by omega)
  rw [h.period] at hh
  omega

theorem normal_impossible (h : Lift k p x) (G : ∀ i, hit k x (coarse p x (2*i)))
    (a J : ℤ) (ha : 0 < a) (hj : 2 ≤ J) (hu : J < k)
    (U : ∀ i, 0 ≤ i → i < k → i ≠ J → gap x i = a ∧ gap x (k+i) = a)
    (M : (gap x J = 2*a ∧ coarse p x 1 = fine k x (2*J) + a) ∨
      (gap x (k+J) = 2*a ∧ coarse p x 1 = fine k x (2*J+1) + a)) : False := by
  have hp := h.hp
  have hk := h.hk
  have x₂ := normal_run a 0 2 (by omega)
    (fun z hz h' => (U z hz (by omega) (by omega)).1)
  have xj := normal_run a 0 J (by omega)
    (fun z hz h' => (U z hz (by omega) (by omega)).1)
  have xk := normal_run a (J+1) k (by omega)
    (fun z hz h' => (U z (by omega) h' (by omega)).1)
  have xkj := normal_run (x:=x) a k (k+J) (by omega) (by
    intro z hz h'
    simpa using (U (z-k) (by omega) (by omega) (by omega)).2)
  have x2k := normal_run (x:=x) a (k+J+1) (2*k) (by omega) (by
    intro z hz h'
    simpa using (U (z-k) (by omega) (by omega) (by omega)).2)
  have xp : x (2*k) = x 0 + p := by simpa using h.period 0
  have sum : p = 2*(k-1)*a + gap x J + gap x (k+J) := by
    unfold gap
    linarith only [xj,xk,xkj,x2k,xp]
  have co : coarse p x 1 = x 0 + x 2 + p := by simpa using e1 p x 0
  have hd : a ∣ p := by
    rcases M with ⟨hc,hm⟩|⟨hc,hm⟩
    · rw [co,f0,show J+k = k+J by omega] at hm
      unfold gap at hc
      refine ⟨2*J+k,?_⟩
      linarith only [x₂,xj,xk,xkj,hc,hm]
    · rw [co,f1,show J+k = k+J by omega] at hm
      rw [hc] at sum
      unfold gap at sum
      refine ⟨3*k-2*J+2,?_⟩
      linarith only [x₂,xj,xk,xkj,sum,hm]
  have ha1 : a = 1 := by
    have ha' := (U 0 (by omega) (by omega) (by omega)).1
    unfold gap at ha'
    have hh := h.mono (show 0+1 < 2*k by omega)
    have hd' : a.natAbs ∣ p.toNat := by
      rw [show p.toNat = p.natAbs by omega]
      exact Int.natAbs_dvd_natAbs.mpr hd
    have := (Nat.dvd_prime h.prime).mp hd'
    omega
  subst a
  have regular (i : ℤ) (hi : 0 ≤ i) (hi' : i < 2*k) (hne : i ≠ J) (hne' : i ≠ k+J) :
      gap x i = 1 := by
    by_cases hlt : i < k
    · exact (U i hi hlt hne).1
    simpa using (U (i-k) (by omega) (by omega) (by omega)).2
  rcases M with ⟨hc,_⟩|⟨hc,_⟩
  · apply normal_jump h G (k+J) (by omega) (by omega) (by omega)
    intro i hi hi' hne
    by_cases he : i = J
    · rw [he,hc]; omega
    rw [regular i hi hi' he hne]
    omega
  · apply normal_jump h G J (by omega) (by omega) (by omega)
    intro i hi hi' hne
    by_cases he : i = k+J
    · rw [he,hc]; omega
    rw [regular i hi hi' hne he]
    omega

end SunGap

namespace SunGap

/-- Summing the two rows of gaps gives p. A common positive divisor that is
 itself a gap is strictly smaller than p and therefore equals one. -/
private lemma exception_divides {k p : ℤ} {x : ℤ → ℤ}
    (h : Lift k p x) (a : ℤ) (ha : 0 < a) (h0 : gap x 0 = a)
    (div : ∀ i, 0 ≤ i → i < k → a ∣ gap x i + gap x (k+i)) : a = 1 := by
  have hk := h.hk
  have total (j : ℤ) : 0 ≤ j → j ≤ k → a ∣ x j - x 0 + (x (k+j) - x k) := by
    induction j using Int.inductionOn' with
    | b => exact 0
    | zero => simp
    | succ i hi ih =>
      intro _ hj
      have hh := dvd_add (ih hi (by omega)) (div i hi (by omega))
      unfold gap at hh
      convert hh using 1 <;> try rfl
      rw [add_assoc k i 1]
      abel
    | pred i hi ih => omega
  have hp := h.period 0
  have hdiv : a ∣ p := by
    convert total k (by omega) le_rfl using 1
    rw [show k+k=0+2*k by omega,hp]
    omega
  have hlt : a < p := by
    have hh := h.mono (show 0+1 < 0+2*k by omega)
    unfold gap at h0
    omega
  have hnat : a.natAbs ∣ p.toNat := by
    rw [show p.toNat = p.natAbs by omega]
    exact Int.natAbs_dvd_natAbs.mpr hdiv
  rcases (Nat.dvd_prime h.prime).mp hnat with he|he <;> omega

/-- The two exceptional columns on either side add at most one unit each,
and the middle column adds at most two. This leaves fewer than five holes. -/
theorem exception_impossible {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x)
    (a J : ℤ) (ha : 0 < a) (hj : 2 ≤ J) (hu : J < k)
    (U : ∀ i, 0 ≤ i → i < k → i ≠ J →
      (gap x i = a ∨ i = k-1 ∧ gap x i = 2*a) ∧ (gap x (k+i) = a ∨ i = 2 ∧ gap x (k+i) = 2*a))
    (M : (gap x J = a ∨ gap x J = 2*a) ∧ (gap x (k+J) = a ∨ gap x (k+J) = 2*a)) : False := by
  have hk := h.hk
  have h0 : gap x 0 = a := by
    have hh := U 0 le_rfl (by omega) (by omega)
    omega
  have hdiv (i : ℤ) (hi : 0 ≤ i) (hik : i < k) : a ∣ gap x i + gap x (k+i) := by
    have hh : (gap x i = a ∨ gap x i = 2*a) ∧ (gap x (k+i) = a ∨ gap x (k+i) = 2*a) := by
      by_cases he : i = J
      · exact he.symm ▸ M
      have := U i hi hik he
      omega
    apply dvd_add
    · rcases hh.1 with h'|h' <;> simp [h']
    · rcases hh.2 with h'|h' <;> simp [h']
  have ha1 := exception_divides h a ha h0 hdiv
  subst a
  have bound (i : ℤ) (hi : 0 ≤ i) (hik : i < k) :
      gap x i + gap x (k+i) ≤
        2 + (if i = J then 2 else 0) + (if i = k-1 then 1 else 0) + (if i = 2 then 1 else 0) := by
    by_cases he : i = J
    · subst i; split_ifs <;> omega
    have := U i hi hik he
    split_ifs <;> omega
  have total (j : ℤ) : 0 ≤ j → j ≤ k →
      x j - x 0 + (x (k+j) - x k) ≤
        2*j + (if j < J+1 then 0 else 2) + (if j < k then 0 else 1) + (if j < 3 then 0 else 1) := by
    induction j using Int.inductionOn' with
    | b => exact 0
    | zero => rw [add_zero k]; split_ifs <;> omega
    | pred i hi ih => omega
    | succ i hi ih =>
      intro _ hj
      have hsum := ih hi (by omega)
      have hh := bound i hi (by omega)
      unfold gap at hh
      rw [← add_assoc k i 1]
      have hinc (b c : ℤ) :
          (if i < b+1 then 0 else c) + (if i = b then c else 0) =
          (if i+1 < b+1 then 0 else c) := by split_ifs <;> omega
      have e1 := hinc J 2
      have e2 := hinc (k-1) 1
      have e3 := hinc 2 1
      rw [sub_add_cancel] at e2
      norm_num at e3
      linarith only [hsum,hh,e1,e2,e3]
  have hp := total k (by omega) le_rfl
  rw [show k+k=0+2*k by omega,h.period] at hp
  have := h.hp
  split_ifs at hp <;> omega
end SunGap

namespace SunGap

def Side (k : ℤ) (x : ℤ → ℤ) (J a : ℤ) :=
  Regular k x J a ∨ (J = 3 ∧ Regular k x 2 a ∧ gap x 2 = a ∧ gap x (k+2) = 2*a ∧
    (gap x J = a ∨ gap x J = 2*a) ∧ (gap x (k+J) = a ∨ gap x (k+J) = 2*a))

private theorem side_bound {k J a : ℤ} {x : ℤ → ℤ} (L : Side k x J a)
    (i : ℤ) (h0 : 0 ≤ i) (hi : i < J) :
    gap x i = a ∧ (gap x (k+i) = a ∨ i = 2 ∧ gap x (k+i) = 2*a) := by
  rcases L with reg|⟨hj,reg,hc,hd,_⟩
  · exact ⟨(reg i h0 hi).1,.inl (reg i h0 hi).2⟩
  by_cases he : i = 2
  · subst i
    exact ⟨hc,.inr ⟨rfl,hd⟩⟩
  obtain ⟨hc',hd'⟩ := reg i h0 (by omega)
  exact ⟨hc',.inl hd'⟩

/-- On reflection, columns to the right of J become columns to the left
of its image and the rows exchange places. Either exception bounds both
central gaps, while two regular sides leave only the central column. -/
theorem both {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x)
    (G : ∀ i, hit k x (coarse p x (2*i))) (a J : ℤ)
    (ha : 0 < a) (hj : 2 ≤ J) (hu : J < k) (hm : Mid k p x J a)
    (L : Side k x J a) (R : Side k (rev x) (k+1-J) a) : False := by
  have pg (i : ℤ) : gap x (i+2*k) = gap x i := by
    unfold gap
    rw [show i+2*k+1=i+1+2*k by omega,h.period,h.period]
    omega
  have left (i : ℤ) : gap (rev x) (k+1-i) = gap x (k+i) := by
    rw [h.flipGap,← pg,show 1-(k+1-i)+2*k=k+i by omega]
  have right (i : ℤ) : gap (rev x) (k+(k+1-i)) = gap x i := by
    rw [h.flipGap,← pg,show 1-(k+(k+1-i))+2*k=i by omega]
  by_cases m : (gap x J = a ∨ gap x J = 2*a) ∧ (gap x (k+J) = a ∨ gap x (k+J) = 2*a)
  · refine exception_impossible h a J ha hj hu ?_ m
    intro i hi hik hij
    rcases lt_or_gt_of_ne hij with lt|gt
    · obtain ⟨hc,hd⟩ := side_bound L i hi lt
      exact ⟨.inl hc,hd⟩
    obtain ⟨hd,hc⟩ := side_bound R (k+1-i) (by omega) (by omega)
    rw [left] at hd
    rw [right] at hc
    exact ⟨hc.imp_right (fun q => ⟨by omega,q.2⟩),.inl hd⟩
  rcases L with regL|⟨_,_,_,_,q⟩
  · rcases R with regR|⟨_,_,_,_,q⟩
    · refine normal_impossible h G a J ha hj hu ?_ hm
      intro i hi hik hij
      rcases lt_or_gt_of_ne hij with lt|gt
      · exact regL i hi lt
      obtain ⟨hd,hc⟩ := regR (k+1-i) (by omega) (by omega)
      exact ⟨(right i).symm.trans hc,(left i).symm.trans hd⟩
    rw [left,right] at q
    exact m q.symm
  exact m q

end SunGap

namespace SunGap

/-- List the residues in increasing order and repeat the list, increasing
    every representative by p after each full period. -/
private theorem sorted_lift {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p))
    {m : ℕ} (hm : S.card = m+m) (hn : 8 ≤ S.card) (hp : S.card + 5 ≤ p) :
    ∃ x : ℤ → ℤ, Lift m p x ∧ ∀ l, (x l : ZMod p) ∈ S := by
  let n : ℤ := S.card
  have hn0 : 0 < n := by unfold n; omega
  have hn2 : 2*(m : ℤ) = n := by unfold n; omega
  let idx (i : ℤ) : Fin S.card := ⟨(i % n).toNat, by
    have hu := Int.emod_lt_of_pos i hn0
    unfold n at *
    omega⟩
  let : LinearOrder S := LinearOrder.lift' (fun a : S => a.val.val)
    (fun _ _ h => Subtype.ext (ZMod.val_injective p h))
  let s : Fin S.card ≃o S := Fintype.orderIsoFinOfCardEq S (Fintype.card_coe S)
  let x (i : ℤ) := ((s (idx i)).val.val : ℤ) + (i/n) * p
  refine ⟨x, ⟨by omega, by omega, by simpa using (Fact.out : p.Prime), ?_, ?_⟩, ?_⟩
  · intro i j hij
    rcases lt_or_eq_of_le (Int.ediv_le_ediv hn0 hij.le) with hlt | he
    · have hq := mul_le_mul_of_nonneg_right (show i/n+1 ≤ j/n by omega)
        (Int.natCast_nonneg p)
      rw [add_mul,one_mul] at hq
      have hv := ZMod.val_lt (s (idx i)).val
      unfold x
      omega
    · have hidx : idx i < idx j := by
        have hi := Int.emod_add_mul_ediv i n
        have hj := Int.emod_add_mul_ediv j n
        have hl := Int.emod_nonneg i hn0.ne'
        rw [he] at hi
        change (i%n).toNat < (j%n).toNat
        omega
      have hv : (s (idx i)).val.val < (s (idx j)).val.val := s.strictMono hidx
      unfold x
      rw [he]
      omega
  · intro i
    have hi : idx (i+n) = idx i := by
      apply Fin.ext
      simp only [idx,Int.add_emod_right]
    unfold x
    rw [hn2,hi,Int.add_ediv_of_dvd_right (dvd_refl n),Int.ediv_self hn0.ne',add_mul,one_mul]
    omega
  · intro l
    simp [x]

/-- Apply an integer-lift ordering theorem to the sorted lift of a finite
    residue set, then read the resulting cycle in the original set. -/
theorem from_lifts (solve : ∀ (k p : ℤ) (x : ℤ → ℤ), Lift k p x → ¬ Bad k p x)
    {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (hn : 8 ≤ S.card)
    (ev : Even S.card) (hp : S.card + 5 ≤ p) :
    ∃ f : Fin S.card ≃ S, Function.Injective (fun i =>
      (f i : ZMod p) + (f (finRotate _ i) : ZMod p)) := by
  obtain ⟨m,hm⟩ := ev
  obtain ⟨x,hx,hs⟩ := sorted_lift S hm hn hp
  have good := solve _ _ x hx
  unfold Bad at good
  rw [show (2*(m : ℤ)).toNat = S.card by omega, Int.toNat_natCast] at good
  by_contra hbad
  apply good
  intro f hf hinj hedge
  have hmem (i : Fin S.card) : (f i : ZMod p) ∈ S := by
    obtain ⟨l,hl⟩ := hf i
    rw [hl]
    exact hs l
  let g (i : Fin S.card) : S := ⟨(f i : ZMod p), hmem i⟩
  have hg : Function.Injective g := fun i j he => hinj (congrArg Subtype.val he)
  let e : Fin S.card ≃ S := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hg,by simp⟩)
  apply hbad
  refine ⟨e,?_⟩
  intro i j he
  apply hedge
  simp only [Int.cast_add]
  exact he

end SunGap

namespace SunGap
variable {k p : ℤ} {x : ℤ → ℤ}
private theorem reflect_initial (h : Lift k p x) (B : Bad k p x)
    (M : ¬hit k x (coarse p x 1)) : Regular k x 2 (gap x 0) := by
  have b := blocked h B M
  have e := start1 h b
  have d := start1 h.flip (blocked h.flip B.flip (h.flipMiss M))
  rw [h.flipGap,h.flipGap,sub_self,show 1-(k+1) = -k by omega] at d
  have P : gap x (-k) = gap x k := by
    have h1 := h.period (-k+1)
    have h0 := h.period (-k)
    rw [show -k+1+2*k=k+1 by omega] at h1
    rw [show -k+2*k=k by omega] at h0
    unfold gap
    omega
  have d' := d.trans P
  have c := start2 h b d' e
  intro i hi hu
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact ⟨rfl,by rw [add_zero,d']⟩
  · exact ⟨c.symm,e.symm.trans c.symm⟩

private theorem left_side (h : Lift k p x) (b : Bad k p x)
    (M : ¬hit k x (coarse p x 1)) (J a : ℤ) (hj : 2 ≤ J) (hu : J < k) (ha : 0 < a)
    (u : Regular k x 2 a) (hm : Mid k p x J a) : Side k x J a := by
  have B := blocked h b M
  have lt : fine k x (2*J) < coarse p x 1 := by
    have := h.fm (show 2*J < 2*J+1 by omega)
    rcases hm with hm|hm <;> omega
  rcases propagate h B J a hj hu ha lt u with H|⟨j,c,d⟩
  · exact .inl H
  rcases fourPath h B J a j hu ha u c d hm with ⟨e,z⟩|⟨jf,c3,d3⟩
  · exact .inr ⟨e,u,c,d,z⟩
  exact False.elim (fivePath h B (seam h b) J a jf hu ha u c d c3 d3 hm)

/-- Local repairs on both sides of the missed midpoint exclude every
failure on a cyclically sorted list with at least five missing residues. -/
theorem solve (k p : ℤ) (x : ℤ → ℤ) (h : Lift k p x) : ¬Bad k p x := by
  intro bad
  obtain ⟨y,a,J,H,B,M,U,ha,hj,hu,mid⟩ := center h bad (fun _ => reflect_initial)
  apply both H (seam H B) a J ha hj hu mid (left_side H B M J a hj hu ha U mid)
  apply left_side H.flip B.flip (H.flipMiss M) _ _ (by omega) (by omega) ha _ (H.flipMid a J mid)
  have V := reflect_initial H.flip B.flip (H.flipMiss M)
  rwa [H.flipGap, sub_zero, (U 1 (by decide) (by decide)).1] at V

end SunGap

namespace SunPrime

/-- Sun's assertion in odd prime order. No density or rectifiability
assumption is needed. The cases through six use the merged parent. -/
theorem prime_order (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hpodd : Odd (Fintype.card G)) (hprime : (Fintype.card G).Prime)
    (A : Finset G) (hlo : 2 < A.card) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  by_cases hn : 7 ≤ A.card
  case neg => exact SunRainbowBases.small_card G hpodd A hlo (by omega)
  rcases Nat.even_or_odd A.card with ev | od
  case inr => exact odd_case hprime A hn od
  by_cases full : A.card+1 = Fintype.card G
  · exact almost_case hprime A hn full
  by_contra hb
  have hc := Finset.card_le_univ A
  obtain ⟨k,hk⟩ := ev
  have hk' : A.card = 2*k := by omega
  have : Fact (Fintype.card G).Prime := ⟨hprime⟩
  let e : G ≃+ ZMod (Fintype.card G) :=
    ((zmodAddCyclicAddEquiv (isAddCyclic_of_prime_card
        (Nat.card_eq_fintype_card (α := G)))).symm).trans
      (ZMod.ringEquivCongr (Nat.card_eq_fintype_card (α := G))).toAddEquiv
  let S := A.image e
  have size : S.card = A.card := Finset.card_image_of_injective _ e.injective
  have hcB : Sᶜ.card = Fintype.card G - A.card := by
    rw [Finset.card_compl,size,ZMod.card]
  have hodd := Nat.odd_iff.mp hpodd
  have h3 : 3 ≤ Sᶜ.card := by omega
  have rat := ratios hpodd e A (by omega : 4 ≤ k) hk' hb
  have h4 := four_holes Sᶜ h3 (by
    intro u hu v hv hvu
    obtain ⟨w, hw, h, _⟩ := rat u hu v hv hvu
    exact ⟨w,hw,h⟩)
  obtain ⟨f,hf⟩ := SunGap.from_lifts SunGap.solve S (by omega)
    (by rw [size]; exact ⟨k,hk⟩) (by omega)
  let a : A → S := fun u => ⟨e u, Finset.mem_image_of_mem e u.property⟩
  have ha : Function.Injective a := fun _ _ he => Subtype.ext (e.injective (congrArg Subtype.val he))
  let E := Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨ha, by rw [Fintype.card_coe,Fintype.card_coe,size]⟩)
  have he (z : S) : e (E.symm z) = (z : ZMod (Fintype.card G)) :=
    congrArg Subtype.val (E.apply_symm_apply z)
  rw [← size] at hb
  apply hb
  refine ⟨f.trans E.symm, ?_⟩
  intro i j h
  apply hf
  have hh := congrArg e h
  simp only [Equiv.trans_apply,map_add,he] at hh
  exact hh

end SunPrime

theorem OMA.solution : OMA.R_mo_363834_R2.H1 := by
  intro G _ _ _ hpodd hprime A hn _ _
  exact SunPrime.prime_order G hpodd hprime A (by omega)
