import OMAStatements.S_oeis_a261986

/-!
# Equality of addition-chain lengths after quadrupling

The phenomenon and the motivating choice of the three odd blocks are due
to Neill M. Clift (OEIS A261986, https://www.additionchains.com/2n.html).
Rather than checking the first numerical example, this proof takes widely
separated blocks and treats their spacings symbolically.

For L >= 2^40, M >= 128*L and N = 179*2^M + 51*2^L + 47,
both N and 4*N have shortest length M+14. We prove the lower bound by
an exact cut in a nearly doubling chain and a reverse computation of
the path counts at the cut. The large gaps then force a small, explicit
list of obstructions. Finite computations are checked in the kernel.
-/

-- A261Base
section
namespace A261

structure Chain (a : ℕ → ℕ) (r : ℕ) : Prop where
  one : a 0 = 1
  mono : ∀ i j, i < j → j ≤ r → a i < a j
  step : ∀ i, 1 ≤ i → i ≤ r → ∃ j < i, ∃ k < i, a i = a j + a k

structure Built (S : Finset ℕ) : Prop where
  one : 1 ∈ S
  pos : ∀ x ∈ S, 0 < x
  step : ∀ x ∈ S, x ≠ 1 → ∃ y ∈ S, ∃ z ∈ S, x = y + z

def Least (n r : ℕ) : Prop := ∀ S : Finset ℕ, Built S → n ∈ S → r + 1 ≤ S.card

structure Tight (S : Finset ℕ) (n : ℕ) : Prop extends Built S where
  mem : n ∈ S
  min : ∀ T ⊆ S, Built T → n ∈ T → S ⊆ T

def lvl (n : ℕ) : ℕ := Nat.log 2 n
def wt (n : ℕ) : ℕ := n.bitIndices.length
def small (a : ℕ → ℕ) (i : ℕ) : ℕ := i - lvl (a i)
def valSum (ps : List (ℕ × ℕ)) : ℕ := (ps.map (fun p => p.1*p.2)).sum

theorem Chain.pos {a : ℕ → ℕ} {r} (h : Chain a r) {i} (hi : i ≤ r) : 0 < a i := by
  by_cases hi0 : i = 0
  · rw [hi0,h.one]; exact Nat.zero_lt_one
  · have := h.mono 0 i (Nat.pos_of_ne_zero hi0) hi
    omega

theorem Chain.le {a : ℕ → ℕ} {r} (h : Chain a r) {i j} (hij : i ≤ j) (hj : j ≤ r) :
    a i ≤ a j := by
  rcases hij.eq_or_lt with h'|h'
  · rw [h']
  · exact (h.mono i j h' hj).le

theorem Chain.initialSubchain {a : ℕ → ℕ} {r} (h : Chain a r) {s} (hs : s ≤ r) :
    Chain a s :=
  ⟨h.one, fun i j hij hj => h.mono i j hij (hj.trans hs),
      fun i hi hi' => h.step i hi (hi'.trans hs)⟩

end A261
end

-- A261Level
section
namespace A261

theorem lvl_lower {x : ℕ} (hx : 0 < x) : 2 ^ lvl x ≤ x :=
  Nat.pow_log_le_self 2 hx.ne'

theorem lvl_upper (x : ℕ) : x < 2 ^ (lvl x + 1) :=
  Nat.lt_pow_succ_log_self Nat.one_lt_two x

theorem lvl_mul_pow {x : ℕ} (hx : 0 < x) (u : ℕ) :
    lvl (x * 2 ^ u) = lvl x + u := by
  induction u with
  | zero => simp
  | succ u ih =>
    have nz : x * 2 ^ u ≠ 0 := by positivity
    rw [pow_succ, ← mul_assoc]
    change Nat.log 2 ((x * 2 ^ u) * 2) = lvl x + (u + 1)
    rw [Nat.log_mul_base (by decide) nz]
    change lvl (x * 2^u)+1 = lvl x + (u+1)
    rw [ih, Nat.add_assoc]

theorem Chain.step_le_double {a : ℕ → ℕ} {r : ℕ} (h : Chain a r) {i : ℕ}
    (hi : i < r) : a (i+1) ≤ 2 * a i := by
  obtain ⟨j,hj,k,hk,he⟩ := h.step (i+1) (by omega) (by omega)
  have hj' := h.le (show j ≤ i by omega) (show i ≤ r by omega)
  have hk' := h.le (show k ≤ i by omega) (show i ≤ r by omega)
  omega

theorem Chain.lvl_mono {a : ℕ → ℕ} {r : ℕ} (h : Chain a r) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ r) : lvl (a i) ≤ lvl (a j) :=
  Nat.log_mono_right (h.le hij hj)

theorem Chain.lvl_step {a : ℕ → ℕ} {r : ℕ} (h : Chain a r) {i : ℕ}
    (hi : i < r) : lvl (a (i+1)) = lvl (a i) ∨ lvl (a (i+1)) = lvl (a i)+1 := by
  have hl := h.lvl_mono (show i ≤ i+1 by omega) (show i+1 ≤ r by omega)
  have hp := h.pos (show i ≤ r by omega)
  have hu := Nat.log_mono_right (h.step_le_double hi) (b := 2)
  change lvl (a (i+1)) ≤ lvl (2 * a i) at hu
  rw [mul_comm 2, show (2:ℕ)=2^1 by decide, lvl_mul_pow hp] at hu
  omega

theorem Chain.lvl_le_index {a : ℕ → ℕ} {r : ℕ} (h : Chain a r) {i : ℕ}
    (hi : i ≤ r) : lvl (a i) ≤ i := by
  induction i with
  | zero => simp [h.one,lvl]
  | succ i ih =>
    have := ih (by omega)
    rcases h.lvl_step (show i < r by omega) with h'|h' <;> omega

theorem Chain.small_step {a : ℕ → ℕ} {r : ℕ} (h : Chain a r) {i : ℕ}
    (hi : i < r) :
    (lvl (a (i+1)) = lvl (a i) ∧ small a (i+1) = small a i+1) ∨
    (lvl (a (i+1)) = lvl (a i)+1 ∧ small a (i+1) = small a i) := by
  have hh := h.lvl_le_index (show i ≤ r by omega)
  rcases h.lvl_step hi with h'|h'
  · exact Or.inl ⟨h',by unfold small; omega⟩
  · exact Or.inr ⟨h',by unfold small; omega⟩

theorem Chain.small_mono {a : ℕ → ℕ} {r : ℕ} (h : Chain a r) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ r) : small a i ≤ small a j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have hh := ih (by omega)
    rcases h.small_step (show j < r by omega) with h'|h' <;> omega

theorem Chain.grow_only {a : ℕ → ℕ} {r : ℕ} (h : Chain a r) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ r) (hs : small a i = small a j) :
    lvl (a j) = lvl (a i) + (j-i) := by
  have h₁ := h.lvl_le_index (show i ≤ r by omega)
  have h₂ := h.lvl_le_index hj
  unfold small at hs
  omega

theorem Chain.step_grow {a : ℕ → ℕ} {r : ℕ} (h : Chain a r) {i : ℕ}
    (hi : i < r) (hs : small a i = small a (i+1)) :
    lvl (a (i+1)) = lvl (a i)+1 := by
  simpa using h.grow_only (show i ≤ i+1 by omega) (show i+1 ≤ r by omega) hs

theorem Chain.exp_bound {a : ℕ → ℕ} {r : ℕ} (h : Chain a r) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ r) : a j ≤ 2^(j-i) * a i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have ht := h.step_le_double (show j < r by omega)
    have hp := Nat.mul_le_mul_left 2 (ih (by omega))
    calc
      a (j+1) ≤ 2*a j := ht
      _ ≤ 2*(2^(j-i)*a i) := hp
      _ = 2^(j+1-i)*a i := by
        rw [show j+1-i = (j-i)+1 by omega, pow_succ]
        ring

theorem Chain.drop_penult {a : ℕ → ℕ} {r : ℕ} (h : Chain a r) (hr : 2 ≤ r)
    (hg : ∃ j < r-1, ∃ k < r-1, a r = a j + a k) :
    Chain (Function.update a (r-1) (a r)) (r-1) := by
  have hz : 0 ≠ r-1 := by omega
  refine ⟨by simpa [Function.update_of_ne hz] using h.one, ?_, ?_⟩
  · intro i j hij hj
    have hi' : i ≠ r-1 := by omega
    by_cases hj' : j = r-1
    · subst j
      simpa [hi'] using h.mono i r (by omega) le_rfl
    · simpa [hi',hj'] using h.mono i j hij (by omega)
  · intro i hi hir
    by_cases h' : i=r-1
    · subst i
      obtain ⟨j,hj,k,hk,he⟩ := hg
      refine ⟨j,hj,k,hk,?_⟩
      simpa [show j ≠ r-1 by omega,show k ≠ r-1 by omega] using he
    · obtain ⟨j,hj,k,hk,he⟩ := h.step i hi (by omega)
      refine ⟨j,hj,k,hk,?_⟩
      simpa [h',show j ≠ r-1 by omega,show k ≠ r-1 by omega] using he

theorem Chain.last_non_double {a : ℕ → ℕ} {r c u : ℕ} (h : Chain a r)
    (hx : a r = c * 2^u) (hodd : c % 2 = 1) (hc : 1 < c) :
    ∃ v ≤ u, ∃ s ≤ r, r = s+(u-v) ∧ a s = c*2^v ∧ 0 < s ∧
      a s ≠ 2*a (s-1) := by
  induction u generalizing r with
  | zero =>
    have hp : 0 < r := by
      by_contra! hh
      have hh' : r=0 := by omega
      subst r
      simp [h.one] at hx
      omega
    refine ⟨0,le_rfl,r,le_rfl,by omega,hx,hp,?_⟩
    intro he
    simp at hx
    omega
  | succ u ih =>
    have hp : 0 < r := by
      by_contra! hh
      have hh' : r=0 := by omega
      subst r
      rw [h.one] at hx
      have hpow : 0 < (2:ℕ)^ (u+1) := by positivity
      have hh' : c ≤ c * 2^(u+1) := by
        simpa using Nat.mul_le_mul_left c (show 1 ≤ (2:ℕ)^(u+1) by omega)
      omega
    by_cases hd : a r = 2*a (r-1)
    · have hb : a (r-1) = c*2^u := by
        rw [pow_succ, ← mul_assoc, mul_comm (c*2^u) 2] at hx
        omega
      obtain ⟨v,hv,s,hs,hR,hE,hS,hD⟩ := ih (h.initialSubchain (show r-1 ≤ r by omega)) hb
      exact ⟨v,by omega,s,by omega,by omega,hE,hS,hD⟩
    · exact ⟨u+1,le_rfl,r,le_rfl,by omega,hx,hp,hd⟩

end A261
end

-- A261Sets
section
namespace A261

theorem Built.tight {S : Finset ℕ} {n : ℕ} (hs : Built S) (hn : n ∈ S) :
    ∃ T ⊆ S, Tight T n := by
  classical
  let U := S.powerset.filter fun T => Built T ∧ n ∈ T
  have hu : S ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by exact fun _ h => h),hs,hn⟩
  obtain ⟨T,hT,hmin⟩ := Finset.exists_min_image U Finset.card ⟨S,hu⟩
  obtain ⟨hsub,hb,hm⟩ := Finset.mem_filter.mp hT
  have hts := Finset.mem_powerset.mp hsub
  refine ⟨T,hts,hb,hm,?_⟩
  intro V hvt hv hnv
  by_contra h
  have hlt := Finset.card_lt_card (show V ⊂ T from ⟨hvt,h⟩)
  have hle := hmin V (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (fun _ hx => hts (hvt hx)),hv,hnv⟩)
  omega

theorem Tight.top {S : Finset ℕ} {n : ℕ} (ht : Tight S n) : ∀ x ∈ S, x ≤ n := by
  let T := S.filter fun x => x ≤ n
  have hb : Built T := by
    refine ⟨Finset.mem_filter.mpr ⟨ht.one,ht.pos n ht.mem⟩,?_,?_⟩
    · exact fun x h => ht.pos x (Finset.mem_filter.mp h).1
    · intro x hx hx1
      obtain ⟨hmem,hle⟩ := Finset.mem_filter.mp hx
      obtain ⟨y,hy,z,hz,he⟩ := ht.step x hmem hx1
      exact ⟨y,Finset.mem_filter.mpr ⟨hy,by omega⟩,z,Finset.mem_filter.mpr ⟨hz,by omega⟩,he⟩
  have sub := ht.min T (Finset.filter_subset _ _) hb (Finset.mem_filter.mpr ⟨ht.mem,le_rfl⟩)
  exact fun _ hx => (Finset.mem_filter.mp (sub hx)).2

theorem tight_sorted {S : Finset ℕ} {n : ℕ} (ht : Tight S n) :
    ∃ a : ℕ → ℕ, ∃ r, Chain a r ∧ a r = n ∧ r+1=S.card ∧ (∀ i≤ r, a i ∈ S) ∧
      (∀ x ∈ S, ∃ i≤ r, a i=x) := by
  let r := S.card-1
  have hp : 0 < S.card := Finset.card_pos.mpr ⟨1,ht.one⟩
  have he : r+1 = S.card := Nat.sub_add_cancel hp
  let f : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  let a : ℕ → ℕ := fun i => if hi : i < S.card then f ⟨i,hi⟩ else 0
  have hm : ∀ i ≤ r, a i ∈ S := by
    intro i hi
    dsimp [a]
    rw [dif_pos (show i < S.card by omega)]
    exact S.orderEmbOfFin_mem rfl _
  have hs : ∀ x ∈ S, ∃ i ≤ r, a i = x := by
    intro x hx
    have hxf : x ∈ Set.range f := by rw [show Set.range f = (↑S : Set ℕ) from S.range_orderEmbOfFin rfl]; exact hx
    obtain ⟨i,hi⟩ := hxf
    refine ⟨i.val,by omega,?_⟩
    dsimp [a]
    rw [if_pos i.isLt]
    exact hi
  have mono : ∀ i j, i < j → j ≤ r → a i < a j := by
    intro i j hij hj
    dsimp [a]
    rw [dif_pos (show i < S.card by omega), dif_pos (show j < S.card by omega)]
    exact f.strictMono hij
  have refl : ∀ i j, i ≤ r → j ≤ r → a i < a j → i < j := by
    intro i j hi _ h
    rcases lt_trichotomy i j with e|e|e
    · exact e
    · subst j; omega
    · have := mono j i e hi; omega
  have h1 : a 0 = 1 := by
    obtain ⟨i,hi,hi'⟩ := hs 1 ht.one
    by_cases h : 0 < i
    · have := ht.pos (a 0) (hm 0 (Nat.zero_le r))
      have := mono 0 i h hi
      omega
    · rw [show 0=i by omega,hi']
  have hr : a r = n := by
    obtain ⟨i,hi,hi'⟩ := hs n ht.mem
    rcases hi.eq_or_lt with e|e
    · rw [←e]; exact hi'
    · have := ht.top (a r) (hm r le_rfl)
      have := mono i r e le_rfl
      omega
  refine ⟨a,r,⟨h1,mono,?_⟩,hr,he,hm,hs⟩
  intro i hi hin
  have h0 := mono 0 i hi hin
  obtain ⟨y,hy,z,hz,hyz⟩ := ht.step (a i) (hm i hin) (by omega)
  obtain ⟨j,hj,hj'⟩ := hs y hy
  obtain ⟨k,hk,hk'⟩ := hs z hz
  have := ht.pos y hy
  have := ht.pos z hz
  exact ⟨j,refl j i hj hin (by omega),k,refl k i hk hin (by omega),by omega⟩

theorem Built.splice {X Y : Finset ℕ} {A B : ℕ} (hx : Built X) (hy : Built Y)
    (ha : A ∈ X) (hb : B ∈ Y) :
    ∃ T, Built T ∧ A*B ∈ T ∧ T.card+1 ≤ X.card+Y.card := by
  let f := fun b => A*b
  let T := X ∪ Y.image f
  have hu : X ⊆ T := Finset.subset_union_left
  have hv : ∀ y ∈ Y, A*y ∈ T := fun y h => Finset.mem_union_right _ (Finset.mem_image_of_mem f h)
  have hp := hx.pos A ha
  refine ⟨T,⟨hu hx.one,?_,?_⟩,hv B hb,?_⟩
  · intro x hx'
    rcases Finset.mem_union.mp hx' with h|h
    · exact hx.pos _ h
    · obtain ⟨y,hy',rfl⟩ := Finset.mem_image.mp h
      exact Nat.mul_pos hp (hy.pos _ hy')
  · intro x hx' hn
    by_cases hx'' : x ∈ X
    · obtain ⟨y,hy',z,hz,he⟩ := hx.step _ hx'' hn
      exact ⟨y,hu hy',z,hu hz,he⟩
    · obtain ⟨y,hy',rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hx').resolve_left hx'')
      have hn1 : y ≠ 1 := by intro e; apply hx''; simpa [f,e] using ha
      obtain ⟨u,hu',v,hv',he⟩ := hy.step _ hy' hn1
      exact ⟨A*u,hv _ hu',A*v,hv _ hv',by dsimp [f]; rw [he,Nat.mul_add]⟩
  · have ht := Finset.card_union_add_card_inter X (Y.image f)
    have hi : 0 < (X ∩ Y.image f).card := Finset.card_pos.mpr
      ⟨A,Finset.mem_inter.mpr ⟨ha, Finset.mem_image.mpr ⟨1,hy.one,by simp [f]⟩⟩⟩
    have hh : (Y.image f).card ≤ Y.card := Finset.card_image_le
    dsimp [T]
    omega

end A261
end

-- A261Costs
section
namespace A261

structure Costs : Prop where
  length : ∀ {a : ℕ → ℕ} {r u : ℕ}, Chain a r → a r = 179 * 2^u → u+10 ≤ r
  c47 : ∀ {a : ℕ → ℕ} {r : ℕ}, Chain a r → a r = 47 → 8 ≤ r
  no47 : ∀ {a : ℕ → ℕ} {r u : ℕ}, Chain a r → a r = 179 * 2^u → r ≤ u+10 →
    ¬ ∃ i≤ r, a i = 47
  pair : ∀ {a : ℕ → ℕ} {r u : ℕ}, Chain a r → a r = 179 * 2^u → r ≤ u+11 →
    (∃ i≤ r, a i = 47) → ¬ ∃ j≤ r, ∃ k : ℕ, a j = 51 * 2^k
  split : ∀ {a : ℕ → ℕ} {r u : ℕ}, Chain a r → a r = 179 * 2^u → r ≤ u+10 →
    (∃ i≤ r, ∃ j≤ r, ∃ e : ℕ, a i + 2^e * a j = 47) →
    ¬ ∃ j≤ r, ∃ k : ℕ, a j = 51 * 2^k

theorem Chain.pow_upper {a : ℕ → ℕ} {r : ℕ} (h : Chain a r)
    {i : ℕ} (hi : i ≤ r) : a i ≤ 2^i := by
  simpa only [Nat.sub_zero,h.one,Nat.mul_one] using h.exp_bound (Nat.zero_le i) hi

theorem power_size {Y : Finset ℕ} {v : ℕ} (hy : Tight Y (2^v)) :
    v+1 ≤ Y.card := by
  obtain ⟨a,r,hc,ha,hr,_⟩ := tight_sorted hy
  have hx := hc.pow_upper le_rfl
  rw [ha] at hx
  have hvr := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hx
  omega

theorem power_pure {Y : Finset ℕ} {v : ℕ} (hy : Tight Y (2^v))
    (hsmall : Y.card ≤ v+1) (y : ℕ) (hy' : y ∈ Y) :
    ∃ k : ℕ, y = 2^k := by
  have hsize := power_size hy
  obtain ⟨a,r,hc,ha,hr,_,hs⟩ := tight_sorted hy
  obtain ⟨i,hi,rfl⟩ := hs _ hy'
  have hl := hc.exp_bound hi le_rfl
  rw [ha,show r=v by omega] at hl
  have hh : 2^i ≤ a i := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^(v-i) by positivity)
    rw [←pow_add,Nat.sub_add_cancel (by omega : i≤ v)]
    exact hl
  exact ⟨i, le_antisymm (hc.pow_upper hi) hh⟩

theorem Costs.no47_power (c : Costs) {Y : Finset ℕ} {v : ℕ}
    (hy : Tight Y (2^v)) (hsmall : Y.card ≤ v+2) : 47 ∉ Y := by
  intro hm
  obtain ⟨a,r,hc,ha,hr,_,hs⟩ := tight_sorted hy
  obtain ⟨i,hi,he⟩ := hs _ hm
  have hs47 := c.c47 (hc.initialSubchain hi) he
  have hb := hc.small_mono hi le_rfl
  have hv : lvl (2^v) = v := Nat.log_pow (by decide) _
  have h47 : lvl 47 = 5 := by decide
  unfold small at hb
  rw [ha,hv,he,h47] at hb
  omega

theorem Costs.size (c : Costs) {X : Finset ℕ} {u : ℕ}
    (hx : Tight X (179*2^u)) : u+11 ≤ X.card := by
  obtain ⟨a,r,hc,he,hr,_⟩ := tight_sorted hx
  have := c.length hc he
  omega

theorem Costs.small47 (c : Costs) {X : Finset ℕ} {u : ℕ}
    (hx : Tight X (179*2^u)) (h47 : 47 ∈ X) : u+12 ≤ X.card := by
  obtain ⟨a,r,hc,he,hr,_,hs⟩ := tight_sorted hx
  by_contra! hl
  exact c.no47 hc he (by omega) (hs _ h47)

theorem high_left {Y : Finset ℕ} {v L a b : ℕ} (hy : Tight Y (2^v))
    (hsmall : Y.card ≤ v+1) (hb : b ∈ Y) (he : a*b=51*2^L) :
    ∃ k : ℕ, a = 51*2^k := by
  obtain ⟨k,rfl⟩ := power_pure hy hsmall _ hb
  have hkl : k ≤ L := by
    by_contra! hh
    have p : (2:ℕ)^(L+1) ∣ 51*2^L := he ▸
      (dvd_mul_of_dvd_right (pow_dvd_pow 2 hh) a)
    rw [pow_succ,Nat.mul_comm 51] at p
    exact (by decide : ¬ 2 ∣ 51) (Nat.dvd_of_mul_dvd_mul_left (by positivity) p)
  refine ⟨L-k,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (2:ℕ)^k)
  rw [he,Nat.mul_assoc,←pow_add,Nat.sub_add_cancel hkl]

theorem Costs.low47 (c : Costs) {X Y : Finset ℕ} {v a b : ℕ}
    (hy : Tight Y (2^v)) (hsmall : Y.card ≤ v+2)
    (ha : a ∈ X) (hb : b ∈ Y) (he : a*b=47) : 47 ∈ X := by
  have h1 : b ∣ 47 := ⟨a,he.symm.trans (Nat.mul_comm _ _)⟩
  rcases (Nat.dvd_prime (by decide : (47:ℕ).Prime)).mp h1 with rfl|rfl
  · simpa [show a=47 by simpa using he] using ha
  · exact (c.no47_power hy hsmall hb).elim

theorem low2 {X Y : Finset ℕ} {v a b c d : ℕ} (hy : Tight Y (2^v))
    (hsmall : Y.card ≤ v+1) (ha : a ∈ X) (hb : b ∈ Y)
    (hc : c ∈ X) (hd : d ∈ Y) (he : a*b + c*d = 47) :
    ∃ x ∈ X, ∃ y ∈ X, ∃ e : ℕ, x + 2^e*y = 47 := by
  obtain ⟨i,rfl⟩ := power_pure hy hsmall _ hb
  obtain ⟨j,rfl⟩ := power_pure hy hsmall _ hd
  cases i with
  | zero =>
    exact ⟨a,ha,c,hc,j,by simpa [Nat.mul_comm c] using he⟩
  | succ i =>
    cases j with
    | zero =>
      exact ⟨c,hc,a,ha,i+1,by simpa [Nat.mul_comm a,Nat.add_comm] using he⟩
    | succ j =>
      rw [pow_succ,pow_succ,←Nat.mul_assoc,←Nat.mul_assoc] at he
      omega

end A261
end

-- A261Gap
section
namespace A261

def Narrow (x : ℕ) : Prop := ∃ v : ℕ, 2^v ∣ x ∧ x ≤ 2^(v+2^36)

theorem narrow_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hx' : ∀ v : ℕ, ¬ 2^(v+1) ∣ x → x ≤ 2^(v+2^35))
    (hy' : ∀ v : ℕ, ¬ 2^(v+1) ∣ y → y ≤ 2^(v+2^35)) : Narrow (x*y) := by
  obtain ⟨a,c,hc,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx.ne' 2 (by decide)
  obtain ⟨b,d,hd,hf⟩ := Nat.exists_eq_pow_mul_and_not_dvd hy.ne' 2 (by decide)
  have hxa : ¬ 2^(a+1) ∣ x := by
    rw [he,pow_succ]
    exact fun h => hc (Nat.dvd_of_mul_dvd_mul_left (by positivity) h)
  have hyb : ¬ 2^(b+1) ∣ y := by
    rw [hf,pow_succ]
    exact fun h => hd (Nat.dvd_of_mul_dvd_mul_left (by positivity) h)
  refine ⟨a+b,?_,?_⟩
  · rw [pow_add]
    exact mul_dvd_mul ⟨c,he⟩ ⟨d,hf⟩
  · have hh := Nat.mul_le_mul (hx' a hxa) (hy' b hyb)
    rw [←pow_add,show a+2^35+(b+2^35)=a+b+2^36 by omega] at hh
    exact hh

theorem Narrow.small {x f : ℕ} (h : Narrow x) (hnd : ¬ 2^f ∣ x) :
    x ≤ 2^(f+2^36) := by
  obtain ⟨v,hv,hle⟩ := h
  have hvf : v < f := lt_of_not_ge (fun h' => hnd ((pow_dvd_pow 2 h').trans hv))
  exact hle.trans (Nat.pow_le_pow_right (by decide) (by omega))

private def testGap (L i : ℕ) := L - i*(2^36+4)

private theorem gap_cover (L : ℕ) (xs : List ℕ) (hn : ∀ x ∈ xs, Narrow x) :
    ∃ bad : Finset ℕ, bad.card ≤ xs.length ∧
      ∀ i ∉ bad, i ≤ 4 → ∀ x ∈ xs,
        x ≤ 2^(testGap L i - 3) ∨ 2^(testGap L i) ∣ x := by
  induction xs with
  | nil => exact ⟨∅,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨bad,hl,hg⟩ := ih (fun z hz => hn z (List.mem_cons_of_mem _ hz))
    have nx := hn x List.mem_cons_self
    let badx := fun i => ¬ (x ≤ 2^(testGap L i - 3) ∨ 2^(testGap L i) ∣ x)
    have hge : ∀ i j : ℕ, badx i → badx j → j ≤ i := by
      intro i j hi hj
      by_contra! hij
      have hjn := nx.small (show ¬ 2^(testGap L j) ∣ x from fun e => hj (Or.inr e))
      have hp : 0 < testGap L j := by
        by_contra! hz
        apply hj
        right;rw [show testGap L j = 0 by omega,pow_zero];exact one_dvd _
      have hf : testGap L j + 2^36 ≤ testGap L i - 3 := by
        unfold testGap at *;omega
      exact hi (Or.inl (hjn.trans (Nat.pow_le_pow_right (by decide) hf)))
    by_cases hh : ∃ i, badx i
    · obtain ⟨i,hi⟩ := hh
      refine ⟨insert i bad,(Finset.card_insert_le i bad).trans (by simp only [List.length_cons];omega),?_⟩
      intro j hj hj4 a ha
      rw [Finset.mem_insert,not_or] at hj
      rcases List.mem_cons.mp ha with rfl|ha
      · by_contra h
        exact hj.1 (le_antisymm (hge i j hi h) (hge j i h hi))
      · exact hg j hj.2 hj4 a ha
    · refine ⟨bad, by simp only [List.length_cons];omega,?_⟩
      intro j hj hj4 a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · by_contra h; exact hh ⟨j,h⟩
      · exact hg j hj hj4 a ha

def low (f x : ℕ) : ℕ := if x ≤ 2^(f-3) then x else 0

private theorem gap_sum {xs : List ℕ} {f : ℕ}
    (hg : ∀ x ∈ xs, x ≤ 2^(f-3) ∨ 2^f ∣ x) :
    (xs.map (low f)).sum ≤ xs.length*2^(f-3) ∧
    ∃ k, xs.sum = (xs.map (low f)).sum + 2^f*k := by
  induction xs with
  | nil => exact ⟨by simp,0,by simp⟩
  | cons x xs ih =>
    obtain ⟨hl,k,hk⟩ := ih (fun z hz => hg z (List.mem_cons_of_mem _ hz))
    have hx := hg x List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    by_cases h : x ≤ 2^(f-3)
    · rw [show low f x = x from if_pos h]
      exact ⟨by omega,k,by omega⟩
    · obtain ⟨d,hd⟩ := hx.resolve_left h
      rw [show low f x = 0 from if_neg h]
      refine ⟨by rw [zero_add]; exact hl.trans (Nat.le_add_right _ _),d+k,?_⟩
      rw [Nat.mul_add];omega

theorem split_terms {xs : List ℕ} {L : ℕ} (hL : 2^40 ≤ L)
    (hn : ∀ x ∈ xs, Narrow x) (hl : xs.length ≤ 4)
    (hs : xs.sum = 51*2^L + 47) :
    ∃ f : ℕ, 13 ≤ f ∧ L+40 ≤ 2*f ∧ f ≤ L ∧
      (∀ x ∈ xs, x ≤ 2^(f-3) ∨ 2^f ≤ x) ∧ (xs.map (low f)).sum = 47 := by
  obtain ⟨bad,hb,hg⟩ := gap_cover L xs hn
  obtain ⟨i,hi,hin⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show bad.card < (Finset.range 5).card by rw [Finset.card_range];omega)
  rw [Finset.mem_range] at hi
  let f := testGap L i
  have hf : 13 ≤ f ∧ L+40 ≤ 2*f ∧ f ≤ L := by unfold f testGap;omega
  have hu : ∀ x ∈ xs, x ≤ 2^(f-3) ∨ 2^f ∣ x := hg i hin (by omega)
  obtain ⟨hlo,k,hk⟩ := gap_sum hu
  have hsmall : (xs.map (low f)).sum < 2^f := by
    have h := hlo.trans (Nat.mul_le_mul_right _ hl)
    have he : (2:ℕ)^f = 2^(f-3)*8 := by
      calc 2^f = 2^((f-3)+3) := by rw [Nat.sub_add_cancel (show 3 ≤ f by omega)]
           _ = _ := pow_add _ _ _
    have hp : 0 < (2:ℕ)^(f-3) := by positivity
    omega
  refine ⟨f,hf.1,hf.2.1,hf.2.2,?_,?_⟩
  · intro x hx
    by_cases h : x ≤ 2^(f-3)
    · exact Or.inl h
    · exact Or.inr (Nat.le_of_dvd ((Nat.zero_le _).trans_lt (lt_of_not_ge h)) ((hu _ hx).resolve_left h))
  · have h47 : 47 < (2:ℕ)^f := by
      have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hf.1
      omega
    have hh : 2^f ∣ (51:ℕ)*2^L := dvd_mul_of_dvd_right (pow_dvd_pow _ hf.2.2) _
    have e : (xs.map (low f)).sum + 2^f*k = 47 + 51*2^L := by omega
    have e' := congrArg (fun z : ℕ => z % 2^f) e
    simpa only [Nat.add_mod, Nat.mod_eq_zero_of_dvd hh, Nat.mod_eq_zero_of_dvd
      (show 2^f ∣ 2^f*k from dvd_mul_right _ _), Nat.mod_eq_of_lt hsmall,
      Nat.mod_eq_of_lt h47, Nat.add_zero] using e'

end A261
end

-- A261Rect
section
namespace A261

theorem L_large {L : ℕ} (hL : 2^40 ≤ L) : 8192 ≤ (2:ℕ)^L :=
  Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 13 ≤ L by omega)

theorem no_common {L a b c : ℕ} (ha : 2 ≤ a) (he : a*b = 47)
    (hf : a*c = 51*2^L) : False := by
  have hap : (47:ℕ).Prime := by decide
  have h47 : a = 47 := ((Nat.dvd_prime hap).mp ⟨b,he.symm⟩).resolve_left (by omega)
  subst a
  obtain h|h := hap.dvd_mul.mp (show 47∣51*2^L from ⟨c,hf.symm⟩)
  · exact (by decide : ¬ 47 ∣ 51) h
  · exact (by decide : ¬ 47 ∣ 2) (hap.dvd_of_dvd_pow h)

private theorem rect_sorted {L a b c d : ℕ} (hL : 2^40 ≤ L)
    (ha : 0< a) (hc : 0< c) (hab : a≤ b) (hcd : c≤ d)
    (nac : Narrow (a*c)) (nad : Narrow (a*d)) (nbc : Narrow (b*c)) (nbd : Narrow (b*d))
    (hz : (a+b)*(c+d) = 51*2^L+47) : False := by
  have hs : [a*c,a*d,b*c,b*d].sum = 51*2^L+47 := by
    simp only [List.sum_cons,List.sum_nil]
    rw [← hz];ring
  obtain ⟨f,hf,hfL,_,hg,hl⟩ := split_terms hL
    (xs := [a*c,a*d,b*c,b*d]) (by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro x (rfl|rfl|rfl|rfl) <;> assumption) (by simp) hs
  simp only [List.sum_cons,List.sum_nil,List.map_cons,List.map_nil,Nat.add_zero] at hl hs
  have il := L_large hL
  have hpow : 8192 ≤ (2:ℕ)^f := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hf
  have hac : a*c ≤ 2^(f-3) := by
    by_contra hn
    have h1 := Nat.mul_le_mul_left a hcd
    have h2 := Nat.mul_le_mul_right c hab
    have h3 := Nat.mul_le_mul_left b hcd
    simp only [low, if_neg hn, if_neg (show ¬ a*d ≤ 2^(f-3) by omega),
      if_neg (show ¬ b*c ≤ 2^(f-3) by omega),if_neg (show ¬ b*d ≤ 2^(f-3) by omega)] at hl
    omega
  have hbd : ¬ b*d ≤ 2^(f-3) := by
    intro hn
    have h1 := Nat.mul_le_mul_right d hab
    have h2 := Nat.mul_le_mul_left b hcd
    simp only [low,if_pos hac,if_pos hn,if_pos (show a*d ≤ 2^(f-3) by omega),
      if_pos (show b*c ≤ 2^(f-3) by omega)] at hl
    omega
  have hbd' := (hg (b*d) (by simp)).resolve_left hbd
  have eqd : a*c*(b*d) = a*d*(b*c) := by ring
  simp only [low,if_pos hac,if_neg hbd,Nat.add_zero] at hl
  by_cases had : a*d ≤ 2^(f-3)
  · rw [if_pos had] at hl
    by_cases hbc : b*c ≤ 2^(f-3)
    · rw [if_pos hbc] at hl
      have h1 := Nat.mul_le_mul (show a*d ≤ 47 by omega) (show b*c ≤ 47 by omega)
      have h2 := Nat.le_mul_of_pos_left (b*d) (Nat.mul_pos ha hc)
      omega
    · rw [if_neg hbc] at hl
      have he : (c+d)*a = 47 := by rw [mul_comm,Nat.mul_add]; omega
      have hh : (c+d)*b = 51*2^L := by rw [mul_comm,Nat.mul_add]; omega
      exact no_common (by omega) he hh
  · rw [if_neg had] at hl
    by_cases hbc : b*c ≤ 2^(f-3)
    · rw [if_pos hbc] at hl
      have he : (a+b)*c = 47 := by rw [Nat.add_mul];omega
      have hh : (a+b)*d = 51*2^L := by rw [Nat.add_mul];omega
      exact no_common (by omega) he hh
    · rw [if_neg hbc] at hl
      have had' := (hg (a*d) (by simp)).resolve_left had
      have hbc' := (hg (b*c) (by simp)).resolve_left hbc
      have h1 := Nat.mul_le_mul had' hbc'
      rw [←pow_add] at h1
      have h2 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
        (show L+40 ≤ f+f by omega)
      rw [pow_add] at h2
      have h3 := Nat.mul_le_mul (show a*c ≤ 47 by omega) (show b*d ≤ 51*2^L+47 by omega)
      omega

theorem no_rect {L : ℕ} {S T : Finset ℕ} (hL : 2^40 ≤ L)
    (hs : Built S) (ht : Built T) (hn : ∀ x ∈ S, ∀ y ∈ T, Narrow (x*y))
    (he : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ T, ∃ d ∈ T, 51*2^L+47 = (a+b)*(c+d)) :
    False := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hz⟩ := he
  have hf : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ T, ∀ l ∈ T, i≤ j → k≤ l →
      51*2^L+47 = (i+j)*(k+l) → False :=
    fun i hi j hj k hk l hl hij hkl h =>
      rect_sorted hL (hs.pos _ hi) (ht.pos _ hk) hij hkl (hn _ hi _ hk) (hn _ hi _ hl)
        (hn _ hj _ hk) (hn _ hj _ hl) h.symm
  rcases le_total a b with hab|hba <;> rcases le_total c d with hcd|hdc
  · exact hf _ ha _ hb _ hc _ hd hab hcd hz
  · exact hf _ ha _ hb _ hd _ hc hab hdc (by rw [Nat.add_comm d c]; exact hz)
  · exact hf _ hb _ ha _ hc _ hd hba hcd (by rw [Nat.add_comm b a]; exact hz)
  · exact hf _ hb _ ha _ hd _ hc hba hdc (by rw [Nat.add_comm d c,Nat.add_comm b a]; exact hz)

end A261
end

-- A261Elim
section
namespace A261

def Pairs (X Y : Finset ℕ) (ps : List (ℕ×ℕ)) : Prop :=
  ∀ p ∈ ps, p.1 ∈ X ∧ p.2 ∈ Y

def swapList (ps : List (ℕ×ℕ)) := ps.map Prod.swap

theorem swap_props {X Y : Finset ℕ} {ps : List (ℕ×ℕ)} (h : Pairs X Y ps) :
    Pairs Y X (swapList ps) ∧ valSum (swapList ps) = valSum ps ∧
      (swapList ps).length = ps.length := by
  refine ⟨?_,?_,by simp [swapList]⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact ⟨(h q hq).2,(h q hq).1⟩
  · simp only [valSum,swapList,List.map_map]
    congr 2
    funext p
    exact Nat.mul_comm _ _

def Normal (X Y : Finset ℕ) (z b : ℕ) : Prop :=
  (∃ ps, Pairs X Y ps ∧ valSum ps = z ∧ ps.length ≤ b) ∨
    (∃ a ∈ X, ∃ c ∈ X, ∃ d ∈ Y, ∃ e ∈ Y, z = (a+c)*(d+e))

theorem Normal.symm {X Y : Finset ℕ} {z b : ℕ} (h : Normal X Y z b) :
    Normal Y X z b := by
  rcases h with ⟨ps,hp,he,hh⟩|⟨a,ha,c,hc,d,hd,e,he,hz⟩
  · obtain ⟨hp',he',hh'⟩ := swap_props hp
    exact Or.inl ⟨_,hp',he'.trans he,hh'.trans_le hh⟩
  · exact Or.inr ⟨d,hd,e,he,a,ha,c,hc,hz.trans (Nat.mul_comm _ _)⟩

theorem peel {S X : Finset ℕ} (hs : Built S) (hx : Built X)
    (hsub : S ⊆ X) (hneq : X ≠ S) :
    ∃ x ∈ X, S ⊆ X.erase x ∧ Built (X.erase x) ∧
      ∃ u ∈ X.erase x, ∃ v ∈ X.erase x, x = u+v := by
  classical
  have hpos : (X \ S).Nonempty :=
    Finset.sdiff_nonempty_of_card_lt_card (Finset.card_lt_card
      ⟨hsub, fun h => hneq (Finset.Subset.antisymm h hsub)⟩)
  let x := (X \ S).max' hpos
  obtain ⟨hxX,hxs⟩ := Finset.mem_sdiff.mp (Finset.max'_mem (X \ S) hpos)
  have hst : S ⊆ X.erase x := by
    intro y hy
    exact Finset.mem_erase.mpr ⟨fun h => hxs (show x ∈ S from h ▸ hy),hsub hy⟩
  have step : ∀ y ∈ X, y ∉ S → ∃ u ∈ X.erase x, ∃ v ∈ X.erase x, y = u+v := by
    intro y hy hys
    have hle : y ≤ x := Finset.le_max' _ _ (Finset.mem_sdiff.mpr ⟨hy,hys⟩)
    obtain ⟨u,hu,v,hv,he⟩ := hx.step _ hy (fun h => hys (h.symm ▸ hs.one))
    have := hx.pos _ hu
    have := hx.pos _ hv
    exact ⟨u,Finset.mem_erase.mpr ⟨by omega,hu⟩,v,Finset.mem_erase.mpr ⟨by omega,hv⟩,he⟩
  refine ⟨x,hxX,hst,⟨hst hs.one,fun y hy => hx.pos y (Finset.mem_of_mem_erase hy),?_⟩,
    step x hxX hxs⟩
  intro y hy hne
  by_cases hys : y ∈ S
  · obtain ⟨u,hu,v,hv,he⟩ := hs.step _ hys hne
    exact ⟨u,hst hu,v,hst hv,he⟩
  · exact step y (Finset.mem_of_mem_erase hy) hys

theorem normalize_left {S T X Y : Finset ℕ} {z b : ℕ} (hs : Built S) (hx : Built X)
    (hsub : S ⊆ X) (hty : T ⊆ Y) (hneq : X ≠ S)
    (hb : b ≤ 3) (ps : List (ℕ×ℕ)) (hp : Pairs X Y ps) (he : valSum ps = z)
    (hc : X.card + Y.card + ps.length ≤ S.card + T.card + b)
    (ih : ∀ X' : Finset ℕ, X'.card < X.card → S ⊆ X' → Built X' →
      ∀ qs, Pairs X' Y qs → valSum qs = z →
        X'.card + Y.card + qs.length ≤ S.card + T.card + b → Normal S T z b) :
    Normal S T z b := by
  obtain ⟨x,hxX,hst,hb',u,hu,v,hv,hxuv⟩ := peel hs hx hsub hneq
  have hel := Finset.card_erase_add_one hxX
  have hsx := Finset.card_le_card hst
  have hty' := Finset.card_le_card hty
  have hrec := ih (X.erase x) (by omega) hst hb'
  have hlen : ps.length ≤ 2 := by omega
  rcases ps with _|⟨⟨l,d⟩,ps⟩
  · exact Or.inl ⟨[],fun _ h => False.elim (List.not_mem_nil h),he,Nat.zero_le b⟩
  have hld : l ∈ X ∧ d ∈ Y := hp (l,d) (by simp)
  rcases ps with _|⟨⟨w,e⟩,ps⟩
  · simp only [List.length_cons,List.length_nil] at hc
    by_cases hl : l=x
    · refine hrec [(u,d),(v,d)] ?_ ?_ (by simp only [List.length_cons,List.length_nil];omega)
      · intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl <;> exact ⟨by assumption,hld.2⟩
      · simp [valSum,hl,hxuv,Nat.add_mul] at he;simpa [valSum] using he
    · refine hrec [(l,d)] ?_ he (by simp only [List.length_cons,List.length_nil];omega)
      intro p h; simp at h;subst p;exact ⟨Finset.mem_erase.mpr ⟨hl,hld.1⟩,hld.2⟩
  have hwe : w ∈ X ∧ e ∈ Y := hp (w,e) (by simp)
  have hnil : ps = [] := by simpa using (show ps.length = 0 by
    simp only [List.length_cons] at hlen;omega)
  subst ps
  simp only [List.length_cons,List.length_nil] at hc
  have ex : S = X.erase x := Finset.eq_of_subset_of_card_le hst (by omega)
  have ey : T = Y := Finset.eq_of_subset_of_card_le hty (by omega)
  subst S
  subst T
  by_cases hl : l=x
  · by_cases hw : w=x
    · refine Or.inr ⟨u,hu,v,hv,d,hld.2,e,hwe.2,?_⟩
      simpa [valSum,hl,hw,hxuv,Nat.mul_add] using he.symm
    · refine hrec [(u,d),(v,d),(w,e)] ?_ ?_ (by simp only [List.length_cons,List.length_nil];omega)
      · intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl
        · exact ⟨hu,hld.2⟩
        · exact ⟨hv,hld.2⟩
        · exact ⟨Finset.mem_erase.mpr ⟨hw,hwe.1⟩,hwe.2⟩
      · simpa [valSum,hl,hxuv,Nat.add_mul,Nat.add_assoc] using he
  · by_cases hw : w=x
    · refine hrec [(l,d),(u,e),(v,e)] ?_ ?_ (by simp only [List.length_cons,List.length_nil];omega)
      · intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl
        · exact ⟨Finset.mem_erase.mpr ⟨hl,hld.1⟩,hld.2⟩
        · exact ⟨hu,hwe.2⟩
        · exact ⟨hv,hwe.2⟩
      · simpa [valSum,hw,hxuv,Nat.add_mul,Nat.add_assoc] using he
    · refine hrec [(l,d),(w,e)] ?_ he (by simp only [List.length_cons,List.length_nil];omega)
      intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · exact ⟨Finset.mem_erase.mpr ⟨hl,hld.1⟩,hld.2⟩
      · exact ⟨Finset.mem_erase.mpr ⟨hw,hwe.1⟩,hwe.2⟩

theorem normalize {S T X Y : Finset ℕ} {z b : ℕ} (hs : Built S) (ht : Built T)
    (hx : Built X) (hy : Built Y) (hsub : S ⊆ X) (hty : T ⊆ Y)
    (hb : b ≤ 3) (ps : List (ℕ×ℕ)) (hp : Pairs X Y ps) (he : valSum ps = z)
    (hc : X.card + Y.card + ps.length ≤ S.card + T.card + b) :
    Normal S T z b := by
  suffices h : ∀ n : ℕ, ∀ X Y : Finset ℕ, X.card + Y.card ≤ n → Built X → Built Y →
      S ⊆ X → T ⊆ Y → ∀ ps, Pairs X Y ps → valSum ps = z →
        X.card + Y.card + ps.length ≤ S.card + T.card + b → Normal S T z b from
    h (X.card + Y.card) X Y le_rfl hx hy hsub hty ps hp he hc
  intro n
  induction n with
  | zero =>
    intro U V h hu
    have := Finset.card_pos.mpr (show U.Nonempty from ⟨1,hu.one⟩)
    omega
  | succ n ih =>
    intro U V h hu hv hsu htv xs hxs hval hl
    by_cases h1 : U=S
    · subst U
      by_cases h2 : V=T
      · subst V; exact Or.inl ⟨xs,hxs,hval,by omega⟩
      · obtain ⟨hp',hv',hl'⟩ := swap_props hxs
        apply Normal.symm
        refine normalize_left ht hv htv (fun _ hx' => hx') h2 hb _ hp' (hv'.trans hval) (by omega) ?_
        intro V' hV' hv' hBV' ys hys hey hlen
        obtain ⟨hp'',hv'',hl''⟩ := swap_props hys
        exact (ih S V' (by omega) hs hBV' (fun _ hx' => hx') hv' _ hp'' (hv''.trans hey)
          (by omega)).symm
    · refine normalize_left hs hu hsu htv h1 hb xs hxs hval hl ?_
      intro U' hU' hu' hBU' ys hys hey hlen
      exact ih U' V (by omega) hBU' hv hu' htv ys hys hey hlen

end A261
end

-- A261Ends
section
namespace A261

theorem Costs.two (K : Costs) {S T : Finset ℕ} {u v L a b c d : ℕ}
    (hs : Tight S (179*2^u)) (ht : Tight T (2^v)) (hl : S.card + T.card + 2 ≤ u+v+15)
    (ha : a ∈ S) (hb : b ∈ T) (hc : c ∈ S) (hd : d ∈ T)
    (hlow : a*b = 47) (hhigh : c*d = 51*2^L) : False := by
  have h₁ := K.size hs
  have h₂ := power_size ht
  have h47 := K.low47 ht (by omega) ha hb hlow
  have h₃ := K.small47 hs h47
  obtain ⟨j,hj⟩ := high_left ht (by omega) hd hhigh
  obtain ⟨A,r,hA,he,hr,_,hm⟩ := tight_sorted hs
  obtain ⟨i,hi,hi'⟩ := hm _ hc
  exact K.pair hA he (by omega) (hm _ h47) ⟨i,hi,j,hi'.trans hj⟩

theorem Costs.three (K : Costs) {S T : Finset ℕ} {u v L a b c d e g : ℕ}
    (hs : Tight S (179*2^u)) (ht : Tight T (2^v)) (hl : S.card + T.card + 3 ≤ u+v+15)
    (ha : a ∈ S) (hb : b ∈ T) (hc : c ∈ S) (hd : d ∈ T)
    (he : e ∈ S) (hg : g ∈ T) (hlow : a*b + c*d = 47) (hhigh : e*g = 51*2^L) : False := by
  have h₁ := K.size hs
  have h₂ := power_size ht
  obtain ⟨x,hx,y,hy,i,hi⟩ := low2 ht (by omega) ha hb hc hd hlow
  obtain ⟨j,hj⟩ := high_left ht (by omega) hg hhigh
  obtain ⟨A,r,hA,hA',hr,_,hm⟩ := tight_sorted hs
  obtain ⟨l,hl',el⟩ := hm _ he
  obtain ⟨l₁,h₁',e₁⟩ := hm _ hx
  obtain ⟨l₂,h₂',e₂⟩ := hm _ hy
  exact K.split hA hA' (by omega) ⟨l₁,h₁',l₂,h₂',i,by rw [e₁,e₂]; exact hi⟩
    ⟨l,hl',j,el.trans hj⟩

theorem Costs.no_normal (K : Costs) {S T : Finset ℕ} {u v L b : ℕ}
    (hs : Tight S (179*2^u)) (ht : Tight T (2^v)) (hL : 2^40 ≤ L)
    (hn : ∀ x ∈ S, ∀ y ∈ T, Narrow (x*y)) (hcost : S.card+T.card+b ≤ u+v+15)
    (h : Normal S T (51*2^L+47) b) : False := by
  rcases h with ⟨ps,hp,hz,hl⟩|h
  case inr => exact no_rect hL hs.toBuilt ht.toBuilt hn h
  have h₁ := K.size hs
  have h₂ := power_size ht
  have hn' : ∀ x ∈ ps.map (fun p => p.1*p.2), Narrow x := by
    intro x hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hx
    exact hn _ (hp p hp').1 _ (hp p hp').2
  obtain ⟨f,_,_,_,_,hf⟩ := split_terms hL hn' (by rw [List.length_map];omega) hz
  have hhi := L_large hL
  rcases ps with _|⟨⟨x,y⟩,ps⟩
  · simp at hf
  have hxy : x ∈ S ∧ y ∈ T := hp _ List.mem_cons_self
  rcases ps with _|⟨⟨j,k⟩,ps⟩
  · simp [valSum] at hz
    simp [low] at hf
    split at hf <;> omega
  have hjk : j ∈ S ∧ k ∈ T := hp (j,k) (by simp)
  rcases ps with _|⟨⟨q,w⟩,ps⟩
  · simp [valSum] at hz
    simp only [List.length_cons,List.length_nil] at hl
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,low] at hf
    by_cases h₀ : x*y ≤ 2^(f-3) <;> by_cases h₃ : j*k ≤ 2^(f-3) <;>
      simp only [h₀,h₃,if_true,if_false] at hf
    · omega
    · exact K.two (L:=L) hs ht (by omega) hxy.1 hxy.2 hjk.1 hjk.2 (by omega) (by omega)
    · exact K.two (L:=L) hs ht (by omega) hjk.1 hjk.2 hxy.1 hxy.2 (by omega) (by omega)
    · omega
  have hqw : q ∈ S ∧ w ∈ T := hp (q,w) (by simp)
  simp only [List.length_cons] at hl
  have hnil : ps=[] := by simpa using (show ps.length = 0 by omega)
  subst ps
  simp [valSum] at hz
  have hNot : ∀ a ∈ S, ∀ b ∈ T, a*b ≠ 47 := by
    intro a ha b hb hx
    have := K.small47 hs (K.low47 ht (by omega) ha hb hx)
    omega
  have hx := hNot x hxy.1 y hxy.2
  have hj := hNot j hjk.1 k hjk.2
  have hq := hNot q hqw.1 w hqw.2
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,low] at hf
  by_cases h₀ : x*y ≤ 2^(f-3) <;> by_cases h₃ : j*k ≤ 2^(f-3) <;>
    by_cases h₄ : q*w ≤ 2^(f-3) <;> simp only [h₀,h₃,h₄,if_true,if_false] at hf
  · omega
  · exact K.three (L:=L) hs ht (by omega) hxy.1 hxy.2 hjk.1 hjk.2 hqw.1 hqw.2
      (by omega) (by omega)
  · exact K.three (L:=L) hs ht (by omega) hxy.1 hxy.2 hqw.1 hqw.2 hjk.1 hjk.2
      (by omega) (by omega)
  · omega
  · exact K.three (L:=L) hs ht (by omega) hjk.1 hjk.2 hqw.1 hqw.2 hxy.1 hxy.2
      (by omega) (by omega)
  · omega
  · omega
  · omega

end A261
end

-- A261Wt
section
namespace A261

theorem wt_rec (x : ℕ) : wt x = wt (x/2)+x%2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · have he : x = 2*(x/2) := by omega
    unfold wt
    conv_lhs => rw [he]
    simp [h]
  · have he : x = 2*(x/2)+1 := by omega
    unfold wt
    conv_lhs => rw [he]
    simp [h]

theorem wt_succ (a : ℕ) : wt (a+1) ≤ wt a + 1 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    have h₁ := wt_rec a
    have h₂ := wt_rec (a+1)
    rcases Nat.mod_two_eq_zero_or_one a with ha|ha
    · have he : (a+1)/2 = a/2 := by omega
      rw [he] at h₂
      omega
    · have he : (a+1)/2 = a/2+1 := by omega
      rw [he] at h₂
      have h₃ := ih (a/2) (by omega)
      omega

theorem wt_add_le (a b : ℕ) : wt (a+b) ≤ wt a+wt b := by
  have aux : ∀ m a b : ℕ, a+b=m → wt (a+b) ≤ wt a+wt b := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a b he
      by_cases hm : m=0
      · have ha : a=0 := by omega
        have hb : b=0 := by omega
        simp [ha,hb,wt]
      · have hl : a/2+b/2< m := by omega
        have h := ih (a/2+b/2) hl (a/2) (b/2) rfl
        have ha := wt_rec a
        have hb := wt_rec b
        have hc := wt_rec (a+b)
        by_cases hh : a%2=1 ∧ b%2=1
        · have hd : (a+b)/2=a/2+b/2+1 := by omega
          rw [hd] at hc
          have hf := wt_succ (a/2+b/2)
          omega
        · have hd : (a+b)/2=a/2+b/2 := by omega
          rw [hd] at hc
          omega
  exact aux (a+b) a b rfl


theorem wt_pow_mul (u x : ℕ) : wt (2^u*x)=wt x := by simp [wt]

theorem wt_split (u x y : ℕ) (hy : y < 2^u) :
    wt (2^u*x+y)=wt x+wt y := by
  induction u generalizing y with
  | zero =>
    have : y = 0 := by simpa using hy
    simp [this, wt]
  | succ u ih =>
    rw [pow_succ] at hy ⊢
    have hh : (2^u*2*x+y)/2 = 2^u*x + y/2 := by
      have he : 2^u*2*x = 2*(2^u*x) := by ring
      rw [he]; omega
    have hm : (2^u*2*x+y)%2 = y%2 := by
      have he : 2^u*2*x = 2*(2^u*x) := by ring
      rw [he]; omega
    have hh' : y/2 < 2^u := by omega
    rw [wt_rec (2^u*2*x+y), hh, hm, ih _ hh', Nat.add_assoc, ← wt_rec y]

theorem wt_top (u : ℕ) : wt (2^u-1) = u := by
  induction u with
  | zero => simp [wt]
  | succ u ih =>
    have hp : (0:ℕ) < 2^u := by positivity
    have he : 2^(u+1)-1 = 2*(2^u-1)+1 := by rw [pow_succ]; omega
    rw [he]; simpa [wt] using congrArg (fun n : ℕ => n+1) ih

theorem wt_le_bits {u x : ℕ} (h : x < 2^u) : wt x ≤ u := by
  induction u generalizing x with
  | zero =>
    have : x=0 := by simpa using h
    simp [this,wt]
  | succ u ih =>
    rw [pow_succ] at h
    have hi := ih (x := x/2) (by omega)
    rw [wt_rec x]
    omega

theorem wt_pred_lower {x u : ℕ} (h : 2^u ∣ x) (hx : 0 < x) : u ≤ wt (x-1) := by
  obtain ⟨k, hk⟩ := h
  have hp : (0:ℕ)<2^u := by positivity
  have hk0 : 0< k := by
    by_contra! hh
    have : k=0 := by omega
    simp [hk,this] at hx
  have he : x-1 = 2^u*(k-1)+(2^u-1) := by
    rw [hk]
    have ha : 2^u*(k-1)+2^u = 2^u*k := by
      have hh : (k-1).succ = k := by omega
      rw [← Nat.mul_succ, hh]
    omega
  rw [he, wt_split _ _ _ (by omega), wt_top]
  omega

theorem wt_sub_lower {x u l e : ℕ} (h : 2^u ∣ x) (h1 : e ≠ 0) (h2 : e < 2^l)
    (_h3 : l ≤ u) (h4 : e ≤ x) : u ≤ wt (x-e) + l := by
  have hh := wt_pred_lower h (by omega)
  have hA := wt_add_le (x-e) (e-1)
  have hB := wt_le_bits (x := e-1) (u := l) (by omega)
  have he : x-e+(e-1)=x-1 := by omega
  rw [he] at hA
  omega

end A261
end

-- A261Width
section
namespace A261

private def exc (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => exc a i + if a (i+1) = 2*a i then 0 else 1

private theorem exc_mono (a : ℕ → ℕ) : Monotone (exc a) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [exc]
  omega

private theorem last_bound {a : ℕ → ℕ} {r i : ℕ} (hc : Chain a r) (hi : i+1≤ r) :
    a (i+1) ≤ 2*a i := by
  obtain ⟨j,hj,k,hk,he⟩ := hc.step (i+1) (by omega) hi
  have hj' := hc.le (show j≤ i by omega) (show i≤ r by omega)
  have hk' := hc.le (show k≤ i by omega) (show i≤ r by omega)
  omega

private theorem exc_step_bound {a : ℕ → ℕ} {r i : ℕ} (hc : Chain a r) (hi : i+2≤ r)
    (he : a (i+2) ≠ 2*a (i+1)) : a (i+2) ≤ a (i+1) + a i := by
  obtain ⟨j,hj,k,hk,hh⟩ := hc.step (i+2) (by omega) hi
  have hj' := hc.le (show j≤ i+1 by omega) (show i+1≤ r by omega)
  have hk' := hc.le (show k≤ i+1 by omega) (show i+1≤ r by omega)
  by_cases H : j≤ i
  · have h' := hc.le H (show i≤ r by omega)
    omega
  by_cases H' : k≤ i
  · have h' := hc.le H' (show i≤ r by omega)
    omega
  have hE : j=i+1 ∧ k=i+1 := by omega
  rcases hE with ⟨rfl,rfl⟩
  omega

private def score (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 3*a 0
  | i+1 => max (3*a (i+1)) (5*a i)

private theorem score_ge (a : ℕ → ℕ) (i : ℕ) : 3*a i ≤ score a i := by
  cases i with
  | zero => rfl
  | succ i => exact le_max_left _ _

private theorem exc_budget_aux {a : ℕ → ℕ} {r i : ℕ} (hc : Chain a r) (hi : i≤ r) :
    score a i * 6^(exc a i) ≤ 3*2^i*5^(exc a i) := by
  induction i with
  | zero => simp [score,exc,hc.one]
  | succ i ih =>
    specialize ih (by omega)
    by_cases hd : a (i+1) = 2*a i
    · have hs : score a (i+1) ≤ 2*score a i := by
        rw [score, max_le_iff]
        have := score_ge a i
        constructor <;> omega
      simp only [exc, hd, if_pos, Nat.add_zero]
      calc
        score a (i+1)*6^(exc a i) ≤ 2*score a i*6^(exc a i) := Nat.mul_le_mul_right _ hs
        _ = 2*(score a i*6^(exc a i)) := by ring
        _ ≤ 2*(3*2^i*5^(exc a i)) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ]; ring
    · have hs : 3*score a (i+1) ≤ 5*score a i := by
        cases i with
        | zero =>
          obtain ⟨j,hj,k,hk,hh⟩ := hc.step 1 (by omega) hi
          have hj0 : j=0 := by omega
          have hk0 : k=0 := by omega
          rw [hj0,hk0] at hh
          change a 1 ≠ 2*a 0 at hd
          exact False.elim (hd (by omega))
        | succ i =>
          have hh := exc_step_bound hc hi hd
          change a (i+1+1) ≤ a (i+1)+a i at hh
          have hA : 3*a (i+1) ≤ score a (i+1) := score_ge a _
          have hB : 5*a i ≤ score a (i+1) := le_max_right _ _
          rw [score]
          by_cases hmax : 3*a (i+1+1) ≤ 5*a (i+1)
          · rw [max_eq_right hmax]
            omega
          · rw [max_eq_left (show 5*a (i+1) ≤ 3*a (i+1+1) by omega)]
            omega
      simp only [exc, hd, if_false]
      calc
        score a (i+1)*6^(exc a i+1) = 2*6^(exc a i)*(3*score a (i+1)) := by
          rw [pow_succ]; ring
        _ ≤ 2*6^(exc a i)*(5*score a i) := Nat.mul_le_mul_left _ hs
        _ = 10*(score a i*6^(exc a i)) := by ring
        _ ≤ 10*(3*2^i*5^(exc a i)) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ, pow_succ]; ring

private theorem exc_budget {a : ℕ → ℕ} {r : ℕ} (hc : Chain a r) (hg : 2^r ≤ 64*a r) :
    exc a r ≤ 28 := by
  let e := exc a r
  have h := exc_budget_aux hc (le_refl r)
  have h₁ : 3*a r * 6^e ≤ 3*2^r*5^e :=
    (Nat.mul_le_mul_right _ (score_ge a r)).trans h
  have h₂ : (3*2^r)*6^e ≤ (3*2^r)*(64*5^e) := calc
    _ = (3*2^r)*6^e := rfl
    _ ≤ (3*(64*a r))*6^e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg)
    _ = 64*(3*a r*6^e) := by ring
    _ ≤ 64*(3*2^r*5^e) := Nat.mul_le_mul_left _ h₁
    _ = _ := by ring
  have hfac : 0 < (3:ℕ)*2^r := by positivity
  have hh : 6^e ≤ 64*5^e := Nat.le_of_mul_le_mul_left h₂ hfac
  by_contra! he
  have he' : e = 29+(e-29) := by dsimp [e]; omega
  have hpoly : (64:ℕ)*5^29 < 6^29 := by norm_num
  have hmono : (5:ℕ)^(e-29) ≤ 6^(e-29) := Nat.pow_le_pow_left (by decide) _
  have hpos : (0:ℕ)<6^(e-29) := by positivity
  have hs : 64*5^e < 6^e := calc
    _ = (64*5^29)*5^(e-29) := by nth_rw 1 [he']; rw [pow_add]; ring
    _ ≤ (64*5^29)*6^(e-29) := Nat.mul_le_mul_left _ hmono
    _ < 6^29*6^(e-29) := Nat.mul_lt_mul_of_pos_right hpoly hpos
    _ = _ := by rw [← pow_add, ← he']
  omega

private theorem wt_prefix {a : ℕ → ℕ} {r i : ℕ} (hc : Chain a r) (hi : i≤ r) :
    wt (a i) ≤ 2^(exc a i) := by
  induction i using Nat.strong_induction_on with
  | h i IH =>
    cases i with
    | zero => simp [hc.one,exc,wt]
    | succ i =>
      by_cases hh : a (i+1)=2*a i
      · have hp := IH i (by omega) (by omega)
        simpa [exc,hh,wt] using hp
      · obtain ⟨j,hj,k,hk,he⟩ := hc.step (i+1) (by omega) hi
        have hj' := IH j hj (by omega)
        have hk' := IH k hk (by omega)
        have hjm : 2^(exc a j) ≤ (2:ℕ)^(exc a i) :=
          Nat.pow_le_pow_right (by decide) (exc_mono a (show j≤ i by omega))
        have hkm : 2^(exc a k) ≤ (2:ℕ)^(exc a i) :=
          Nat.pow_le_pow_right (by decide) (exc_mono a (show k≤ i by omega))
        have hsum := wt_add_le (a j) (a k)
        rw [he, exc, if_neg hh, pow_succ]
        omega

theorem chain_wt {a : ℕ → ℕ} {r : ℕ} (hc : Chain a r) (hg : 2^r ≤ 64 * a r) :
    wt (a r) ≤ 2^28 :=
  (wt_prefix hc (le_refl r)).trans (Nat.pow_le_pow_right (by decide) (exc_budget hc hg))

private theorem flat_of_eq {a : ℕ → ℕ} {x y : ℕ} (he : exc a x=exc a y) :
    ∀ i, x< i → i≤ y → a i=2*a (i-1) := by
  intro i hi hj
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
  have h₁ := exc_mono a (show x≤ j by omega)
  have h₂ := exc_mono a hj
  by_contra hh
  simp only [Nat.add_sub_cancel] at hh
  simp only [exc, if_neg hh] at h₂
  omega

private theorem block_pow {a : ℕ → ℕ} {x n : ℕ}
    (h : ∀ i, x< i → i≤ x+n → a i=2*a (i-1)) : a (x+n)=2^n*a x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := h (x+(n+1)) (by omega) (by omega)
    have he : x+(n+1)-1=x+n := by omega
    rw [he, ih (fun i ha hb => h i ha (by omega))] at hh
    calc
      _ = 2*(2^n*a x) := by simpa using hh
      _ = _ := by rw [pow_succ]; ring

theorem chain_flat {a : ℕ → ℕ} {r L : ℕ} (hc : Chain a r) (hg : 2^r ≤ 64 * a r)
    (_hL : 0 < L) (hr : 116*L ≤ r) :
    ∃ t, t+2*L ≤ r ∧ 2^(2*L) ∣ a t ∧
      ∀ i, t< i → i ≤ t+2*L → a i = 2*a (i-1) := by
  let m := 4*L
  have hm : 29*m≤ r := by dsimp [m]; omega
  have H : ∃ j<29, exc a (j*m)=exc a ((j+1)*m) := by
    by_contra! H
    have aux : ∀ j≤29, j≤ exc a (j*m) := by
      intro j hj
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have hx := ih (by omega)
        have hy := H j (by omega)
        have hp := exc_mono a (Nat.mul_le_mul_right m (show j≤ j+1 by omega))
        omega
    have hb := aux 29 (by decide)
    have hh := exc_mono a hm
    have ht := exc_budget hc hg
    omega
  obtain ⟨j,hj,hes⟩ := H
  let x := j*m
  let t := x+2*L
  have he : (j+1)*m = t+2*L := by dsimp [t,x,m]; ring
  have he' : t+2*L≤ r := by
    rw [← he]
    exact (Nat.mul_le_mul_right m (show j+1≤29 by omega)).trans hm
  have hf := flat_of_eq hes
  refine ⟨t,he',?_,?_⟩
  · apply Dvd.intro (a x)
    exact (block_pow (a := a) (x := x) (n := 2*L) (fun i hi hi' => hf i hi (by dsimp [t] at he; omega))).symm
  · intro i hi hj
    exact hf i (by dsimp [t,x] at hi; omega) (by omega)

private theorem val_add_loss (w a b : ℕ) (hd : 2^w ∣ a+b) :
    2^(w-(wt a+wt b)) ∣ a := by
  induction w generalizing a b with
  | zero => simp
  | succ w IH =>
    have hd2 : 2 ∣ a+b := by
      simpa using (pow_dvd_pow (2:ℕ) (show 1≤ w+1 by omega)).trans hd
    obtain ⟨q, hq⟩ := hd2
    by_cases ha : a%2=0
    · have haa : a=2*(a/2) := by omega
      have hbb : b=2*(b/2) := by omega
      obtain ⟨k,hk⟩ := hd
      have h' : a/2+b/2=2^w*k := by
        rw [pow_succ] at hk
        have hr : 2^w*2*k=2*(2^w*k) := by ring
        rw [hr] at hk
        omega
      obtain ⟨m,hm⟩ := IH (a/2) (b/2) ⟨k,h'⟩
      have hwa : wt a=wt (a/2) := by rw [wt_rec a,ha,Nat.add_zero]
      have hwb : wt b=wt (b/2) := by rw [wt_rec b]; omega
      have he : w+1-(wt a+wt b) ≤ (w-(wt (a/2)+wt (b/2)))+1 := by
        rw [hwa,hwb]; omega
      apply (pow_dvd_pow (2:ℕ) he).trans
      exact ⟨m,by rw [pow_succ]; calc
        a = 2*(a/2) := haa
        _ = 2*(2^(w-(wt (a/2)+wt (b/2)))*m) := congrArg (fun x : ℕ => 2*x) hm
        _ = _ := by ring⟩
    · have ha1 : a%2=1 := by omega
      have he1 : (a-1)/2=a/2 := by omega
      have he2 : (a-1)%2=0 := by omega
      have hp : wt (a-1)≤ wt a := by
        rw [wt_rec (a-1), wt_rec a, he1, he2,ha1]
        omega
      have hC := wt_pred_lower hd (by omega)
      have hA := wt_add_le (a-1) b
      have he : a-1+b=a+b-1 := by omega
      rw [he] at hA
      have hh : w+1-(wt a+wt b)=0 := by omega
      rw [hh]; simp

private theorem pow_dvd_of_dbl {z k : ℕ} (h : 2^k ∣ 2*z) :
    2^(k-1) ∣ z := by
  cases k with
  | zero => simp
  | succ k =>
    obtain ⟨a,ha⟩ := h
    rw [pow_succ] at ha
    have he : 2^k*2*a=2*(2^k*a) := by ring
    rw [he] at ha
    refine ⟨a,?_⟩
    simp only [Nat.add_sub_cancel]
    omega

private theorem chain_pow_bound {a : ℕ → ℕ} {r i : ℕ} (hc : Chain a r) (hi : i≤ r) :
    a i≤2^i := by
  induction i with
  | zero => simp [hc.one]
  | succ i IH =>
    have ha := last_bound hc hi
    have hb := IH (by omega)
    rw [pow_succ]
    omega

open Classical in
theorem tight_narrow {S : Finset ℕ} {n u : ℕ} (ht : Tight S n)
    (hg : 2^S.card ≤ 128*n) (hl : S.card ≤ u+14) (hd : 2^u ∣ n) :
    ∀ x ∈ S, ∀ v : ℕ, ¬ 2^(v+1) ∣ x → x ≤ 2^(v+2^35) := by
  obtain ⟨a,r,hc,hr,hcard,hmem,hcover⟩ := tight_sorted ht
  have hg' : 2^r≤64*a r := by rw [←hcard,pow_succ,←hr] at hg; omega
  have he := exc_budget hc hg'
  have hwt (i : ℕ) (hi : i≤ r) : wt (a i)≤268435456 :=
    (wt_prefix hc hi).trans
      (Nat.pow_le_pow_right (by decide) ((exc_mono a hi).trans he))
  have hu : u≤ r := (Nat.pow_le_pow_iff_right (by decide)).mp
    ((Nat.le_of_dvd (hr ▸ hc.pos (le_refl r)) hd).trans (hr ▸ chain_pow_bound hc (le_refl r)))
  let k (i : ℕ) := u-(r-i)-536870912*(exc a r-exc a i)
  let T : Finset ℕ := S.filter (fun x => ∃ i≤ r, a i=x ∧ 2^(k i) ∣ x)
  have hsub : T⊆S := Finset.filter_subset _ _
  have hm {i : ℕ} (hi : i≤ r) (hv : 2^(k i)∣a i) : a i∈T :=
    Finset.mem_filter.mpr ⟨hmem i hi,i,hi,rfl,hv⟩
  have hT : Built T := by
    refine ⟨?_,fun x hx => ht.pos x (hsub hx),?_⟩
    · have hk0 : k 0=0 := by dsimp [k]; omega
      simpa [hc.one] using hm (i := 0) (Nat.zero_le _) (by rw [hk0]; simp)
    · intro x hx hx1
      obtain ⟨_,i,hir,rfl,hi⟩ := Finset.mem_filter.mp hx
      have hi0 : i≠0 := by intro he; apply hx1; simpa [he] using hc.one
      obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
      by_cases hD : a (j+1)=2*a j
      · have hj : k j ≤ k (j+1)-1 := by
          dsimp [k]
          simp only [exc,hD,if_pos,Nat.add_zero]
          omega
        have hdj : 2^(k j)∣ a j := (pow_dvd_pow (2:ℕ) hj).trans
          (pow_dvd_of_dbl (hD ▸ hi))
        exact ⟨a j,hm (by omega) hdj,a j,hm (by omega) hdj,by omega⟩
      · obtain ⟨y,hy,z,hz,hs⟩ := hc.step (j+1) (by omega) hir
        have hk (l : ℕ) (hl : l≤ j) : k l ≤ k (j+1)-536870912 := by
          have h₁ := exc_mono a hl
          have h₂ := exc_mono a hir
          dsimp [k]
          simp only [exc,if_neg hD] at h₂ ⊢
          omega
        have hsum : wt (a y)+wt (a z)≤536870912 := by
          have ha := hwt y (by omega)
          have hb := hwt z (by omega)
          omega
        have hd₁ := val_add_loss (k (j+1)) (a y) (a z) (hs ▸ hi)
        have hd₂ := val_add_loss (k (j+1)) (a z) (a y) (by simpa [Nat.add_comm] using (hs ▸ hi))
        have ha : 2^(k y)∣a y := (pow_dvd_pow (2:ℕ)
          ((hk y (by omega)).trans (by omega))).trans hd₁
        have hb : 2^(k z)∣a z := (pow_dvd_pow (2:ℕ)
          ((hk z (by omega)).trans (by omega))).trans hd₂
        exact ⟨a y,hm (by omega) ha,a z,hm (by omega) hb,hs⟩
  have hkR : k r=u := by simp [k]
  have hn : n∈T := hr ▸ hm (le_refl r) (by rwa [hkR,hr])
  have hwhole : S⊆T := ht.min T hsub hT hn
  intro x hx v hv
  obtain ⟨_,i,hir,rfl,hi⟩ := Finset.mem_filter.mp (hwhole hx)
  have hh : k i≤ v := by
    by_contra! hh
    exact hv ((pow_dvd_pow (2:ℕ) (show v+1≤ k i by omega)).trans hi)
  have hbound : i≤ v+34359738368 := by
    dsimp [k] at hh
    omega
  exact (chain_pow_bound hc hir).trans (Nat.pow_le_pow_right (by decide) hbound)

end A261
end

-- A261Factor
section
namespace A261

private theorem prime_left {A B U : ℕ} (he : A*B=179*2^U) (h : 179 ∣ A) :
    ∃ u v : ℕ, A=179*2^u ∧ B=2^v ∧ u+v=U := by
  obtain ⟨a,rfl⟩ := h
  rw [Nat.mul_assoc] at he
  have hpow := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 179) he
  obtain ⟨u,hu,hh⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show a∣2^U from ⟨B,hpow.symm⟩)
  refine ⟨u,U-u, by rw [hh],?_,by omega⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < (2:ℕ)^u by positivity)
  rw [←hh, hpow,hh,←pow_add,Nat.add_sub_of_le hu]

private theorem cut_small {f L x : ℕ} (h : Narrow x) (hd : ¬ 2^f ∣ x)
    (hl : f+2^36 ≤ L) : x ≤ 2^L :=
  (h.small hd).trans (Nat.pow_le_pow_right (by decide) hl)

set_option maxRecDepth 8000 in
private theorem hp179 : Nat.Prime 179 := by decide +kernel

theorem Costs.terminal (K : Costs) {X Y : Finset ℕ} {M L h u v : ℕ}
    (hL : 2^40 ≤ L) (hh : h=0 ∨ h=2) (huv : u+v=M+h)
    (hx : Built X) (hy : Built Y) (ha : 179*2^u ∈ X) (hb : 2^v ∈ Y)
    (ps : List (ℕ×ℕ)) (hp : Pairs X Y ps) (hz : valSum ps = 2^h*(51*2^L+47))
    (hcost : X.card+Y.card+ps.length ≤ M+15) : False := by
  obtain ⟨S,hsx,hs⟩ := hx.tight ha
  obtain ⟨T,hty,ht⟩ := hy.tight hb
  have hsp := K.size hs
  have htp := power_size ht
  have hcs := Finset.card_le_card hsx
  have hct := Finset.card_le_card hty
  have hp1 : 1 ≤ ps.length := by
    by_contra! hlen0
    have hn : ps = [] := by simpa using (show ps.length = 0 by omega)
    rw [hn] at hz
    have hp0 : 0 < 2^h*(51*(2:ℕ)^L+47) := by positivity
    exact Nat.ne_of_gt hp0 hz.symm
  have hsa : S.card ≤ u+14 := by omega
  have htb : T.card ≤ v+4 := by omega
  have hsg : 2^S.card ≤ 128*(179*2^u) := by
    have he := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hsa
    rw [pow_add] at he
    omega
  have htg : 2^T.card ≤ 128*(2^v) := by
    have he := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) htb
    rw [pow_add] at he
    omega
  have hn : ∀ x ∈ S, ∀ y ∈ T, Narrow (x*y) := by
    intro x hs' y ht'
    exact narrow_mul (hs.pos _ hs') (ht.pos _ ht')
      (tight_narrow hs hsg hsa (dvd_mul_left _ _) _ hs')
      (tight_narrow ht htg (by omega) (dvd_refl _) _ ht')
  rcases hh with rfl|rfl
  · simp only [pow_zero,Nat.one_mul] at hz
    let b := u+v+15-(S.card+T.card)
    have hb3 : b ≤ 3 := by unfold b;omega
    have hnorm := normalize hs.toBuilt ht.toBuilt hx hy hsx hty hb3 ps hp hz (by unfold b;omega)
    exact K.no_normal hs ht hL hn (by unfold b;omega) hnorm
  · have hxx : S=X := Finset.eq_of_subset_of_card_le hsx (by omega)
    have hyy : T=Y := Finset.eq_of_subset_of_card_le hty (by omega)
    subst X;subst Y
    have hlen : ps.length = 1 := by omega
    obtain ⟨⟨x,y⟩,rfl⟩ := List.length_eq_one_iff.mp hlen
    have hxy : x ∈ S ∧ y ∈ T := hp _ List.mem_cons_self
    have hterm := hn x hxy.1 y hxy.2
    simp only [valSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hz
    rw [hz] at hterm
    have hd : ¬ (2:ℕ)^3 ∣ 2^2*(51*2^L+47) := by
      have he : 2 ∣ (2:ℕ)^L := dvd_pow_self _ (by omega)
      obtain ⟨z,hz'⟩ := he
      rw [hz'];omega
    have hwide : 3+2^36 ≤ L := by omega
    have hlo : 2^2*(51*(2:ℕ)^L+47) ≤ 2^L :=
      cut_small hterm hd hwide
    have hp' : 0 < (2:ℕ)^L := by positivity
    omega

theorem Costs.finish (K : Costs) {X Y : Finset ℕ} {A B M L h : ℕ}
    (hL : 2^40 ≤ L) (hh : h=0 ∨ h=2) (hx : Built X) (hy : Built Y)
    (ha : A ∈ X) (hb : B ∈ Y) (ps : List (ℕ×ℕ))
    (hcost : X.card + Y.card + ps.length ≤ M+15) (hp : Pairs X Y ps)
    (he : A*B=179*2^(M+h)) (hz : valSum ps=2^h*(51*2^L+47)) : False := by
  have hp' : 179 ∣ A*B := by rw [he]; exact dvd_mul_right _ _
  rcases hp179.dvd_mul.mp hp' with hl|hr
  · obtain ⟨u,v,hu,hv,huv⟩ := prime_left he hl
    subst A;subst B
    exact K.terminal hL hh huv hx hy ha hb ps hp hz hcost
  · obtain ⟨u,v,hu,hv,huv⟩ := prime_left ((Nat.mul_comm B A).trans he) hr
    subst A;subst B
    obtain ⟨hp'',he',hl'⟩ := swap_props hp
    exact K.terminal hL hh huv hy hx hb ha _ hp'' (he'.trans hz) (by omega)

end A261
end

-- A261Cut
section
open Finset
open scoped BigOperators

namespace A261
namespace Cut

/-- Two distinct slots even when their sources agree. -/
structure Parents (a : ℕ → ℕ) (r : ℕ) where
  p : ℕ → ℕ
  q : ℕ → ℕ
  plt : ∀ i, 0 < i → i ≤ r → p i < i
  qlt : ∀ i, 0 < i → i ≤ r → q i < i
  step : ∀ i, 0 < i → i ≤ r → a i = a (p i) + a (q i)

/-- Select both flat-segment slots at the previous vertex by construction. -/
theorem parents_exists {a : ℕ → ℕ} {r t W : ℕ} (hc : Chain a r)
    (flat : ∀ i, t < i → i ≤ t+W → a i=2*a (i-1)) :
    ∃ P : Parents a r, ∀ i, t < i → i ≤ t+W → P.p i=i-1 ∧ P.q i=i-1 := by
  classical
  let witness (i : ℕ) : ∃ j k : ℕ, (0 < i → i ≤ r →
      j < i ∧ k < i ∧ a i=a j+a k) ∧ (t < i → i ≤ t+W → j=i-1 ∧ k=i-1) := by
    by_cases hi : t < i ∧ i ≤ t+W
    · exact ⟨i-1,i-1,fun _ _ => ⟨by omega,by omega,by rw [flat i hi.1 hi.2,two_mul]⟩,
        fun _ _ => ⟨rfl,rfl⟩⟩
    · by_cases hir : 0 < i ∧ i ≤ r
      · obtain ⟨j,hj,k,hk,he⟩ := hc.step i hir.1 hir.2
        exact ⟨j,k,fun _ _ => ⟨hj,hk,he⟩,fun hh hh' => (hi ⟨hh,hh'⟩).elim⟩
      · exact ⟨0,0,fun hh hh' => (hir ⟨hh,hh'⟩).elim,fun hh hh' => (hi ⟨hh,hh'⟩).elim⟩
  refine ⟨⟨fun i => (witness i).choose, fun i => (witness i).choose_spec.choose,
    fun i hi hr => ((witness i).choose_spec.choose_spec.1 hi hr).1,
    fun i hi hr => ((witness i).choose_spec.choose_spec.1 hi hr).2.1,
    fun i hi hr => ((witness i).choose_spec.choose_spec.1 hi hr).2.2⟩,?_⟩
  intro i hi hw
  exact (witness i).choose_spec.choose_spec.2 hi hw

variable {a : ℕ → ℕ} {r : ℕ}

def Parents.src (P : Parents a r) (s : ℕ × Bool) : ℕ :=
  if s.2 then P.p s.1 else P.q s.1

theorem Parents.src_lt (P : Parents a r) (s : ℕ × Bool) (h : 0 < s.1) (hr : s.1 ≤ r) :
    P.src s < s.1 := by
  rcases s with ⟨i,b⟩
  cases b
  · exact P.qlt i h hr
  · exact P.plt i h hr

/-- Fuel counts the processed vertices r,r-1,...; old weights are retained at processed vertices. -/
def sweep (P : Parents a r) : ℕ → ℕ → ℕ
  | 0,j => if j=r then 1 else 0
  | n+1,j =>
    let i := r-n
    let w := sweep P n
    w j + (if j=P.p i then w i else 0) + (if j=P.q i then w i else 0)

def bwd (P : Parents a r) (i : ℕ) : ℕ := sweep P (r-i) i

theorem frontier_init (P : Parents a r) (f : ℕ → ℕ) :
    (∑ j ∈ range (r+1), sweep P 0 j * f j) = f r := by
  classical
  rw [sum_eq_single r]
  · simp [sweep]
  · intro j _ hj
    simp [sweep,hj]
  · simp

/-- A generic bound for weighted frontiers, proved by pushing one weight to two parents. -/
theorem weighted_step (P : Parents a r) (f : ℕ → ℕ) {n : ℕ} (hn : n < r) :
    (∑ j ∈ range (r-(n+1)+1), sweep P (n+1) j * f j) =
    (∑ j ∈ range (r-n+1), sweep P n j * f j) -
      sweep P n (r-n) * f (r-n) +
      sweep P n (r-n) * (f (P.p (r-n)) + f (P.q (r-n))) := by
  classical
  let i := r-n
  have hi : r-(n+1)+1=i := by dsimp [i]; omega
  rw [hi, sum_range_succ]
  have hp : P.p i ∈ range i := mem_range.mpr (P.plt i (by dsimp [i]; omega) (by dsimp [i]; omega))
  have hq : P.q i ∈ range i := mem_range.mpr (P.qlt i (by dsimp [i]; omega) (by dsimp [i]; omega))
  have one (j : ℕ) (hj : j ∈ range i) :
      (∑ k ∈ range i, (if k=j then sweep P n i else 0)*f k) = sweep P n i * f j := by
    rw [sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · exact fun h => (h hj).elim
  simp only [sweep, ← show i=r-n from rfl, add_mul, sum_add_distrib]
  rw [one _ hp,one _ hq,mul_add,Nat.add_sub_cancel]
  omega

theorem weighted_value (P : Parents a r) {n : ℕ} (hn : n ≤ r) :
    (∑ j ∈ range (r-n+1), sweep P n j * a j) = a r := by
  induction n with
  | zero => simpa using frontier_init P a
  | succ n ih =>
    rw [weighted_step P a (by omega), ← P.step (r-n) (by omega) (by omega)]
    have hs : sweep P n (r-n)*a (r-n) ≤
        ∑ j ∈ range (r-n+1), sweep P n j*a j :=
      single_le_sum (f:=fun j => sweep P n j*a j) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.lt_succ_self (r-n)))
    rw [Nat.sub_add_cancel hs, ih (by omega)]

theorem weighted_mass (P : Parents a r) {n : ℕ} (hn : n ≤ r) :
    (∑ j ∈ range (r-n+1), sweep P n j) ≤ 2^n := by
  induction n with
  | zero => simpa using (frontier_init P (fun _ => 1)).le
  | succ n ih =>
    have h := weighted_step P (fun _ => 1) (n:=n) (by omega)
    have hs : sweep P n (r-n) ≤ ∑ j ∈ range (r-n+1), sweep P n j :=
      single_le_sum (f:=fun j => sweep P n j) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.lt_succ_self (r-n)))
    simp only [mul_one] at h
    rw [h,pow_succ]
    have hb := ih (by omega)
    omega

def slots (k r : ℕ) : Finset (ℕ × Bool) := (Ioc k r).product univ

theorem slots_mem {k r : ℕ} {s : ℕ × Bool} :
    s ∈ slots k r ↔ k < s.1 ∧ s.1 ≤ r := by simp [slots]

theorem slots_card (k r : ℕ) : (slots k r).card = 2*(r-k) := by
  simp [slots,Nat.card_Ioc,Nat.mul_comm]

def near (P : Parents a r) (i : ℕ) : Finset (ℕ × Bool) :=
  (slots i r).filter fun s => P.src s=i

def pass (P : Parents a r) (t : ℕ) : Finset (ℕ × Bool) :=
  (slots t r).filter fun s => P.src s < t

theorem sweep_formula (P : Parents a r) {n j : ℕ} (hn : n ≤ r) (hj : j ≤ r-n) :
    sweep P n j = (if j=r then 1 else 0) +
      ∑ s ∈ slots (r-n) r, if P.src s=j then bwd P s.1 else 0 := by
  classical
  induction n with
  | zero => simp [sweep,slots]
  | succ n ih =>
    let i := r-n
    have hi : r-(n+1)=i-1 := by dsimp [i]; omega
    have hri : 0 < i := by dsimp [i]; omega
    have hii : i ≤ r := by dsimp [i]; omega
    have hsplit : slots (i-1) r =
        insert (i,false) (insert (i,true) (slots i r)) := by
      ext s
      rcases s with ⟨l,b⟩
      cases b <;> simp only [slots_mem,mem_insert,Prod.mk.injEq,Bool.false_eq_true,
        Bool.true_eq_false,and_false,and_true,or_false,false_or] <;> omega
    have hbi : bwd P i=sweep P n i := by
      unfold bwd
      have : r-i=n := by dsimp [i]; omega
      rw [this]
    rw [sweep,ih (by omega) (by omega),hi,hsplit,sum_insert (by simp [slots_mem]),
      sum_insert (by simp [slots_mem])]
    simp only [show P.src (i,false)=P.q i from rfl,
      show P.src (i,true)=P.p i from rfl, hbi, eq_comm (a:=j)]
    dsimp only [i] at *
    omega

theorem bwd_formula (P : Parents a r) {i : ℕ} (hi : i < r) :
    bwd P i = ∑ s ∈ near P i, bwd P s.1 := by
  classical
  have hn : r-(r-i)=i := by omega
  conv_lhs => unfold bwd
  rw [sweep_formula P (by omega) (by omega),hn,if_neg (by omega : i ≠ r),zero_add]
  rw [near,sum_filter]

theorem flat_front (P : Parents a r) {t W j : ℕ} (ht : t+W ≤ r) (hj : j < t)
    (hf : ∀ i, t < i → i ≤ t+W → P.p i=i-1 ∧ P.q i=i-1) :
    sweep P (r-t) j = sweep P (r-(t+W)) j := by
  induction W with
  | zero => simp
  | succ W ih =>
    have hfirst : r-(t+W)=r-(t+(W+1))+1 := by omega
    have hval : r-(r-(t+(W+1)))=t+(W+1) := by omega
    rw [ih (by omega) (fun i hi hr => hf i hi (by omega)), hfirst, sweep]
    rw [hval, (hf _ (by omega) (by omega)).1, (hf _ (by omega) (by omega)).2]
    simp only [if_neg (show j ≠ t+(W+1)-1 by omega),add_zero]


def values (a : ℕ → ℕ) (t : ℕ) : Finset ℕ := (range (t+1)).image a

theorem values_mem {a : ℕ → ℕ} {i t : ℕ} (h : i ≤ t) : a i ∈ values a t :=
  mem_image_of_mem a (mem_range.mpr (by omega))

theorem values_le (a : ℕ → ℕ) (t : ℕ) : (values a t).card ≤ t+1 := by
  simpa [values] using (card_image_le (s:=range (t+1)) (f:=a))

theorem values_built (hc : Chain a r) {t : ℕ} (ht : t ≤ r) : Built (values a t) := by
  constructor
  · simpa only [hc.one] using values_mem (a:=a) (i:=0) (t:=t) (by omega)
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hc.pos (by have := mem_range.mp hi; omega)
  · intro x hx hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi' := mem_range.mp hi
    have hi0 : 0 < i := by
      by_contra h
      have : i=0 := by omega
      exact hn (by simpa only [this] using hc.one)
    obtain ⟨j,hj,k,hk,he⟩ := hc.step i hi0 (by omega)
    exact ⟨a j,values_mem (by omega),a k,values_mem (by omega),he⟩

theorem value_inj (hc : Chain a r) {i j : ℕ} (hi : i ≤ r) (hj : j ≤ r)
    (hij : a i=a j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (ne_of_lt (hc.mono i j h hj) hij).elim
  · exact h
  · exact (ne_of_lt (hc.mono j i h hi) hij.symm).elim

theorem all_used (hc : Chain a r) (hmin : Least (a r) r) (P : Parents a r)
    {i : ℕ} (hi : i < r) : (near P i).Nonempty := by
  by_contra hb
  have hnot : ∀ k, 0 < k → k ≤ r → P.p k ≠ i ∧ P.q k ≠ i := by
    intro k hk hkr
    have hp := P.plt k hk hkr
    have hq := P.qlt k hk hkr
    constructor
    · intro h
      exact hb ⟨(k,true),mem_filter.mpr ⟨slots_mem.mpr ⟨by omega,hkr⟩,h⟩⟩
    · intro h
      exact hb ⟨(k,false),mem_filter.mpr ⟨slots_mem.mpr ⟨by omega,hkr⟩,h⟩⟩
  have hi0 : i ≠ 0 := by
    intro he
    have hr : 1 ≤ r := by omega
    have hp := P.plt 1 (by omega) hr
    have hp0 : P.p 1=i := by omega
    exact (hnot 1 (by omega) hr).1 hp0
  let S := (values a r).erase (a i)
  have htarget : a r ∈ S := mem_erase.mpr ⟨
    (ne_of_lt (hc.mono i r hi le_rfl)).symm, values_mem le_rfl⟩
  have hS : Built S := by
    constructor
    · have hlt : 1 < a i := by simpa only [hc.one] using hc.mono 0 i (by omega) hi.le
      exact mem_erase.mpr ⟨hlt.ne, (values_built hc (t:=r) le_rfl).one⟩
    · intro x hx
      exact (values_built hc (t:=r) le_rfl).pos x (mem_erase.mp hx).2
    · intro x hx hx1
      obtain ⟨k,hk,rfl⟩ := mem_image.mp (mem_erase.mp hx).2
      have hkr : k ≤ r := by have := mem_range.mp hk; omega
      have hk0 : 0 < k := by
        by_contra h
        have : k=0 := by omega
        exact hx1 (by simpa only [this] using hc.one)
      have hp := P.plt k hk0 hkr
      have hq := P.qlt k hk0 hkr
      have hnp := fun h => (hnot k hk0 hkr).1 (value_inj hc (by omega) hi.le h)
      have hnq := fun h => (hnot k hk0 hkr).2 (value_inj hc (by omega) hi.le h)
      exact ⟨a (P.p k),mem_erase.mpr ⟨hnp,values_mem (by omega)⟩,
        a (P.q k),mem_erase.mpr ⟨hnq,values_mem (by omega)⟩,P.step k hk0 hkr⟩
  have hlow := hmin S hS htarget
  have hhigh := values_le a r
  change r+1 ≤ ((values a r).erase (a i)).card at hlow
  rw [card_erase_of_mem (values_mem (a:=a) (t:=r) hi.le)] at hlow
  omega

theorem bwd_pos (P : Parents a r) (huse : ∀ i < r, (near P i).Nonempty) :
    ∀ i ≤ r, 0 < bwd P i := by
  have aux : ∀ n, n ≤ r → 0 < bwd P (r-n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hn0 : n=0
      · simp [hn0,bwd,sweep]
      · have hi : r-n < r := by omega
        rw [bwd_formula P hi]
        obtain ⟨s,hs⟩ := huse _ hi
        have ht := slots_mem.mp (mem_filter.mp hs).1
        have he : r-(r-s.1)=s.1 := by omega
        have hb := ih (r-s.1) (by omega) (by omega)
        rw [he] at hb
        exact hb.trans_le (single_le_sum (f:=fun s => bwd P s.1) (fun _ _ => Nat.zero_le _) hs)
  intro i hi
  have h := aux (r-i) (by omega)
  rwa [show r-(r-i)=i by omega] at h

/-- Insert the sum of a nonempty list of already built numbers. -/
theorem insert_sum {S : Finset ℕ} (hS : Built S) (a : ℕ) (l : List ℕ)
    (ha : a ∈ S) (hl : ∀ x ∈ l,x ∈ S) :
    ∃ T : Finset ℕ, Built T ∧ S ⊆ T ∧ a+l.sum ∈ T ∧ T.card ≤ S.card+l.length := by
  induction l generalizing S a with
  | nil => exact ⟨S,hS,Subset.rfl,by simpa using ha,by simp⟩
  | cons b l ih =>
    have hb := hl b (by simp)
    let U := insert (a+b) S
    have hU : Built U := by
      constructor
      · exact mem_insert_of_mem hS.one
      · intro x hx
        rcases mem_insert.mp hx with h|h
        · rw [h]
          exact Nat.add_pos_left (hS.pos _ ha) _
        · exact hS.pos _ h
      · intro x hx hx1
        rcases mem_insert.mp hx with h|h
        · exact ⟨a,mem_insert_of_mem ha,b,mem_insert_of_mem hb,h⟩
        · obtain ⟨y,hy,z,hz,he⟩ := hS.step x h hx1
          exact ⟨y,mem_insert_of_mem hy,z,mem_insert_of_mem hz,he⟩
    obtain ⟨T,hT,hST,hsum,hcard⟩ := ih hU (a+b) (mem_insert_self _ _)
      (fun x hx => mem_insert_of_mem (hl x (by simp [hx])))
    have hUcard : U.card ≤ S.card+1 := card_insert_le _ _
    exact ⟨T,hT,fun x hx => hST (mem_insert_of_mem hx),
      by simpa only [List.sum_cons,Nat.add_assoc] using hsum, by simp only [List.length_cons]; omega⟩

theorem reverse_built (P : Parents a r) (huse : ∀ i < r, (near P i).Nonempty)
    {n : ℕ} (hn : n ≤ r) :
    ∃ Y : Finset ℕ, Built Y ∧ (∀ i, r-n ≤ i → i ≤ r → bwd P i ∈ Y) ∧
      Y.card ≤ 1+∑ i ∈ Ico (r-n) r, ((near P i).card-1) := by
  classical
  induction n with
  | zero =>
    refine ⟨{1},⟨by simp,?_,?_⟩,?_,by simp⟩
    · intro x hx
      rw [mem_singleton.mp hx]
      omega
    · intro x hx hn
      exact (hn (mem_singleton.mp hx)).elim
    · intro i hi hr
      have : i=r := by omega
      subst i
      simp [bwd,sweep]
  | succ n ih =>
    obtain ⟨Y,hY,hinc,hYcard⟩ := ih (by omega)
    let i := r-(n+1)
    have hi : i < r := by dsimp [i]; omega
    have hs : r-n=i+1 := by dsimp [i]; omega
    let l := (near P i).toList.map (fun s => bwd P s.1)
    have hmem : ∀ b ∈ l,b ∈ Y := by
      intro b hb
      obtain ⟨s,hs',rfl⟩ := List.mem_map.mp hb
      have hz := slots_mem.mp (mem_filter.mp (mem_toList.mp hs')).1
      exact hinc _ (by omega) hz.2
    have hl : l.sum=bwd P i := by
      rw [bwd_formula P hi]
      exact sum_map_toList _ _
    have hllen : l.length=(near P i).card := by simp [l]
    have hl' : l≠[] := by
      intro he
      have hpos := card_pos.mpr (huse i hi)
      rw [he] at hllen
      simp at hllen
      omega
    cases he : l with
    | nil => exact (hl' he).elim
    | cons b bs =>
      obtain ⟨T,hT,hYT,hTsum,hTcard⟩ := insert_sum hY b bs
        (hmem b (by simp [he])) (fun x hx => hmem x (by simp [he,hx]))
      refine ⟨T,hT,?_,?_⟩
      · intro j hj hkr
        by_cases hej : j=i
        · subst j
          simp only [he,List.sum_cons] at hl
          simpa only [hl] using hTsum
        · exact hYT (hinc j (by dsimp [i] at hej; omega) hkr)
      · change T.card ≤ 1+∑ j ∈ Ico i r, ((near P j).card-1)
        have hsplit : Ico i r = insert i (Ico (i+1) r) := by
          ext j
          simp only [mem_Ico,mem_insert]
          omega
        rw [hsplit,sum_insert (by simp),←hs]
        simp only [he,List.length_cons] at hllen
        omega

theorem slot_budget (P : Parents a r) {t : ℕ} (ht : t ≤ r)
    (huse : ∀ i < r, (near P i).Nonempty) :
    (∑ i ∈ Ico t r, ((near P i).card-1))+(pass P t).card = r-t := by
  classical
  let U := slots t r
  let S := Ico t r
  have hnear (i : ℕ) (hi : i ∈ S) : near P i = U.filter fun s => P.src s=i := by
    have his := mem_Ico.mp hi
    ext s
    constructor
    · intro hs
      have hs' := mem_filter.mp hs
      have hs'' := slots_mem.mp hs'.1
      exact mem_filter.mpr ⟨slots_mem.mpr ⟨lt_of_le_of_lt his.1 hs''.1,hs''.2⟩,hs'.2⟩
    · intro hs
      have hs' := mem_filter.mp hs
      have hs'' := slots_mem.mp hs'.1
      have hsrc := P.src_lt s (by omega) hs''.2
      exact mem_filter.mpr ⟨slots_mem.mpr ⟨by omega,hs''.2⟩,hs'.2⟩
  have hsel : U.filter (fun s => P.src s ∈ S) = U.filter (fun s => ¬ P.src s < t) := by
    ext s
    constructor
    · intro hs
      have h := mem_filter.mp hs
      exact mem_filter.mpr ⟨h.1,not_lt_of_ge (mem_Ico.mp h.2).1⟩
    · intro hs
      have h := mem_filter.mp hs
      have hh := slots_mem.mp h.1
      exact mem_filter.mpr ⟨h.1,mem_Ico.mpr ⟨le_of_not_gt h.2,
        (P.src_lt s (by omega) hh.2).trans_le hh.2⟩⟩
  have h1 : (∑ i ∈ S, (near P i).card) = (U.filter (fun s => ¬P.src s < t)).card := by
    rw [← hsel, ← sum_card_fiberwise_eq_card_filter U S P.src]
    exact sum_congr rfl (fun i hi => congrArg Finset.card (hnear i hi))
  have hp : (pass P t).card + (∑ i ∈ S,(near P i).card) = 2*(r-t) := by
    rw [h1]
    exact (card_filter_add_card_filter_not (s:=U) (p:=fun s => P.src s < t)).trans (slots_card _ _)
  have hd : (∑ i ∈ S, ((near P i).card-1)) + (r-t) = (∑ i ∈ S, (near P i).card) := by
    have hS : S.card=r-t := by simp [S,Nat.card_Ico]
    rw [←hS,card_eq_sum_ones,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    exact Nat.sub_add_cancel (card_pos.mpr (huse i (mem_Ico.mp hi).2))
  change (∑ i ∈ S, ((near P i).card-1))+(pass P t).card = r-t
  omega

theorem split_sum (P : Parents a r) {t : ℕ} (ht : t ≤ r) :
    (∑ j ∈ range t, sweep P (r-t) j*a j) =
      ∑ s ∈ pass P t, a (P.src s)*bwd P s.1 := by
  classical
  have h1 : r-(r-t)=t := by omega
  calc
    _ = ∑ j ∈ range t, ∑ s ∈ slots t r, (if P.src s=j then bwd P s.1 else 0)*a j := by
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [sweep_formula P (by omega) (by omega),h1,if_neg (by omega : j ≠ r),zero_add,sum_mul]
    _ = ∑ s ∈ slots t r, ∑ j ∈ range t, (if P.src s=j then bwd P s.1 else 0)*a j := sum_comm
    _ = _ := by
      rw [pass,sum_filter]
      apply sum_congr rfl
      intro s _
      by_cases hs : P.src s < t
      · rw [if_pos hs,sum_eq_single (P.src s)]
        · simp [Nat.mul_comm]
        · intro j hj hne
          simp [Ne.symm hne]
        · exact fun h => (h (mem_range.mpr hs)).elim
      · rw [if_neg hs]
        exact sum_eq_zero (fun j hj => by
          have hj' := mem_range.mp hj
          simp [show P.src s ≠ j by omega])

theorem length_cap (hc : Chain a r) {t : ℕ} (ht : t ≤ r) : a t ≤ 2^t := by
  induction t with
  | zero => simp [hc.one]
  | succ t ih =>
    obtain ⟨j,hj,k,hk,he⟩ := hc.step (t+1) (by omega) ht
    rw [he,pow_succ]
    have h1 := hc.le (show j ≤ t by omega) (show t ≤ r by omega)
    have h2 := hc.le (show k ≤ t by omega) (show t ≤ r by omega)
    have h3 := ih (by omega)
    omega

theorem flat_bound (P : Parents a r) (hc : Chain a r) {t W : ℕ} (ht : t+W ≤ r)
    (hf : ∀ i, t < i → i ≤ t+W → P.p i=i-1 ∧ P.q i=i-1) :
    (∑ s ∈ pass P t, a (P.src s)*bwd P s.1)*2^W ≤ 2^r := by
  rw [←split_sum P (show t ≤ r by omega)]
  have hb : (∑ j ∈ range t,sweep P (r-t) j*a j) ≤ 2^(r-(t+W))*2^t := by
    calc
      _ ≤ ∑ j ∈ range t,sweep P (r-(t+W)) j*2^t := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        rw [flat_front P ht hj' hf]
        exact Nat.mul_le_mul_left _ ((hc.le hj'.le (by omega)).trans (length_cap hc (by omega)))
      _ ≤ (∑ j ∈ range (r-(r-(t+W))+1), sweep P (r-(t+W)) j)*2^t := by
        rw [←sum_mul]
        exact Nat.mul_le_mul_right _ (sum_le_sum_of_subset_of_nonneg
          (fun j hj => mem_range.mpr (by have := mem_range.mp hj; omega))
          (fun _ _ _ => Nat.zero_le _))
      _ ≤ _ := Nat.mul_le_mul_right _ (weighted_mass P (by omega))
  apply (Nat.mul_le_mul_right _ hb).trans
  rw [←pow_add,←pow_add,show r-(t+W)+t+W=r by omega]

end Cut

open Cut in
theorem cut {a : ℕ → ℕ} {r t W : ℕ} (hc : Chain a r) (hmin : Least (a r) r)
    (ht : t+W ≤ r) (hflat : ∀ i, t < i → i ≤ t+W → a i=2*a (i-1)) :
    ∃ (X Y : Finset ℕ) (B : ℕ) (ps : List (ℕ × ℕ)),
      Built X ∧ Built Y ∧ a t ∈ X ∧ B ∈ Y ∧
      X.card + Y.card + ps.length ≤ r + 2 ∧
      (∀ p ∈ ps, p.1 ∈ X ∧ p.2 ∈ Y) ∧
      a r = a t * B + valSum ps ∧ valSum ps * 2^W ≤ 2^r := by
  classical
  obtain ⟨P,hP⟩ := parents_exists hc hflat
  have huse : ∀ i < r, (near P i).Nonempty := fun _ hi => all_used hc hmin P hi
  obtain ⟨Y,hY,hYmem,hYcard⟩ := reverse_built P huse (n:=r-t) (by omega)
  have hr : r-(r-t)=t := by omega
  rw [hr] at hYmem hYcard
  let ps := (pass P t).toList.map (fun s => (a (P.src s),bwd P s.1))
  have hps : valSum ps = ∑ s ∈ pass P t, a (P.src s)*bwd P s.1 := by
    unfold valSum ps
    rw [List.map_map]
    exact sum_map_toList _ _
  refine ⟨values a t,Y,bwd P t,ps,values_built hc (by omega),hY,values_mem le_rfl,
    hYmem t le_rfl (by omega),?_,?_,?_,?_⟩
  · have hv := values_le a t
    have hb := slot_budget P (t:=t) (by omega) huse
    have hs : ps.length=(pass P t).card := by simp [ps]
    omega
  · intro p hp
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
    have hs' := mem_filter.mp (mem_toList.mp hs)
    have hs'' := slots_mem.mp hs'.1
    exact ⟨values_mem (by omega), hYmem _ (by omega) hs''.2⟩
  · have hv := weighted_value P (n:=r-t) (by omega)
    rw [hr,sum_range_succ,split_sum P (show t ≤ r by omega),←hps] at hv
    simpa only [bwd,Nat.add_comm,Nat.mul_comm] using hv.symm
  · rw [hps]
    exact flat_bound P hc ht hP

end A261
end

-- A261High
section
namespace A261

private theorem high_pow_le {j k : ℕ} (h : j≤ k) : (2:ℕ)^j≤2^k :=
  Nat.pow_le_pow_right (by decide) h

private theorem high_pow_lt {j k : ℕ} (h : j< k) : (2:ℕ)^j<2^k :=
  Nat.pow_lt_pow_right Nat.one_lt_two h

theorem high {a : ℕ → ℕ} {r L M h : ℕ} (hc : Chain a r)
    (hL : 2^40 ≤ L) (hM : 128*L ≤ M) (hh : h=0 ∨ h=2)
    (he : a r = 2^h*(179*2^M+51*2^L+47)) (hmin : Least (a r) r)
    (hr : r < M+14) :
    ∃ (X Y : Finset ℕ) (A B : ℕ) (ps : List (ℕ × ℕ)),
      Built X ∧ Built Y ∧ A ∈ X ∧ B ∈ Y ∧ X.card+Y.card+ps.length ≤ M+15 ∧
      Pairs X Y ps ∧ A*B=179*2^(M+h) ∧ valSum ps=2^h*(51*2^L+47) := by
  let U := M+h
  let C : ℕ := 179*2^U
  let Z : ℕ := 2^h*(51*2^L+47)
  have hsum : a r=C+Z := by
    rw [he]
    dsimp [C,Z,U]
    rw [pow_add]
    ring
  have hpM : (2:ℕ)^M≤2^U := high_pow_le (by dsimp [U]; omega)
  have hC : 179*2^M≤ C := Nat.mul_le_mul_left 179 hpM
  have hMr : M≤ r := by
    have h := hc.pow_upper le_rfl
    have h' : (2:ℕ)^M≤2^r := by omega
    exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp h'
  have hg₀ : (2:ℕ)^r≤8192*2^M := by
    have h := high_pow_le (show r≤ M+13 by omega)
    rwa [pow_add,show (2:ℕ)^13=8192 by decide,mul_comm] at h
  have hg : (2:ℕ)^r≤64*a r := by omega
  obtain ⟨t,ht,ha,hflat⟩ := chain_flat hc hg (by omega : 0< L) (by omega : 116*L≤ r)
  obtain ⟨X,Y,B,ps,hX,hY,hA,hB,hcard,hpairs,hs,hbound⟩ :=
    cut hc hmin ht hflat
  let P := a t*B
  let E := valSum ps
  have hsum' : P+E=C+Z := hs.symm.trans hsum
  have hEl : E<(2:ℕ)^(M-L) := by
    by_contra! h'
    have hmul := Nat.mul_le_mul_right ((2:ℕ)^(2*L)) h'
    rw [← pow_add,show M-L+2*L=M+L by omega] at hmul
    exact (not_le_of_gt (high_pow_lt (show r< M+L by omega))) (hmul.trans hbound)
  have hZ : Z<(2:ℕ)^(2*L) := by
    have hp : 0<(2:ℕ)^L := by positivity
    have hh4 : (2:ℕ)^h≤4 := by rcases hh with rfl|rfl <;> decide
    have hb : Z≤4*(51*2^L+47) := Nat.mul_le_mul_right _ hh4
    have hx : (2:ℕ)^L*512≤2^(2*L) := by
      have h := high_pow_le (show L+9≤2*L by omega)
      rwa [pow_add,show (2:ℕ)^9=512 by decide] at h
    omega
  let q : ℕ := 2^(2*L)
  have hdP : q ∣ P := dvd_mul_of_dvd_left ha B
  have hdC : q ∣ C := dvd_mul_of_dvd_right (pow_dvd_pow 2 (by dsimp [U]; omega : 2*L≤ U)) 179
  have hres : E%q=Z := by
    have hmod := congrArg (fun n : ℕ => n%q) hsum'
    have hh : E % q = Z % q := by
      simpa only [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdP, Nat.mod_eq_zero_of_dvd hdC,
        zero_add, Nat.mod_mod] using hmod
    exact hh.trans (Nat.mod_eq_of_lt (show Z< q from hZ))
  have hZE : Z≤ E := by rw [← hres]; exact Nat.mod_le _ _
  have hEq : E=Z := by
    by_contra! hne
    let d := E-Z
    have hd : d≠0 := by dsimp [d];omega
    have hdl : d<(2:ℕ)^(M-L) := by dsimp [d]; omega
    have hleU : M-L≤ U := by dsimp [U]; omega
    have hdu : d<2^U := hdl.trans_le (high_pow_le hleU)
    have hAB : P=C-d := by dsimp [d]; omega
    have hPlo : 178*2^U< P := by dsimp [C] at hAB; omega
    have hPC : d≤ C := by dsimp [C];omega
    have hCdvd : (2:ℕ)^U ∣ C := ⟨179,by simp [C,mul_comm]⟩
    have hbig : U≤ wt P+(M-L) := by
      rw [hAB]
      exact wt_sub_lower hCdvd hd hdl hleU hPC
    obtain ⟨T,hT,hMem,hSize⟩ := hX.splice hY hA hB
    obtain ⟨J,hJT,hTight⟩ := hT.tight hMem
    obtain ⟨b,s,hb,hEnd,hJ,_,_⟩ := tight_sorted hTight
    have hJc := Finset.card_le_card hJT
    have hsR : s≤ r := by omega
    have hpB : 178*2^M≤ P := (Nat.mul_le_mul_left 178 hpM).trans hPlo.le
    have hbG : (2:ℕ)^s≤64*b s := by
      have h₂ := high_pow_le hsR
      change b s=P at hEnd
      omega
    have hwt := chain_wt hb hbG
    change b s=P at hEnd
    rw [hEnd] at hwt
    dsimp [U] at hbig
    omega
  have hPC : P=C := by omega
  exact ⟨X,Y,a t,B,ps,hX,hY,hA,hB,by omega,hpairs,hPC,hEq⟩

end A261
end

-- A261Finite
section
namespace A261

private def word (a : ℕ → ℕ) (i : ℕ) : List ℕ :=
  (List.range (i+1)).map a

private theorem word_succ (a : ℕ → ℕ) (i : ℕ) :
    word a (i+1) = word a i ++ [a (i+1)] := by
  unfold word
  rw [List.range_succ, List.map_append] <;> rfl

private theorem word_mem (a : ℕ → ℕ) {j i : ℕ} (h : j ≤ i) :
    a j ∈ word a i :=
  List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩

private theorem word_last (a : ℕ → ℕ) (i : ℕ) :
    (word a i).getLastD 0 = a i := by
  cases i with
  | zero => simp [word]
  | succ i =>
    rw [word_succ]
    simp

private theorem word_penult (a : ℕ → ℕ) {i : ℕ} (hi : 0< i) :
    (word a i).dropLast.getLastD 0 = a (i-1) := by
  cases i with
  | zero => omega
  | succ i =>
    rw [word_succ, List.dropLast_append_cons]
    simpa only [List.dropLast_singleton, List.append_nil, Nat.add_sub_cancel] using word_last a i

private def next (N s goal fuel : ℕ) (w : List ℕ) : List (List ℕ) :=
  let lower := 2^(w.length-s)
  let more := 2^(fuel-w.length)
  (((w.flatMap (fun x => w.map (fun y => x+y))).eraseDups).filter
    (fun z => decide (w.getLastD 0 < z ∧ z ≤ N ∧ lower ≤ z ∧ goal ≤ z*more))).map
      (fun z => w++[z])

private def levelWords (N s goal fuel : ℕ) : ℕ → List (List ℕ)
  | 0 => [[1]]
  | i+1 => (levelWords N s goal fuel i).flatMap (next N s goal fuel)

private def layers (N s target f : ℕ) : List (List ℕ) :=
  (List.range (f+1)).flatMap (levelWords N s target f)

private theorem exact_complete {a : ℕ → ℕ} {i N s target fuel : ℕ}
    (h : Chain a i) (hN : a i ≤ N) (hs : small a i ≤ s)
    (hneed : ∀ j≤ i, target ≤ a j*2^(fuel-j)) :
    word a i ∈ levelWords N s target fuel i := by
  induction i with
  | zero => simp [levelWords,word,h.one]
  | succ i ih =>
    have hi : i ≤ i+1 := by omega
    have hm := ih (h.initialSubchain hi) ((h.le hi le_rfl).trans hN)
      ((h.small_mono hi le_rfl).trans hs) (fun j hj => hneed j (hj.trans hi))
    obtain ⟨j,hj,k,hk,he⟩ := h.step (i+1) (by omega) le_rfl
    rw [word_succ]
    change _ ∈ (levelWords N s target fuel i).flatMap (next N s target fuel)
    apply List.mem_flatMap.mpr
    refine ⟨word a i,hm,?_⟩
    unfold next
    apply List.mem_map.mpr
    refine ⟨a (i+1),?_ ,rfl⟩
    rw [List.mem_filter, List.mem_eraseDups]
    refine ⟨?_, decide_eq_true ?_⟩
    · exact List.mem_flatMap.mpr ⟨a j,word_mem a (by omega),
        List.mem_map.mpr ⟨a k,word_mem a (by omega),he.symm⟩⟩
    · have hlen : (word a i).length = i+1 := by simp [word]
      rw [word_last,hlen]
      refine ⟨h.mono i (i+1) (by omega) le_rfl,hN,?_,hneed (i+1) le_rfl⟩
      apply (Nat.le_log_iff_pow_le (by decide : 1<2) (h.pos le_rfl).ne').1
      change i+1-s ≤ lvl (a (i+1))
      unfold small at hs
      omega

private theorem exact_target {a : ℕ → ℕ} {i N s target fuel : ℕ}
    (h : Chain a i) (hN : a i ≤ N) (hs : small a i ≤ s)
    (hf : i≤ fuel) (ht : target≤ a i) :
    word a i ∈ levelWords N s target fuel i := by
  apply exact_complete h hN hs
  intro j hj
  have h₁ := h.exp_bound hj (le_rfl : i≤ i)
  have h₂ := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show i-j≤ fuel-j by omega)
  rw [mul_comm (2^(i-j) : ℕ)] at h₁
  exact ht.trans (h₁.trans (Nat.mul_le_mul_left (a j) h₂))

private theorem layers_complete {a : ℕ → ℕ} {i N s target f : ℕ}
    (h : Chain a i) (hN : a i ≤ N) (hs : small a i ≤ s) (hf : i ≤ f)
    (ht : target≤ a i) : word a i ∈ layers N s target f :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),exact_target h hN hs hf ht⟩

private def hasSplit (w : List ℕ) : Bool :=
  w.any (fun a => w.any (fun b => (List.range 6).any (fun e => a+2^e*b==47)))

private theorem hasSplit_true {a : ℕ → ℕ} {r i j e : ℕ}
    (hc : Chain a r) (hi : i≤ r) (hj : j≤ r) (he : a i + 2^e*a j=47) :
    hasSplit (word a r)=true := by
  have hb := hc.pos hj
  have hp : 2^e ≤ 47 := (Nat.le_mul_of_pos_right _ hb).trans (by omega)
  have he' : e < 6 := by
    by_contra! he'
    have hh := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) he'
    omega
  exact List.any_eq_true.mpr ⟨a i,word_mem a hi,
    List.any_eq_true.mpr ⟨a j,word_mem a hj,
      List.any_eq_true.mpr ⟨e,List.mem_range.mpr he',beq_iff_eq.mpr he⟩⟩⟩

private def pairSum (w : List ℕ) (n : ℕ) : Bool :=
  w.any (fun x => w.any (fun y => x+y==n))

private theorem pairSum_true {a : ℕ → ℕ} {r j k n : ℕ}
    (hj : j≤ r) (hk : k≤ r) (he : a j+a k=n) :
    pairSum (word a r) n = true :=
  List.any_eq_true.mpr ⟨a j,word_mem a hj,
    List.any_eq_true.mpr ⟨a k,word_mem a hk,beq_iff_eq.mpr he⟩⟩

private def descendants (N s target fuel : ℕ) (ws : List (List ℕ)) :
    ℕ → List (List ℕ)
  | 0 => ws
  | i+1 => (descendants N s target fuel ws i).flatMap (next N s target fuel)

private theorem descendants_split (N s target f c k : ℕ) :
    levelWords N s target f (c+k) =
      descendants N s target f (levelWords N s target f c) k := by
  induction k with
  | zero => simp [descendants]
  | succ k ih =>
    change (levelWords N s target f (c+k)).flatMap (next N s target f) = _
    rw [ih]
    rfl

private theorem descendants_seed {N s target f k : ℕ} {ws : List (List ℕ)}
    {w : List ℕ} (hw : w ∈ descendants N s target f ws k) :
    ∃ seed ∈ ws, w ∈ descendants N s target f [seed] k := by
  induction k generalizing w with
  | zero => exact ⟨w,hw,by simp [descendants]⟩
  | succ k ih =>
    obtain ⟨v,hv,hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨seed,hseed,hv'⟩ := ih hv
    exact ⟨seed,hseed,List.mem_flatMap.mpr ⟨v,hv',hw⟩⟩

private theorem table_finish {N s target f c : ℕ} {P : List ℕ → Bool}
    {seeds : List (List ℕ)}
    (hseeds : (levelWords N s target f c).all (fun w => decide (w∈seeds))=true)
    (hroot : ∀ w∈seeds, ∀ k≤ f-c,
      (descendants N s target f [w] k).all P=true)
    {j : ℕ}
    (hj : c≤ j) (hf : j≤ f) :
    (levelWords N s target f j).all P=true := by
  apply List.all_eq_true.mpr
  intro w hw
  have he : j=c+(j-c) := by omega
  rw [he,descendants_split] at hw
  obtain ⟨seed,hseed,hdesc⟩ := descendants_seed hw
  have hm : seed∈seeds := of_decide_eq_true (List.all_eq_true.mp hseeds _ hseed)
  exact List.all_eq_true.mp (hroot seed hm (j-c) (by omega)) _ hdesc

private theorem all_tail_layers {N s target f : ℕ} {P : List ℕ → Bool}
    {seed : List ℕ} {d : ℕ}
    (h : ((List.range (d+1)).flatMap (descendants N s target f [seed])).all P=true)
    {k : ℕ} (hk : k≤ d) : (descendants N s target f [seed] k).all P=true := by
  apply List.all_eq_true.mpr
  intro w hw
  exact List.all_eq_true.mp h _ (List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),hw⟩)


private def check47P : List ℕ → Bool := fun w => !(w.getLastD 0 == 47)
private def check47Seeds : List (List ℕ) := [[1,2,3,4,6],[1,2,3,4,7],[1,2,3,4,8],[1,2,3,5,6],[1,2,3,5,7],[1,2,3,5,8],[1,2,3,5,10],[1,2,3,6,7],[1,2,3,6,8],[1,2,3,6,9],[1,2,3,6,12],[1,2,4,5,6],[1,2,4,5,7],[1,2,4,5,8],[1,2,4,5,9],[1,2,4,5,10],[1,2,4,6,7],[1,2,4,6,8],[1,2,4,6,10],[1,2,4,6,12],[1,2,4,8,9],[1,2,4,8,10],[1,2,4,8,12],[1,2,4,8,16]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47Roots : (levelWords 47 2 47 7 4).all (fun w => decide (w∈check47Seeds))=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47Early : ((List.range 4).flatMap (levelWords 47 2 47 7)).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_0 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,3,4,6]])).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_1 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,3,4,7]])).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_2 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,3,4,8]])).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_3 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,3,5,6]])).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_4 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,3,5,7]])).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_5 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,3,5,8]])).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_6 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,3,5,10]])).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_7 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,3,6,7]])).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_8 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,3,6,8]])).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_9 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,3,6,9]])).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_10 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,3,6,12]])).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_11 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,4,5,6]])).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_12 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,4,5,7]])).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_13 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,4,5,8]])).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_14 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,4,5,9]])).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_15 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,4,5,10]])).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_16 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,4,6,7]])).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_17 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,4,6,8]])).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_18 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,4,6,10]])).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_19 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,4,6,12]])).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_20 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,4,8,9]])).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_21 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,4,8,10]])).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_22 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,4,8,12]])).all check47P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47_23 : ((List.range 4).flatMap (descendants 47 2 47 7 [[1,2,4,8,16]])).all check47P=true := by decide +kernel

private theorem check47Tail : ∀ w∈check47Seeds, ∀ k≤3,
    (descendants 47 2 47 7 [w] k).all check47P=true := by
  intro w h k hk
  have hd : w=[1,2,3,4,6] ∨ w=[1,2,3,4,7] ∨ w=[1,2,3,4,8] ∨ w=[1,2,3,5,6] ∨ w=[1,2,3,5,7] ∨ w=[1,2,3,5,8] ∨ w=[1,2,3,5,10] ∨ w=[1,2,3,6,7] ∨ w=[1,2,3,6,8] ∨ w=[1,2,3,6,9] ∨ w=[1,2,3,6,12] ∨ w=[1,2,4,5,6] ∨ w=[1,2,4,5,7] ∨ w=[1,2,4,5,8] ∨ w=[1,2,4,5,9] ∨ w=[1,2,4,5,10] ∨ w=[1,2,4,6,7] ∨ w=[1,2,4,6,8] ∨ w=[1,2,4,6,10] ∨ w=[1,2,4,6,12] ∨ w=[1,2,4,8,9] ∨ w=[1,2,4,8,10] ∨ w=[1,2,4,8,12] ∨ w=[1,2,4,8,16] := by simpa [check47Seeds] using h
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact all_tail_layers check47_0 hk
  · exact all_tail_layers check47_1 hk
  · exact all_tail_layers check47_2 hk
  · exact all_tail_layers check47_3 hk
  · exact all_tail_layers check47_4 hk
  · exact all_tail_layers check47_5 hk
  · exact all_tail_layers check47_6 hk
  · exact all_tail_layers check47_7 hk
  · exact all_tail_layers check47_8 hk
  · exact all_tail_layers check47_9 hk
  · exact all_tail_layers check47_10 hk
  · exact all_tail_layers check47_11 hk
  · exact all_tail_layers check47_12 hk
  · exact all_tail_layers check47_13 hk
  · exact all_tail_layers check47_14 hk
  · exact all_tail_layers check47_15 hk
  · exact all_tail_layers check47_16 hk
  · exact all_tail_layers check47_17 hk
  · exact all_tail_layers check47_18 hk
  · exact all_tail_layers check47_19 hk
  · exact all_tail_layers check47_20 hk
  · exact all_tail_layers check47_21 hk
  · exact all_tail_layers check47_22 hk
  · exact all_tail_layers check47_23 hk
private theorem check47 : (layers 47 2 47 7).all check47P=true := by
  apply List.all_eq_true.mpr
  intro w hw
  obtain ⟨j,hj,hmem⟩ := List.mem_flatMap.mp hw
  by_cases h : j<4
  · exact List.all_eq_true.mp check47Early _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr h,hmem⟩)
  · exact List.all_eq_true.mp (table_finish check47Roots check47Tail (show 4≤ j by omega)
      (by have := List.mem_range.mp hj; omega)) _ hmem

private def check25P : List ℕ → Bool := fun w => !(w.getLastD 0 == 25)
private def check25Seeds : List (List ℕ) := [[1,2,4,8]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check25Roots : (levelWords 25 1 25 5 3).all (fun w => decide (w∈check25Seeds))=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check25Early : ((List.range 3).flatMap (levelWords 25 1 25 5)).all check25P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check25_0 : ((List.range 3).flatMap (descendants 25 1 25 5 [[1,2,4,8]])).all check25P=true := by decide +kernel

private theorem check25Tail : ∀ w∈check25Seeds, ∀ k≤2,
    (descendants 25 1 25 5 [w] k).all check25P=true := by
  intro w h k hk
  have hd : w=[1,2,4,8] := by simpa [check25Seeds] using h
  subst w
  exact all_tail_layers check25_0 hk
private theorem check25 : (layers 25 1 25 5).all check25P=true := by
  apply List.all_eq_true.mpr
  intro w hw
  obtain ⟨j,hj,hmem⟩ := List.mem_flatMap.mp hw
  by_cases h : j<3
  · exact List.all_eq_true.mp check25Early _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr h,hmem⟩)
  · exact List.all_eq_true.mp (table_finish check25Roots check25Tail (show 3≤ j by omega)
      (by have := List.mem_range.mp hj; omega)) _ hmem

private def check77P : List ℕ → Bool := fun w => !(w.getLastD 0 == 25 && pairSum w 30 && pairSum (w++[30]) 47)
private def check77Seeds : List (List ℕ) := [[1,2,3,4],[1,2,3,5],[1,2,3,6],[1,2,4,5],[1,2,4,6],[1,2,4,8]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check77Roots : (levelWords 25 2 25 6 3).all (fun w => decide (w∈check77Seeds))=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check77_0 : ((List.range 4).flatMap (descendants 25 2 25 6 [[1,2,3,4]])).all check77P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check77_1 : ((List.range 4).flatMap (descendants 25 2 25 6 [[1,2,3,5]])).all check77P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check77_2 : ((List.range 4).flatMap (descendants 25 2 25 6 [[1,2,3,6]])).all check77P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check77_3 : ((List.range 4).flatMap (descendants 25 2 25 6 [[1,2,4,5]])).all check77P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check77_4 : ((List.range 4).flatMap (descendants 25 2 25 6 [[1,2,4,6]])).all check77P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check77_5 : ((List.range 4).flatMap (descendants 25 2 25 6 [[1,2,4,8]])).all check77P=true := by decide +kernel

private theorem check77Tail : ∀ w∈check77Seeds, ∀ k≤3,
    (descendants 25 2 25 6 [w] k).all check77P=true := by
  intro w h k hk
  have hd : w=[1,2,3,4] ∨ w=[1,2,3,5] ∨ w=[1,2,3,6] ∨ w=[1,2,4,5] ∨ w=[1,2,4,6] ∨ w=[1,2,4,8] := by simpa [check77Seeds] using h
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact all_tail_layers check77_0 hk
  · exact all_tail_layers check77_1 hk
  · exact all_tail_layers check77_2 hk
  · exact all_tail_layers check77_3 hk
  · exact all_tail_layers check77_4 hk
  · exact all_tail_layers check77_5 hk
private theorem check77 : (levelWords 25 2 25 6 6).all check77P=true :=
  table_finish check77Roots check77Tail (by decide : 3≤6) le_rfl

private def checkSplit1P : List ℕ → Bool := fun w => !hasSplit w
private def checkSplit1Seeds : List (List ℕ) := [[1,2,3,4,8],[1,2,3,5,8],[1,2,3,5,10],[1,2,3,6,8],[1,2,3,6,9],[1,2,3,6,12],[1,2,4,5,8],[1,2,4,5,9],[1,2,4,5,10],[1,2,4,6,8],[1,2,4,6,10],[1,2,4,6,12],[1,2,4,8,9],[1,2,4,8,10],[1,2,4,8,12],[1,2,4,8,16]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit1Roots : (levelWords 46 1 0 6 4).all (fun w => decide (w∈checkSplit1Seeds))=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit1Early : ((List.range 4).flatMap (levelWords 46 1 0 6)).all checkSplit1P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit1_0 : ((List.range 3).flatMap (descendants 46 1 0 6 [[1,2,3,4,8]])).all checkSplit1P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit1_1 : ((List.range 3).flatMap (descendants 46 1 0 6 [[1,2,3,5,8]])).all checkSplit1P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit1_2 : ((List.range 3).flatMap (descendants 46 1 0 6 [[1,2,3,5,10]])).all checkSplit1P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit1_3 : ((List.range 3).flatMap (descendants 46 1 0 6 [[1,2,3,6,8]])).all checkSplit1P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit1_4 : ((List.range 3).flatMap (descendants 46 1 0 6 [[1,2,3,6,9]])).all checkSplit1P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit1_5 : ((List.range 3).flatMap (descendants 46 1 0 6 [[1,2,3,6,12]])).all checkSplit1P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit1_6 : ((List.range 3).flatMap (descendants 46 1 0 6 [[1,2,4,5,8]])).all checkSplit1P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit1_7 : ((List.range 3).flatMap (descendants 46 1 0 6 [[1,2,4,5,9]])).all checkSplit1P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit1_8 : ((List.range 3).flatMap (descendants 46 1 0 6 [[1,2,4,5,10]])).all checkSplit1P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit1_9 : ((List.range 3).flatMap (descendants 46 1 0 6 [[1,2,4,6,8]])).all checkSplit1P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit1_10 : ((List.range 3).flatMap (descendants 46 1 0 6 [[1,2,4,6,10]])).all checkSplit1P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit1_11 : ((List.range 3).flatMap (descendants 46 1 0 6 [[1,2,4,6,12]])).all checkSplit1P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit1_12 : ((List.range 3).flatMap (descendants 46 1 0 6 [[1,2,4,8,9]])).all checkSplit1P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit1_13 : ((List.range 3).flatMap (descendants 46 1 0 6 [[1,2,4,8,10]])).all checkSplit1P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit1_14 : ((List.range 3).flatMap (descendants 46 1 0 6 [[1,2,4,8,12]])).all checkSplit1P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit1_15 : ((List.range 3).flatMap (descendants 46 1 0 6 [[1,2,4,8,16]])).all checkSplit1P=true := by decide +kernel

private theorem checkSplit1Tail : ∀ w∈checkSplit1Seeds, ∀ k≤2,
    (descendants 46 1 0 6 [w] k).all checkSplit1P=true := by
  intro w h k hk
  have hd : w=[1,2,3,4,8] ∨ w=[1,2,3,5,8] ∨ w=[1,2,3,5,10] ∨ w=[1,2,3,6,8] ∨ w=[1,2,3,6,9] ∨ w=[1,2,3,6,12] ∨ w=[1,2,4,5,8] ∨ w=[1,2,4,5,9] ∨ w=[1,2,4,5,10] ∨ w=[1,2,4,6,8] ∨ w=[1,2,4,6,10] ∨ w=[1,2,4,6,12] ∨ w=[1,2,4,8,9] ∨ w=[1,2,4,8,10] ∨ w=[1,2,4,8,12] ∨ w=[1,2,4,8,16] := by simpa [checkSplit1Seeds] using h
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact all_tail_layers checkSplit1_0 hk
  · exact all_tail_layers checkSplit1_1 hk
  · exact all_tail_layers checkSplit1_2 hk
  · exact all_tail_layers checkSplit1_3 hk
  · exact all_tail_layers checkSplit1_4 hk
  · exact all_tail_layers checkSplit1_5 hk
  · exact all_tail_layers checkSplit1_6 hk
  · exact all_tail_layers checkSplit1_7 hk
  · exact all_tail_layers checkSplit1_8 hk
  · exact all_tail_layers checkSplit1_9 hk
  · exact all_tail_layers checkSplit1_10 hk
  · exact all_tail_layers checkSplit1_11 hk
  · exact all_tail_layers checkSplit1_12 hk
  · exact all_tail_layers checkSplit1_13 hk
  · exact all_tail_layers checkSplit1_14 hk
  · exact all_tail_layers checkSplit1_15 hk
private theorem checkSplit1 : (layers 46 1 0 6).all checkSplit1P=true := by
  apply List.all_eq_true.mpr
  intro w hw
  obtain ⟨j,hj,hmem⟩ := List.mem_flatMap.mp hw
  by_cases h : j<4
  · exact List.all_eq_true.mp checkSplit1Early _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr h,hmem⟩)
  · exact List.all_eq_true.mp (table_finish checkSplit1Roots checkSplit1Tail (show 4≤ j by omega)
      (by have := List.mem_range.mp hj; omega)) _ hmem

private def checkSplit51P : List ℕ → Bool := fun w => !(w.getLastD 0 == 51 && hasSplit w)
private def checkSplit51Seeds : List (List ℕ) := [[1,2,3,4,7],[1,2,3,4,8],[1,2,3,5,7],[1,2,3,5,8],[1,2,3,5,10],[1,2,3,6,7],[1,2,3,6,8],[1,2,3,6,9],[1,2,3,6,12],[1,2,4,5,7],[1,2,4,5,8],[1,2,4,5,9],[1,2,4,5,10],[1,2,4,6,7],[1,2,4,6,8],[1,2,4,6,10],[1,2,4,6,12],[1,2,4,8,9],[1,2,4,8,10],[1,2,4,8,12],[1,2,4,8,16]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit51Roots : (levelWords 51 2 51 7 4).all (fun w => decide (w∈checkSplit51Seeds))=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit51Early : ((List.range 4).flatMap (levelWords 51 2 51 7)).all checkSplit51P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit51_0 : ((List.range 4).flatMap (descendants 51 2 51 7 [[1,2,3,4,7]])).all checkSplit51P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit51_1 : ((List.range 4).flatMap (descendants 51 2 51 7 [[1,2,3,4,8]])).all checkSplit51P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit51_2 : ((List.range 4).flatMap (descendants 51 2 51 7 [[1,2,3,5,7]])).all checkSplit51P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit51_3 : ((List.range 4).flatMap (descendants 51 2 51 7 [[1,2,3,5,8]])).all checkSplit51P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit51_4 : ((List.range 4).flatMap (descendants 51 2 51 7 [[1,2,3,5,10]])).all checkSplit51P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit51_5 : ((List.range 4).flatMap (descendants 51 2 51 7 [[1,2,3,6,7]])).all checkSplit51P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit51_6 : ((List.range 4).flatMap (descendants 51 2 51 7 [[1,2,3,6,8]])).all checkSplit51P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit51_7 : ((List.range 4).flatMap (descendants 51 2 51 7 [[1,2,3,6,9]])).all checkSplit51P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit51_8 : ((List.range 4).flatMap (descendants 51 2 51 7 [[1,2,3,6,12]])).all checkSplit51P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit51_9 : ((List.range 4).flatMap (descendants 51 2 51 7 [[1,2,4,5,7]])).all checkSplit51P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit51_10 : ((List.range 4).flatMap (descendants 51 2 51 7 [[1,2,4,5,8]])).all checkSplit51P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit51_11 : ((List.range 4).flatMap (descendants 51 2 51 7 [[1,2,4,5,9]])).all checkSplit51P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit51_12 : ((List.range 4).flatMap (descendants 51 2 51 7 [[1,2,4,5,10]])).all checkSplit51P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit51_13 : ((List.range 4).flatMap (descendants 51 2 51 7 [[1,2,4,6,7]])).all checkSplit51P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit51_14 : ((List.range 4).flatMap (descendants 51 2 51 7 [[1,2,4,6,8]])).all checkSplit51P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit51_15 : ((List.range 4).flatMap (descendants 51 2 51 7 [[1,2,4,6,10]])).all checkSplit51P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit51_16 : ((List.range 4).flatMap (descendants 51 2 51 7 [[1,2,4,6,12]])).all checkSplit51P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit51_17 : ((List.range 4).flatMap (descendants 51 2 51 7 [[1,2,4,8,9]])).all checkSplit51P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit51_18 : ((List.range 4).flatMap (descendants 51 2 51 7 [[1,2,4,8,10]])).all checkSplit51P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit51_19 : ((List.range 4).flatMap (descendants 51 2 51 7 [[1,2,4,8,12]])).all checkSplit51P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit51_20 : ((List.range 4).flatMap (descendants 51 2 51 7 [[1,2,4,8,16]])).all checkSplit51P=true := by decide +kernel

private theorem checkSplit51Tail : ∀ w∈checkSplit51Seeds, ∀ k≤3,
    (descendants 51 2 51 7 [w] k).all checkSplit51P=true := by
  intro w h k hk
  have hd : w=[1,2,3,4,7] ∨ w=[1,2,3,4,8] ∨ w=[1,2,3,5,7] ∨ w=[1,2,3,5,8] ∨ w=[1,2,3,5,10] ∨ w=[1,2,3,6,7] ∨ w=[1,2,3,6,8] ∨ w=[1,2,3,6,9] ∨ w=[1,2,3,6,12] ∨ w=[1,2,4,5,7] ∨ w=[1,2,4,5,8] ∨ w=[1,2,4,5,9] ∨ w=[1,2,4,5,10] ∨ w=[1,2,4,6,7] ∨ w=[1,2,4,6,8] ∨ w=[1,2,4,6,10] ∨ w=[1,2,4,6,12] ∨ w=[1,2,4,8,9] ∨ w=[1,2,4,8,10] ∨ w=[1,2,4,8,12] ∨ w=[1,2,4,8,16] := by simpa [checkSplit51Seeds] using h
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact all_tail_layers checkSplit51_0 hk
  · exact all_tail_layers checkSplit51_1 hk
  · exact all_tail_layers checkSplit51_2 hk
  · exact all_tail_layers checkSplit51_3 hk
  · exact all_tail_layers checkSplit51_4 hk
  · exact all_tail_layers checkSplit51_5 hk
  · exact all_tail_layers checkSplit51_6 hk
  · exact all_tail_layers checkSplit51_7 hk
  · exact all_tail_layers checkSplit51_8 hk
  · exact all_tail_layers checkSplit51_9 hk
  · exact all_tail_layers checkSplit51_10 hk
  · exact all_tail_layers checkSplit51_11 hk
  · exact all_tail_layers checkSplit51_12 hk
  · exact all_tail_layers checkSplit51_13 hk
  · exact all_tail_layers checkSplit51_14 hk
  · exact all_tail_layers checkSplit51_15 hk
  · exact all_tail_layers checkSplit51_16 hk
  · exact all_tail_layers checkSplit51_17 hk
  · exact all_tail_layers checkSplit51_18 hk
  · exact all_tail_layers checkSplit51_19 hk
  · exact all_tail_layers checkSplit51_20 hk
private theorem checkSplit51 : (layers 51 2 51 7).all checkSplit51P=true := by
  apply List.all_eq_true.mpr
  intro w hw
  obtain ⟨j,hj,hmem⟩ := List.mem_flatMap.mp hw
  by_cases h : j<4
  · exact List.all_eq_true.mp checkSplit51Early _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr h,hmem⟩)
  · exact List.all_eq_true.mp (table_finish checkSplit51Roots checkSplit51Tail (show 4≤ j by omega)
      (by have := List.mem_range.mp hj; omega)) _ hmem

private def checkSplit50P : List ℕ → Bool := fun w => !(w.getLastD 0 == 50 && hasSplit w) || (w.dropLast.getLastD 0 == 25)
private def checkSplit50Seeds : List (List ℕ) := [[1,2,3,4,7,14],[1,2,3,4,8,16],[1,2,3,5,7,14],[1,2,3,5,8,13],[1,2,3,5,8,16],[1,2,3,5,10,13],[1,2,3,5,10,15],[1,2,3,5,10,20],[1,2,3,6,7,13],[1,2,3,6,7,14],[1,2,3,6,8,14],[1,2,3,6,8,16],[1,2,3,6,9,15],[1,2,3,6,9,18],[1,2,3,6,12,13],[1,2,3,6,12,14],[1,2,3,6,12,15],[1,2,3,6,12,18],[1,2,3,6,12,24],[1,2,4,5,7,14],[1,2,4,5,8,13],[1,2,4,5,8,16],[1,2,4,5,9,13],[1,2,4,5,9,14],[1,2,4,5,9,18],[1,2,4,5,10,14],[1,2,4,5,10,15],[1,2,4,5,10,20],[1,2,4,6,7,13],[1,2,4,6,7,14],[1,2,4,6,8,14],[1,2,4,6,8,16],[1,2,4,6,10,14],[1,2,4,6,10,16],[1,2,4,6,10,20],[1,2,4,6,12,13],[1,2,4,6,12,14],[1,2,4,6,12,16],[1,2,4,6,12,18],[1,2,4,6,12,24],[1,2,4,8,9,13],[1,2,4,8,9,16],[1,2,4,8,9,17],[1,2,4,8,9,18],[1,2,4,8,10,14],[1,2,4,8,10,16],[1,2,4,8,10,18],[1,2,4,8,10,20],[1,2,4,8,12,13],[1,2,4,8,12,14],[1,2,4,8,12,16],[1,2,4,8,12,20],[1,2,4,8,12,24],[1,2,4,8,16,17],[1,2,4,8,16,18],[1,2,4,8,16,20],[1,2,4,8,16,24],[1,2,4,8,16,32]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50Roots : (levelWords 50 2 50 7 5).all (fun w => decide (w∈checkSplit50Seeds))=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50Early : ((List.range 5).flatMap (levelWords 50 2 50 7)).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_0 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,3,4,7,14]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_1 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,3,4,8,16]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_2 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,3,5,7,14]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_3 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,3,5,8,13]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_4 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,3,5,8,16]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_5 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,3,5,10,13]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_6 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,3,5,10,15]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_7 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,3,5,10,20]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_8 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,3,6,7,13]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_9 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,3,6,7,14]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_10 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,3,6,8,14]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_11 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,3,6,8,16]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_12 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,3,6,9,15]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_13 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,3,6,9,18]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_14 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,3,6,12,13]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_15 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,3,6,12,14]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_16 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,3,6,12,15]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_17 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,3,6,12,18]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_18 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,3,6,12,24]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_19 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,5,7,14]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_20 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,5,8,13]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_21 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,5,8,16]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_22 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,5,9,13]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_23 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,5,9,14]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_24 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,5,9,18]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_25 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,5,10,14]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_26 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,5,10,15]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_27 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,5,10,20]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_28 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,6,7,13]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_29 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,6,7,14]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_30 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,6,8,14]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_31 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,6,8,16]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_32 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,6,10,14]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_33 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,6,10,16]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_34 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,6,10,20]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_35 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,6,12,13]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_36 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,6,12,14]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_37 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,6,12,16]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_38 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,6,12,18]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_39 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,6,12,24]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_40 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,8,9,13]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_41 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,8,9,16]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_42 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,8,9,17]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_43 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,8,9,18]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_44 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,8,10,14]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_45 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,8,10,16]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_46 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,8,10,18]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_47 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,8,10,20]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_48 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,8,12,13]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_49 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,8,12,14]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_50 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,8,12,16]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_51 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,8,12,20]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_52 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,8,12,24]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_53 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,8,16,17]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_54 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,8,16,18]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_55 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,8,16,20]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_56 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,8,16,24]])).all checkSplit50P=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkSplit50_57 : ((List.range 3).flatMap (descendants 50 2 50 7 [[1,2,4,8,16,32]])).all checkSplit50P=true := by decide +kernel

private theorem checkSplit50Tail : ∀ w∈checkSplit50Seeds, ∀ k≤2,
    (descendants 50 2 50 7 [w] k).all checkSplit50P=true := by
  intro w h k hk
  have hd : w=[1,2,3,4,7,14] ∨ w=[1,2,3,4,8,16] ∨ w=[1,2,3,5,7,14] ∨ w=[1,2,3,5,8,13] ∨ w=[1,2,3,5,8,16] ∨ w=[1,2,3,5,10,13] ∨ w=[1,2,3,5,10,15] ∨ w=[1,2,3,5,10,20] ∨ w=[1,2,3,6,7,13] ∨ w=[1,2,3,6,7,14] ∨ w=[1,2,3,6,8,14] ∨ w=[1,2,3,6,8,16] ∨ w=[1,2,3,6,9,15] ∨ w=[1,2,3,6,9,18] ∨ w=[1,2,3,6,12,13] ∨ w=[1,2,3,6,12,14] ∨ w=[1,2,3,6,12,15] ∨ w=[1,2,3,6,12,18] ∨ w=[1,2,3,6,12,24] ∨ w=[1,2,4,5,7,14] ∨ w=[1,2,4,5,8,13] ∨ w=[1,2,4,5,8,16] ∨ w=[1,2,4,5,9,13] ∨ w=[1,2,4,5,9,14] ∨ w=[1,2,4,5,9,18] ∨ w=[1,2,4,5,10,14] ∨ w=[1,2,4,5,10,15] ∨ w=[1,2,4,5,10,20] ∨ w=[1,2,4,6,7,13] ∨ w=[1,2,4,6,7,14] ∨ w=[1,2,4,6,8,14] ∨ w=[1,2,4,6,8,16] ∨ w=[1,2,4,6,10,14] ∨ w=[1,2,4,6,10,16] ∨ w=[1,2,4,6,10,20] ∨ w=[1,2,4,6,12,13] ∨ w=[1,2,4,6,12,14] ∨ w=[1,2,4,6,12,16] ∨ w=[1,2,4,6,12,18] ∨ w=[1,2,4,6,12,24] ∨ w=[1,2,4,8,9,13] ∨ w=[1,2,4,8,9,16] ∨ w=[1,2,4,8,9,17] ∨ w=[1,2,4,8,9,18] ∨ w=[1,2,4,8,10,14] ∨ w=[1,2,4,8,10,16] ∨ w=[1,2,4,8,10,18] ∨ w=[1,2,4,8,10,20] ∨ w=[1,2,4,8,12,13] ∨ w=[1,2,4,8,12,14] ∨ w=[1,2,4,8,12,16] ∨ w=[1,2,4,8,12,20] ∨ w=[1,2,4,8,12,24] ∨ w=[1,2,4,8,16,17] ∨ w=[1,2,4,8,16,18] ∨ w=[1,2,4,8,16,20] ∨ w=[1,2,4,8,16,24] ∨ w=[1,2,4,8,16,32] := by simpa [checkSplit50Seeds] using h
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact all_tail_layers checkSplit50_0 hk
  · exact all_tail_layers checkSplit50_1 hk
  · exact all_tail_layers checkSplit50_2 hk
  · exact all_tail_layers checkSplit50_3 hk
  · exact all_tail_layers checkSplit50_4 hk
  · exact all_tail_layers checkSplit50_5 hk
  · exact all_tail_layers checkSplit50_6 hk
  · exact all_tail_layers checkSplit50_7 hk
  · exact all_tail_layers checkSplit50_8 hk
  · exact all_tail_layers checkSplit50_9 hk
  · exact all_tail_layers checkSplit50_10 hk
  · exact all_tail_layers checkSplit50_11 hk
  · exact all_tail_layers checkSplit50_12 hk
  · exact all_tail_layers checkSplit50_13 hk
  · exact all_tail_layers checkSplit50_14 hk
  · exact all_tail_layers checkSplit50_15 hk
  · exact all_tail_layers checkSplit50_16 hk
  · exact all_tail_layers checkSplit50_17 hk
  · exact all_tail_layers checkSplit50_18 hk
  · exact all_tail_layers checkSplit50_19 hk
  · exact all_tail_layers checkSplit50_20 hk
  · exact all_tail_layers checkSplit50_21 hk
  · exact all_tail_layers checkSplit50_22 hk
  · exact all_tail_layers checkSplit50_23 hk
  · exact all_tail_layers checkSplit50_24 hk
  · exact all_tail_layers checkSplit50_25 hk
  · exact all_tail_layers checkSplit50_26 hk
  · exact all_tail_layers checkSplit50_27 hk
  · exact all_tail_layers checkSplit50_28 hk
  · exact all_tail_layers checkSplit50_29 hk
  · exact all_tail_layers checkSplit50_30 hk
  · exact all_tail_layers checkSplit50_31 hk
  · exact all_tail_layers checkSplit50_32 hk
  · exact all_tail_layers checkSplit50_33 hk
  · exact all_tail_layers checkSplit50_34 hk
  · exact all_tail_layers checkSplit50_35 hk
  · exact all_tail_layers checkSplit50_36 hk
  · exact all_tail_layers checkSplit50_37 hk
  · exact all_tail_layers checkSplit50_38 hk
  · exact all_tail_layers checkSplit50_39 hk
  · exact all_tail_layers checkSplit50_40 hk
  · exact all_tail_layers checkSplit50_41 hk
  · exact all_tail_layers checkSplit50_42 hk
  · exact all_tail_layers checkSplit50_43 hk
  · exact all_tail_layers checkSplit50_44 hk
  · exact all_tail_layers checkSplit50_45 hk
  · exact all_tail_layers checkSplit50_46 hk
  · exact all_tail_layers checkSplit50_47 hk
  · exact all_tail_layers checkSplit50_48 hk
  · exact all_tail_layers checkSplit50_49 hk
  · exact all_tail_layers checkSplit50_50 hk
  · exact all_tail_layers checkSplit50_51 hk
  · exact all_tail_layers checkSplit50_52 hk
  · exact all_tail_layers checkSplit50_53 hk
  · exact all_tail_layers checkSplit50_54 hk
  · exact all_tail_layers checkSplit50_55 hk
  · exact all_tail_layers checkSplit50_56 hk
  · exact all_tail_layers checkSplit50_57 hk
private theorem checkSplit50 : (layers 50 2 50 7).all checkSplit50P=true := by
  apply List.all_eq_true.mpr
  intro w hw
  obtain ⟨j,hj,hmem⟩ := List.mem_flatMap.mp hw
  by_cases h : j<5
  · exact List.all_eq_true.mp checkSplit50Early _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr h,hmem⟩)
  · exact List.all_eq_true.mp (table_finish checkSplit50Roots checkSplit50Tail (show 5≤ j by omega)
      (by have := List.mem_range.mp hj; omega)) _ hmem


theorem cost47 {a : ℕ → ℕ} {r : ℕ} (hc : Chain a r) (he : a r = 47) : 8 ≤ r := by
  by_contra! hh
  have hl : lvl (a r) = 5 := by rw [he]; decide +kernel
  have hm := layers_complete hc (by omega : a r ≤ 47)
    (show small a r≤2 by unfold small; omega) (show r≤7 by omega) (show 47≤ a r by omega)
  have hb := List.all_eq_true.mp check47 _ hm
  unfold check47P at hb
  rw [word_last,he] at hb
  simp at hb

theorem obstruction77 {a : ℕ → ℕ} (hc : Chain a 8) (he : a 8 = 47)
    (h25 : ∃ i≤8, a i=25) : ¬ ∃ j≤8, ∃ k≤8, a j+a k=77 := by
  rintro ⟨j,hj,k,hk,h77⟩
  obtain ⟨i,hi,he25⟩ := h25
  have h₆ : 6≤ i := by
    by_contra! hi'
    have hl : lvl (a i)=4 := by rw [he25]; decide +kernel
    have hm := layers_complete (hc.initialSubchain hi) (show a i≤25 by omega)
      (show small a i≤1 by unfold small; omega) (show i≤5 by omega) (show 25≤ a i by omega)
    have hb := List.all_eq_true.mp check25 _ hm
    unfold check25P at hb
    rw [word_last,he25] at hb
    simp at hb
  have hleJ := hc.le hj (le_rfl : 8≤8)
  have hleK := hc.le hk (le_rfl : 8≤8)
  have hJ : i< j := by
    by_contra! hh
    have := hc.le hh hi
    omega
  have hK : i< k := by
    by_contra! hh
    have := hc.le hh hi
    omega
  have hne : j≠k := by
    intro he'
    rw [he'] at h77
    omega
  have hI : i=6 := by omega
  have h6 : a 6=25 := by simpa [hI] using he25
  have h7 : a 7=30 := by
    have hcases : (j=7 ∧ k=8) ∨ (j=8 ∧ k=7) := by omega
    rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have hm := exact_target (hc.initialSubchain (by decide : 6≤8)) (show a 6≤25 by omega)
    (show small a 6≤2 by rw [small,h6]; decide +kernel)
    (show 6≤6 by omega) (show 25≤ a 6 by omega)
  obtain ⟨p,hp,q,hq,hstep⟩ := hc.step 7 (by decide) (by decide)
  have hp30 := pairSum_true (show p≤6 by omega) (show q≤6 by omega) (hstep.symm.trans h7)
  obtain ⟨p,hp,q,hq,hstep⟩ := hc.step 8 (by decide) (by decide)
  have hp47 := pairSum_true (show p≤7 by omega) (show q≤7 by omega) (hstep.symm.trans he)
  have hw : word a 7=word a 6++[30] := by simpa [h7] using word_succ a 6
  rw [hw] at hp47
  have hh := List.all_eq_true.mp check77 _ hm
  unfold check77P at hh
  rw [word_last,h6,hp30,hp47] at hh
  simp at hh

theorem split_low_cost {a : ℕ → ℕ} {r : ℕ} (hc : Chain a r)
    (he : a r ≤ 46) (h : ∃ i≤ r, ∃ j≤ r, ∃ e : ℕ, a i + 2^e * a j = 47) :
    2 ≤ small a r := by
  by_contra! hh
  have hl : lvl (a r) ≤ 5 := (Nat.log_mono_right he).trans (by decide +kernel)
  obtain ⟨i,hi,j,hj,e,hes⟩ := h
  have hm := layers_complete hc he (show small a r≤1 by omega)
    (show r≤6 by unfold small at hh; omega) (Nat.zero_le (a r))
  have hb := List.all_eq_true.mp checkSplit1 _ hm
  simp [checkSplit1P,hasSplit_true hc hi hj hes] at hb

theorem split_no51 {a : ℕ → ℕ} {r : ℕ} (hc : Chain a r)
    (he : a r = 51) (hs : small a r ≤ 2)
    (h : ∃ i≤ r, ∃ j≤ r, ∃ e : ℕ, a i + 2^e * a j = 47) : False := by
  have hl : lvl (a r) = 5 := by rw [he]; decide +kernel
  have hp := hc.lvl_le_index le_rfl
  have hr : r ≤ 7 := by unfold small at hs; omega
  have hm := layers_complete hc (show a r≤51 by omega) hs hr (show 51≤ a r by omega)
  obtain ⟨i,hi,j,hj,e,hes⟩ := h
  have hh := hasSplit_true hc hi hj hes
  have hh' := List.all_eq_true.mp checkSplit51 _ hm
  unfold checkSplit51P at hh'
  rw [word_last,he,hh] at hh'
  simp at hh'

theorem split_prev50 {a : ℕ → ℕ} {r : ℕ} (hc : Chain a r)
    (he : a r = 50) (hs : small a r ≤ 2)
    (h : ∃ i≤ r, ∃ j≤ r, ∃ e : ℕ, a i + 2^e * a j = 47) :
    a (r-1)=25 := by
  have hl : lvl (a r) = 5 := by rw [he]; decide +kernel
  have hp := hc.lvl_le_index le_rfl
  have hr : r ≤ 7 := by unfold small at hs; omega
  have hpos : 0 < r := by omega
  have hm := layers_complete hc (show a r≤50 by omega) hs hr (show 50≤ a r by omega)
  obtain ⟨i,hi,j,hj,e,hes⟩ := h
  have hh := hasSplit_true hc hi hj hes
  have hh' := List.all_eq_true.mp checkSplit50 _ hm
  unfold checkSplit50P at hh'
  rw [word_last,he,hh,word_penult a hpos] at hh'
  simpa using hh'

end A261
end

-- A261Odd
section
namespace A261

private theorem odd_wt_rec (x : ℕ) : wt x = wt (x/2)+x%2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · have he : x = 2*(x/2) := by omega
    unfold wt
    conv_lhs => rw [he]
    simp [h]
  · have he : x = 2*(x/2)+1 := by omega
    unfold wt
    conv_lhs => rw [he]
    simp only [Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map, h]

private theorem odd_wt_succ (a : ℕ) : wt (a+1) ≤ wt a + 1 := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    have h₁ := odd_wt_rec a
    have h₂ := odd_wt_rec (a+1)
    rcases Nat.mod_two_eq_zero_or_one a with ha|ha
    · have he : (a+1)/2 = a/2 := by omega
      rw [he] at h₂
      omega
    · have he : (a+1)/2 = a/2+1 := by omega
      rw [he] at h₂
      have h₃ := ih (a/2) (by omega)
      omega

private theorem odd_wt_add (a b : ℕ) : wt (a+b) ≤ wt a+wt b := by
  have aux : ∀ m a b : ℕ, a+b=m → wt (a+b) ≤ wt a+wt b := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro a b he
      by_cases hm : m=0
      · have ha : a=0 := by omega
        have hb : b=0 := by omega
        simp [ha,hb,wt]
      · have hl : a/2+b/2< m := by omega
        have h := ih (a/2+b/2) hl (a/2) (b/2) rfl
        have ha := odd_wt_rec a
        have hb := odd_wt_rec b
        have hc := odd_wt_rec (a+b)
        by_cases hh : a%2=1 ∧ b%2=1
        · have hd : (a+b)/2=a/2+b/2+1 := by omega
          rw [hd] at hc
          have hf := odd_wt_succ (a/2+b/2)
          omega
        · have hd : (a+b)/2=a/2+b/2 := by omega
          rw [hd] at hc
          omega
  exact aux (a+b) a b rfl

private theorem odd_wt_add_cross (l a b : ℕ) (ha : a<2^l) (hb : b<2^l)
    (hs : 2^l ≤ a+b) : wt (a+b)+1 ≤ wt a+wt b := by
  induction l generalizing a b with
  | zero => simp only [pow_zero] at ha hb hs; omega
  | succ l ih =>
    simp only [pow_succ] at ha hb hs
    have h₁ := odd_wt_rec a
    have h₂ := odd_wt_rec b
    have h₃ := odd_wt_rec (a+b)
    by_cases h : a%2=1 ∧ b%2=1
    · have he : (a+b)/2=a/2+b/2+1 := by omega
      rw [he] at h₃
      have h₄ := odd_wt_add (a/2) (b/2)
      have h₅ := odd_wt_succ (a/2+b/2)
      omega
    · have he : (a+b)/2=a/2+b/2 := by omega
      rw [he] at h₃
      have h₄ := ih (a/2) (b/2) (by omega) (by omega) (by omega)
      omega

private theorem odd_wt_lead (l a : ℕ) (ha : a < 2^l) :
    wt (2^l+a) = wt a+1 := by
  induction l generalizing a with
  | zero =>
    have : a=0 := by simpa only [pow_zero, Nat.lt_one_iff] using ha
    simp [this,wt]
  | succ l ih =>
    simp only [pow_succ] at ha ⊢
    have h₁ := odd_wt_rec a
    have h₂ := odd_wt_rec (2^l*2+a)
    have h₃ : (2^l*2+a)/2=2^l+a/2 := by omega
    rw [h₃] at h₂
    have h₄ := ih (a/2) (by omega)
    omega

private theorem odd_wt_eqlevel {a b l : ℕ}
    (a₀ : 2^l≤ a) (a₁ : a<2^(l+1)) (b₀ : 2^l≤ b) (b₁ : b<2^(l+1)) :
    wt (a+b)+1 ≤ wt a+wt b := by
  let A := a-2^l
  let B := b-2^l
  have ha : a=2^l+A := by dsimp [A]; omega
  have hb : b=2^l+B := by dsimp [B]; omega
  simp only [pow_succ] at a₁ b₁
  have hA : A<2^l := by omega
  have hB : B<2^l := by omega
  have hAB : A+B<2^(l+1) := by rw [pow_succ]; omega
  have h₁ := odd_wt_lead l A hA
  have h₂ := odd_wt_lead l B hB
  have h₃ := odd_wt_lead (l+1) (A+B) hAB
  have h₄ := odd_wt_add A B
  have h₅ : a+b=2^(l+1)+(A+B) := by rw [pow_succ]; omega
  rw [← ha] at h₁
  rw [← hb] at h₂
  rw [← h₅] at h₃
  omega

private theorem odd_wt_cross_two {a b l : ℕ}
    (ha : 2^l≤ a) (ha' : a<2^(l+1)) (hb : b<2^l)
    (hs : 2^(l+1)≤ a+b) :
    wt (a+b)+2 ≤ wt a+wt b := by
  let A := a-2^l
  have he : a=2^l+A := by dsimp [A]; omega
  simp only [pow_succ] at ha' hs
  have hA : A<2^l := by omega
  have hAB : 2^l≤ A+b := by omega
  have hAB' : A+b<2^(l+1) := by rw [pow_succ]; omega
  let C := A+b-2^l
  have hc : A+b=2^l+C := by dsimp [C]; omega
  have hC : C<2^l := by rw [pow_succ] at hAB'; omega
  have hs' : a+b=2^(l+1)+C := by rw [pow_succ]; omega
  have h₁ := odd_wt_lead l A hA
  have h₂ := odd_wt_lead l C hC
  have h₃ := odd_wt_lead (l+1) C (by rw [pow_succ]; omega)
  have h₄ := odd_wt_add_cross l A b hA hb hAB
  rw [← he] at h₁
  rw [← hc] at h₂
  rw [← hs'] at h₃
  omega

private theorem odd_wt_double (a : ℕ) : wt (2*a)=wt a := by simp [wt]

private theorem odd_wt_shift (a u : ℕ) : wt (a*2^u)=wt a := by
  rw [mul_comm]
  simp [wt]

private theorem odd_pow_top {a k : ℕ} (ha : 0< a) (hl : lvl a=k) :
    2^k≤ a ∧ a<2^(k+1) := by
  subst k
  exact ⟨lvl_lower ha,lvl_upper a⟩

private theorem odd_lvl_lab {a : ℕ} (ha : 0< a) (hw : wt a≤2) :
    2*a≤3*2^lvl a := by
  let k := lvl a
  let A := a-2^k
  have h₀ := lvl_lower ha
  have h₁ := lvl_upper a
  have he : a=2^k+A := by dsimp [A,k]; omega
  have hA : A<2^k := by
    change a<2^(k+1) at h₁
    rw [pow_succ] at h₁
    omega
  have hm := odd_wt_lead k A hA
  rw [← he] at hm
  have hpow : A=0 ∨ ∃ j, A=2^j := by
    have hl : A.bitIndices.length≤1 := by change wt A≤1; omega
    cases hh : A.bitIndices with
    | nil =>
      left
      simpa [hh] using (Nat.sum_map_two_pow_bitIndices A).symm
    | cons j L =>
      have hL : L=[] := by
        rw [hh, List.length_cons] at hl
        exact List.eq_nil_of_length_eq_zero (by omega)
      right
      exact ⟨j,by simpa [hh,hL] using (Nat.sum_map_two_pow_bitIndices A).symm⟩
  change 2*a≤3*2^k
  rcases hpow with h|⟨j,h⟩
  · omega
  · have hj : j< k := by
      rw [h] at hA
      by_contra! hf
      exact (not_le_of_gt hA) (Nat.pow_le_pow_right (by decide) hf)
    have hf : 2^(j+1)≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hf
    omega


private theorem odd_zero_small {a : ℕ → ℕ} {r i : ℕ} (h : Chain a r)
    (hi : i≤ r) (hs : small a i=0) : a i=2^i := by
  have h₁ := h.lvl_le_index hi
  have h₂ : lvl (a i)=i := by unfold small at hs; omega
  have h₃ := lvl_lower (h.pos hi)
  rw [h₂] at h₃
  have h₄ := h.exp_bound (show 0≤ i by omega) hi
  simp [h.one] at h₄
  omega

theorem Chain.one_small_wt {a : ℕ → ℕ} {r i : ℕ} (h : Chain a r)
    (hi : i≤ r) (hs : small a i≤1) : wt (a i)≤2 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases h0 : i=0
    · subst i
      simp [h.one,wt]
    obtain ⟨j,hj,k,hk,he⟩ := h.step i (by omega) hi
    wlog hjk : j≤ k generalizing j k
    · exact this k hk j hj (by rw [he,add_comm]) (by omega)
    have hjS := h.small_mono hj.le hi
    have hkS := h.small_mono hk.le hi
    have hjw := ih j hj (hj.le.trans hi) (by omega)
    have hkw := ih k hk (hk.le.trans hi) (by omega)
    have hs' := h.small_step (i:=i-1) (by omega)
    rw [show i-1+1=i by omega] at hs'
    rcases hs' with ⟨hlev,hsmall⟩|⟨hlev,hsmall⟩
    · have hjz : small a j=0 := by
        have := h.small_mono (show j≤ i-1 by omega) (show i-1≤ r by omega)
        omega
      have hkz : small a k=0 := by
        have := h.small_mono (show k≤ i-1 by omega) (show i-1≤ r by omega)
        omega
      have hjp := odd_zero_small h (hj.le.trans hi) hjz
      have hkp := odd_zero_small h (hk.le.trans hi) hkz
      have hh := odd_wt_add (a j) (a k)
      rw [hjp,hkp] at hh
      simpa [he,hjp,hkp,wt] using hh
    · have hkl := h.lvl_mono (show k≤ i-1 by omega) (show i-1≤ r by omega)
      have hjl := h.lvl_mono hjk (show k≤ r by omega)
      let l := lvl (a (i-1))
      have hcross : 2^(l+1)≤ a j+a k := by
        have hh := lvl_lower (h.pos hi)
        rw [hlev,he] at hh
        exact hh
      have hkL : lvl (a k)=l := by
        change lvl (a k)≤ l at hkl
        by_contra! hne
        have hh : lvl (a k)< l := by omega
        have hlk : a k<2^l := Nat.lt_pow_of_log_lt Nat.one_lt_two hh
        have hlj := h.le hjk (show k≤ r by omega)
        rw [pow_succ] at hcross
        omega
      rcases eq_or_lt_of_le hjk with rfl|hjk
      · rw [he,← two_mul,odd_wt_double]
        exact hkw
      · by_cases hje : lvl (a j)=l
        · have hjs : small a j=0 := by
            have J := h.lvl_le_index (show j≤ r by omega)
            have K := h.lvl_le_index (show k≤ r by omega)
            have HJ : lvl (a j)=lvl (a k) := hje.trans hkL.symm
            unfold small at hs hjS hkS ⊢
            omega
          have hjp := odd_zero_small h (show j≤ r by omega) hjs
          have hjw' : wt (a j)=1 := by simp [hjp,wt]
          obtain ⟨ja,jb⟩ := odd_pow_top (h.pos (show j≤ r by omega)) hje
          obtain ⟨ka,kb⟩ := odd_pow_top (h.pos (show k≤ r by omega)) hkL
          have hh := odd_wt_eqlevel ja jb ka kb
          rw [← he,hjw'] at hh
          omega
        · have hjs : lvl (a j)< l := by omega
          have hjb : a j<2^l := Nat.lt_pow_of_log_lt Nat.one_lt_two hjs
          obtain ⟨ka,kb⟩ := odd_pow_top (h.pos (show k≤ r by omega)) hkL
          have hh := odd_wt_cross_two ka kb hjb (by simpa [add_comm] using hcross)
          rw [show a k+a j=a i by omega] at hh
          omega


theorem core_length {a : ℕ → ℕ} {r u : ℕ} (hc : Chain a r)
    (hx : a r = 179*2^u) : u+10≤ r := by
  by_contra! hr
  obtain ⟨v,hv,s,hs,hrs,hF,hs0,hND⟩ :=
    hc.last_non_double hx (by decide) (by decide)
  have hlevF : lvl (a s)=7+v := by rw [hF,lvl_mul_pow (by decide)]; rfl
  have hwF : wt (a s)=5 := by
    rw [hF,odd_wt_shift]
    decide
  have hsmall : small a s≤2 := by unfold small; omega
  have hsmall' : small a s=2 := by
    by_contra! he
    have := hc.one_small_wt hs (by omega)
    omega
  have exd : ∃ j : ℕ, small a j=2 := ⟨s,hsmall'⟩
  let d := Nat.find exd
  have hd_s : d≤ s := Nat.find_min' exd hsmall'
  have hd_eq : small a d=2 := Nat.find_spec exd
  have hBefore (j : ℕ) (hj : j< d) : small a j≤1 := by
    have hh := hc.small_mono (show j≤ d by omega) (hd_s.trans hs)
    have hn : small a j≠2 := fun h => (Nat.find_min' exd h).not_gt hj
    omega
  have hwBefore (j : ℕ) (hj : j< d) : wt (a j)≤2 :=
    hc.one_small_wt (hj.le.trans (hd_s.trans hs)) (hBefore j hj)
  have hd_lt : d< s := by
    by_contra! he
    have he' : d=s := by omega
    obtain ⟨j,hj,k,hk,h⟩ := hc.step s (by omega) hs
    have h₁ := hwBefore j (by omega)
    have h₂ := hwBefore k (by omega)
    have h₃ := odd_wt_add (a j) (a k)
    rw [← h,hwF] at h₃
    omega
  let l := lvl (a d)
  have hl (j : ℕ) (hj : d≤ j) (hj' : j≤ s) : lvl (a j)=l+(j-d) := by
    have h₁ := hc.small_mono hj (hj'.trans hs)
    have h₂ := hc.small_mono hj' hs
    exact hc.grow_only hj (hj'.trans hs) (by omega)
  have hdL : 2^l≤ a d ∧ a d<2^(l+1) :=
    odd_pow_top (hc.pos (hd_s.trans hs)) rfl
  have hbnd (j : ℕ) (hj : j< d) : 2*a j≤3*2^l := by
    have hq := odd_lvl_lab (hc.pos (hj.le.trans (hd_s.trans hs))) (hwBefore j hj)
    have hJ := hc.lvl_mono hj.le (hd_s.trans hs)
    have hp : 2 ^ lvl (a j)≤2^l := Nat.pow_le_pow_right (by decide) hJ
    omega
  have hpow3 (m : ℕ) : ¬ 3 ∣ 179*(2:ℕ)^m := by
    intro h
    have hprime : Nat.Prime 3 := by decide
    rcases hprime.dvd_mul.mp h with h₁|h₂
    · exact (by decide : ¬ 3 ∣ (179:ℕ)) h₁
    · exact (by decide : ¬ 3 ∣ (2:ℕ)) (hprime.dvd_of_dvd_pow h₂)
  obtain ⟨j,hj,k,hk,hadd⟩ := hc.step s (by omega) hs
  wlog hjk : j≤ k generalizing j k
  · exact this k hk j hj (by rw [hadd,add_comm]) (by omega)
  have hR : a s≠2*a (s-1) := hND
  by_cases h₁ : s=d+1
  · have hkD : k=d := by
      by_contra! hh
      have h₁ := hwBefore j (by omega)
      have h₂ := hwBefore k (by omega)
      have := odd_wt_add (a j) (a k)
      rw [← hadd,hwF] at this
      omega
    subst k
    have hJ : j< d := by
      by_contra! hh
      have : j=d := by omega
      rw [this] at hadd
      rw [show s-1=d by omega,two_mul] at hR
      exact hR hadd
    have hJW := hwBefore j hJ
    have hDF : 2^(l+1)≤ a s := by
      have hh := lvl_lower (hc.pos hs)
      rw [hl s hd_s le_rfl,show s-d=1 by omega] at hh
      exact hh
    obtain ⟨b,hb,c,hc',hDe⟩ := hc.step d (by
      have hh := hc.lvl_le_index (hd_s.trans hs)
      unfold small at hd_eq
      omega) (hd_s.trans hs)
    have hBW := hwBefore b hb
    have hCW := hwBefore c hc'
    have hDW := odd_wt_add (a b) (a c)
    rw [← hDe] at hDW
    have hJL := hc.lvl_mono hJ.le (hd_s.trans hs)
    by_cases heq : lvl (a j)=l
    · obtain ⟨ha0,ha1⟩ := odd_pow_top (hc.pos (hJ.le.trans (hd_s.trans hs))) heq
      have hh := odd_wt_eqlevel ha0 ha1 hdL.1 hdL.2
      rw [← hadd,hwF] at hh
      have hJtwo : wt (a j)=2 := by omega
      have hDfour : wt (a d)=4 := by omega
      by_cases hbJ : b=j
      · rw [hbJ] at hDe
        have hh := odd_wt_add (2*a j) (a c)
        rw [odd_wt_double] at hh
        have H : 2*a j+a c=a s := by omega
        rw [H,hwF] at hh
        omega
      · by_cases hcJ : c=j
        · rw [hcJ] at hDe
          have hh := odd_wt_add (2*a j) (a b)
          rw [odd_wt_double] at hh
          have H : 2*a j+a b=a s := by omega
          rw [H,hwF] at hh
          omega
        · have below (q : ℕ) (hq : q< d) (hne : q≠j)
              (hwt : wt (a q)=2) : a q<2^l := by
            have hqL := hc.lvl_mono hq.le (hd_s.trans hs)
            have hqs := hBefore q hq
            have hjs := hBefore j hJ
            have hQ : small a q=1 := by
              by_contra! he
              have hh := odd_zero_small hc (hq.le.trans (hd_s.trans hs)) (by omega)
              simp [hh,wt] at hwt
            have hJ : small a j=1 := by
              by_contra! he
              have hh := odd_zero_small hc (by omega) (by omega : small a j=0)
              have hn : wt (a j)=1 := by simp [hh,wt]
              omega
            have hm : lvl (a q)< l := by
              change lvl (a q)≤ l at hqL
              unfold small at hQ hJ
              have hq' := hc.lvl_le_index (hq.le.trans (hd_s.trans hs))
              have hj' := hc.lvl_le_index (show j≤ r by omega)
              omega
            exact Nat.lt_pow_of_log_lt Nat.one_lt_two hm
          have hBl := below b hb hbJ (by omega)
          have hCl := below c hc' hcJ (by omega)
          have hh := odd_wt_add_cross l (a b) (a c) hBl hCl (by rw [← hDe]; exact hdL.1)
          rw [← hDe] at hh
          omega
    · have hJlt : lvl (a j)< l := by
        change lvl (a j)≤ l at hJL
        omega
      have hJb : a j<2^l := Nat.lt_pow_of_log_lt Nat.one_lt_two hJlt
      have hsum : a d+a j=a s := by omega
      have hh := odd_wt_cross_two hdL.1 hdL.2 hJb (by rw [hsum]; exact hDF)
      rw [hsum,hwF] at hh
      omega
  · by_cases h₂ : s=d+2
    · have hkA : k=d+1 := by
        by_contra! hh
        have hJ := hc.le hjk (show k≤ r by omega)
        have hK := hc.le (show k≤ d by omega) (hd_s.trans hs)
        have hL := lvl_lower (hc.pos hs)
        rw [hl s hd_s le_rfl,show s-d=2 by omega,pow_add] at hL
        rw [pow_succ] at hdL
        omega
      subst k
      have hJA : j< d+1 := by
        by_contra! hh
        have : j=d+1 := by omega
        rw [this] at hadd
        rw [show s-1=d+1 by omega,two_mul] at hR
        exact hR hadd
      have hExact : 32*a s=179*2^l := by
        have hv' : v+5=l := by
          have hh := hl s hd_s le_rfl
          rw [hlevF] at hh
          omega
        rw [← hv',pow_add,hF]
        ring
      have hBound := hc.step_le_double (i:=d) (by omega)
      simp only [pow_succ] at hdL
      have hJD : j=d := by
        by_contra! hh
        have hJ := hbnd j (by omega)
        omega
      subst j
      by_cases hA : a (d+1)=2*a d
      · exact hpow3 v ⟨a d,by omega⟩
      · obtain ⟨p,hp,q,hq,he⟩ := hc.step (d+1) (by omega) (by omega)
        have hOne : p< d ∨ q< d := by
          by_contra! hh
          have hp' : p=d := by omega
          have hq' : q=d := by omega
          rw [hp',hq',← two_mul] at he
          exact hA he
        rcases hOne with hpl|hql
        · have hpB := hbnd p hpl
          have hqB := hc.le (show q≤ d by omega) (hd_s.trans hs)
          omega
        · have hqB := hbnd q hql
          have hpB := hc.le (show p≤ d by omega) (hd_s.trans hs)
          omega
    · have hdS : d+3≤ s := by omega
      let f := s-1
      let g := s-2
      let K := lvl (a g)
      have hfK : lvl (a f)=K+1 := by
        have hf := hl f (by dsimp [f]; omega) (by dsimp [f]; omega)
        have hg := hl g (by dsimp [g]; omega) (by dsimp [g]; omega)
        dsimp [K,f,g] at *
        omega
      have hsK : lvl (a s)=K+2 := by
        have hh := hl s hd_s le_rfl
        have hg := hl g (by dsimp [g]; omega) (by dsimp [g]; omega)
        dsimp [K,g] at *
        omega
      have hExact : 32*a s=179*2^K := by
        have hv' : v+5=K := by omega
        rw [← hv',pow_add,hF]
        ring
      have hF' := lvl_upper (a f)
      rw [hfK,show K+1+1=K+2 by omega,pow_add] at hF'
      norm_num at hF'
      have hK : k=f := by
        by_contra! hh
        have hL := lvl_lower (hc.pos hs)
        rw [hsK,pow_add] at hL
        norm_num at hL
        have hK := hc.le (show k≤ g by dsimp [f,g] at *; omega) (show g≤ r by dsimp [g]; omega)
        have hJ := hc.le hjk (show k≤ r by omega)
        have hg' := lvl_upper (a g)
        change a g<2^(K+1) at hg'
        rw [pow_succ] at hg'
        omega
      subst k
      have hJ : j=g := by
        by_cases hh : j=f
        · rw [hh,← two_mul] at hadd
          exact (hND hadd).elim
        · by_contra! hne
          have hg' : d≤ s-3 := by omega
          have hh' : lvl (a (s-3))+1=K := by
            have h₀ := hl (s-3) hg' (by omega)
            have h₁ := hl g (by dsimp [g]; omega) (by dsimp [g]; omega)
            dsimp [K,g] at *
            omega
          have hU := lvl_upper (a (s-3))
          rw [hh'] at hU
          have hle := hc.le (show j≤ s-3 by dsimp [f,g] at *; omega) (show s-3≤ r by omega)
          omega
      subst j
      by_cases ha : a f=2*a g
      · exact hpow3 v ⟨a g,by omega⟩
      · obtain ⟨p,hp,q,hq,he⟩ := hc.step f (by dsimp [f]; omega) (by dsimp [f]; omega)
        have hOne : p< g ∨ q< g := by
          by_contra! hh
          have hp' : p=g := by dsimp [f,g] at *; omega
          have hq' : q=g := by dsimp [f,g] at *; omega
          rw [hp',hq',← two_mul] at he
          exact ha he
        have hh' : lvl (a (s-3))+1=K := by
          have h₀ := hl (s-3) (by omega) (by omega)
          have h₁ := hl g (by dsimp [g]; omega) (by dsimp [g]; omega)
          dsimp [K,g] at *
          omega
        have hU := lvl_upper (a (s-3))
        rw [hh'] at hU
        have hgB := lvl_upper (a g)
        change a g<2^(K+1) at hgB
        rw [pow_succ] at hgB
        rcases hOne with hpl|hql
        · have hpB := hc.le (show p≤ s-3 by dsimp [g] at *; omega) (show s-3≤ r by omega)
          have hqB := hc.le (show q≤ g by dsimp [f,g] at *; omega) (show g≤ r by omega)
          omega
        · have hqB := hc.le (show q≤ s-3 by dsimp [g] at *; omega) (show s-3≤ r by omega)
          have hpB := hc.le (show p≤ g by dsimp [f,g] at *; omega) (show g≤ r by omega)
          omega

end A261
end

-- A261Critical
section
namespace A261

private theorem scaled_lvl {c : ℕ} (hc : 0< c) (u : ℕ) : lvl (c*2^u)=lvl c+u :=
  lvl_mul_pow hc u

private theorem mantissa_mono {a : ℕ → ℕ} {r i j c d v w : ℕ}
    (hc : Chain a r) (hij : i≤ j) (hj : j≤ r) (hs : small a i=small a j)
    (hc0 : 0< c) (hd0 : 0< d) (ha : a i=c*2^v) (hb : a j=d*2^w) :
    d*2^lvl c ≤ c*2^lvl d := by
  have hlev := hc.grow_only hij hj hs
  rw [ha,hb,scaled_lvl hc0,scaled_lvl hd0] at hlev
  have hbnd := hc.exp_bound hij hj
  rw [ha,hb] at hbnd
  have hp : (0:ℕ)<2^w := by positivity
  have ht := Nat.mul_le_mul_right (2^lvl c) hbnd
  have he : 2^(j-i)*(c*2^v)*2^lvl c = c*2^lvl d*2^w := by
    have he : v+(j-i)+lvl c=lvl d+w := by omega
    calc
      _ = c*2^(v+(j-i)+lvl c) := by simp only [pow_add]; ring
      _ = c*2^(lvl d+w) := by rw [he]
      _ = _ := by simp only [pow_add]; ring
  rw [he,show d*2^w*2^lvl c=d*2^lvl c*2^w by ring] at ht
  exact Nat.le_of_mul_le_mul_right ht hp

private theorem mixed_lt {a : ℕ → ℕ} {r i : ℕ} (hc : Chain a r)
    (hi : 0< i) (hr : i+1≤ r) (hl : lvl (a (i-1))< lvl (a i))
    (hnd : a (i+1)≠2*a i) :
    a (i+1)< a i+2^lvl (a i) := by
  obtain ⟨j,hj,k,hk,he⟩ := hc.step (i+1) (by omega) hr
  have hj' := hc.le (show j≤ i by omega) (show i≤ r by omega)
  have hk' := hc.le (show k≤ i by omega) (show i≤ r by omega)
  have hb (l : ℕ) (h : l< i) : a l < 2^lvl (a i) := by
    have hm := hc.lvl_mono (show l≤ i-1 by omega) (show i-1≤ r by omega)
    exact (lvl_upper (a l)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  by_cases hj0 : j=i
  · have hk0 : k< i := by
      by_contra! ht
      have hk1 : k=i := by omega
      rw [hj0,hk1] at he
      omega
    have := hb k hk0
    omega
  · have := hb j (by omega)
    omega

private theorem last_non_double_early {a : ℕ → ℕ} {r i j c d v w : ℕ}
    (hc : Chain a r) (hij : i< j) (hj : j≤ r) (hs : small a i=small a j)
    (hc0 : 0< c) (hd0 : 0< d) (ha : a i=c*2^v) (hb : a j=d*2^w)
    (hnd : a j≠2*a (j-1))
    (hratio : (c+2^lvl c)*2^lvl d ≤ d*2^(lvl c+1)) :
    j=i+1 := by
  by_contra hne
  have hij' : i≤ j-2 := by omega
  have hsmall (k : ℕ) (h₁ : i≤ k) (h₂ : k≤ j) : small a i=small a k :=
    le_antisymm (hc.small_mono h₁ (h₂.trans hj))
      ((hc.small_mono h₂ hj).trans_eq hs.symm)
  have hlev := hc.grow_only hij.le hj hs
  have hlev' := hc.grow_only (show i≤ j-1 by omega) (show j-1≤ r by omega)
    (hsmall (j-1) (by omega) (by omega))
  have hprev := hc.grow_only hij' (show j-2≤ r by omega)
    (hsmall (j-2) hij' (by omega))
  rw [ha,hb,scaled_lvl hc0,scaled_lvl hd0] at hlev
  rw [ha,scaled_lvl hc0] at hlev'
  rw [ha,scaled_lvl hc0] at hprev
  have hh := mixed_lt hc (i:=j-1) (by omega) (by omega)
    (by rw [show j-1-1=j-2 by omega]; omega) (by simpa [show j-1+1=j by omega] using hnd)
  rw [show j-1+1=j by omega,hlev',hb] at hh
  have hB := hc.exp_bound (show i≤ j-1 by omega) (show j-1≤ r by omega)
  rw [ha] at hB
  have hLt : d*2^w < (c+2^lvl c)*2^(v+(j-1-i)) := by
    have eh₁ : 2^(lvl c+v+(j-1-i)) = 2^lvl c*2^(v+(j-1-i)) := by
      rw [Nat.add_assoc,pow_add]
    have eh₂ : 2^(j-1-i)*(c*2^v) = c*2^(v+(j-1-i)) := by rw [pow_add]; ring
    rw [eh₁] at hh
    rw [eh₂] at hB
    rw [add_mul]
    omega
  have hp : (0:ℕ)<2^w := by positivity
  have hLt' := Nat.mul_lt_mul_of_pos_right hLt (show 0<(2:ℕ)^(lvl c+1) by positivity)
  have he : (c+2^lvl c)*2^(v+(j-1-i))*2^(lvl c+1) =
      ((c+2^lvl c)*2^lvl d)*2^w := by
    have he : (v+(j-1-i))+(lvl c+1) = lvl d+w := by omega
    calc
      _ = (c+2^lvl c)*2^((v+(j-1-i))+(lvl c+1)) := by simp only [pow_add]; ring
      _ = (c+2^lvl c)*2^(lvl d+w) := by rw [he]
      _ = _ := by simp only [pow_add]; ring
  rw [he, show d*2^w*2^(lvl c+1)=d*2^(lvl c+1)*2^w by ring] at hLt'
  exact (not_lt_of_ge hratio) (Nat.lt_of_mul_lt_mul_right hLt')

private theorem level47 : lvl 47=5 := by decide +kernel
private theorem level51 : lvl 51=5 := by decide +kernel
private theorem level179 : lvl 179=7 := by decide +kernel
private theorem level25 : lvl 25=4 := by decide +kernel
private theorem level77 : lvl 77=6 := by decide +kernel

private theorem scaled_unique {c d u v : ℕ} (hc : 0< c) (hd : 0< d)
    (he : c*2^u=d*2^v) :
    c*2^lvl d = d*2^lvl c := by
  have h := congrArg lvl he
  rw [scaled_lvl hc,scaled_lvl hd] at h
  have hpow : (0:ℕ)<2^u := by positivity
  have hh := congrArg (fun n : ℕ => n*2^lvl d) he
  have eq : d*2^v*2^lvl d = d*2^lvl c*2^u := by
    have he : v+lvl d=lvl c+u := by omega
    calc
      _ = d*2^(v+lvl d) := by simp only [pow_add]; ring
      _ = d*2^(lvl c+u) := by rw [he]
      _ = _ := by simp only [pow_add]; ring
  change c*2^u*2^lvl d=d*2^v*2^lvl d at hh
  rw [eq,show c*2^u*2^lvl d=c*2^lvl d*2^u by ring] at hh
  exact Nat.eq_of_mul_eq_mul_right hpow hh

theorem core_no47 {a : ℕ → ℕ} {r u : ℕ} (hc : Chain a r)
    (hx : a r = 179 * 2^u) (hr : r ≤ u+10) :
    ¬ ∃ i≤ r, a i = 47 := by
  rintro ⟨i,hi,he⟩
  have hi8 := cost47 (hc.initialSubchain hi) he
  have hL : lvl (a r)=7+u := by rw [hx,scaled_lvl (by decide : 0<179),level179]
  have hI : lvl (a i)=5 := he.symm ▸ level47
  obtain ⟨v,hv,j,hj,hR,hJ,hJ0,hnd⟩ := hc.last_non_double hx (by decide) (by decide)
  have hj' : i< j := by
    by_contra! hle
    have hh := hc.le hle hi
    rw [he,hJ] at hh
    have hpow : 0<(2:ℕ)^v := by positivity
    omega
  have hSl : small a r≤3 := by unfold small; omega
  have hSi : 3≤ small a i := by unfold small; omega
  have hSj := hc.small_mono hj'.le hj
  have hSr := hc.small_mono (i:=j) hj (le_rfl : r≤ r)
  have hSj' : small a i=small a j := by omega
  have hE := last_non_double_early hc hj' hj hSj' (by decide : 0<47) (by decide : 0<179)
    (show a i=47*2^0 by simpa using he) hJ hnd (by decide +kernel)
  have hLevJ : lvl (a j)=7+v := by rw [hJ,scaled_lvl (by decide : 0<179),level179]
  have hG := hc.grow_only hj'.le hj hSj'
  omega


private theorem exp_exact_at {a : ℕ → ℕ} {r s j : ℕ} (hc : Chain a r)
    (hsj : s≤ j) (hjr : j≤ r) (he : a r=2^(r-s)*a s) :
    a j=2^(j-s)*a s := by
  have h₁ := hc.exp_bound hsj hjr
  have h₂ := hc.exp_bound hjr (le_rfl : r≤ r)
  apply le_antisymm h₁
  have hE : r-s=(r-j)+(j-s) := by omega
  rw [he,hE,pow_add,mul_assoc] at h₂
  apply Nat.le_of_mul_le_mul_right (c:=2^(r-j)) _ (by positivity)
  simpa only [mul_comm (2^(r-j) : ℕ)] using h₂

private theorem after51 {a : ℕ → ℕ} {r u j k : ℕ} (hc : Chain a r)
    (hx : a r=179*2^u) (hj : j≤ r) (hS : a j=51*2^k)
    (hsmall : small a j=small a r) :
    ∃ v : ℕ, k=v+1 ∧ j+1≤ r ∧ a (j+1)=179*2^v ∧
      a (j+1)≠2*a j ∧ lvl (a (j-1))=lvl (a j) := by
  obtain ⟨v,hv,s,hs,hR,hF,hs0,hnd⟩ := hc.last_non_double hx (by decide) (by decide)
  have hJ0 : 0< j := by
    by_contra! hh
    have hj0 : j=0 := by omega
    rw [hj0,hc.one] at hS
    have hh : 0<(2:ℕ)^k := by positivity
    omega
  have hjs : j< s := by
    by_contra! hh
    have hex : a r=2^(r-s)*a s := by
      rw [hx,hF,show r-s=u-v by omega]
      calc
        _ = 179*2^((u-v)+v) := by rw [show u-v+v=u by omega]
        _ = _ := by rw [pow_add]; ring
    have hE := exp_exact_at hc hh hj hex
    rw [hS,hF,show 2^(j-s)*(179*2^v)=179*2^((j-s)+v) by rw [pow_add]; ring] at hE
    have h := scaled_unique (by decide : 0<51) (by decide : 0<179) hE
    norm_num [level51,level179] at h
  have hss : small a j=small a s := le_antisymm (hc.small_mono hjs.le hs)
    ((hc.small_mono hs le_rfl).trans_eq hsmall.symm)
  have hS1 : s=j+1 :=
    last_non_double_early hc hjs hs hss (by decide : 0<51) (by decide : 0<179)
      hS hF hnd (by decide +kernel)
  subst s
  have hLevS : lvl (a j)=5+k := by rw [hS,scaled_lvl (by decide : 0<51),level51]
  have hLevF : lvl (a (j+1))=7+v := by rw [hF,scaled_lvl (by decide : 0<179),level179]
  have hG := hc.grow_only hjs.le hs hss
  have hk : k=v+1 := by omega
  have hn : a (j+1)≠2*a j := by simpa using hnd
  refine ⟨v,hk,hs,hF,hn,?_⟩
  by_contra hne
  have hle := hc.lvl_mono (show j-1≤ j by omega) hj
  have hm := mixed_lt hc hJ0 hs (lt_of_le_of_ne hle hne) hn
  rw [hLevS,hS,hF,hk,pow_succ] at hm
  rw [pow_add] at hm
  norm_num at hm
  have hp : 0<(2:ℕ)^v := by positivity
  omega

private theorem witness_uses {a : ℕ → ℕ} {r j : ℕ} (hc : Chain a r)
    (hj : j+1≤ r)
    (hno : ¬∃ x< j, ∃ y< j, a (j+1)=a x+a y) (hnd : a (j+1)≠2*a j) :
    ∃ x< j, a (j+1)=a j+a x := by
  obtain ⟨x,hx,y,hy,he⟩ := hc.step (j+1) (by omega) hj
  by_cases h₁ : x=j
  · subst x
    have h₂ : y< j := by
      by_contra! hh
      have hh' : y=j := by omega
      rw [hh'] at he
      exact hnd (by omega)
    exact ⟨y,h₂,he⟩
  · have hy' : y=j := by by_contra h₂; exact hno ⟨x,by omega,y,by omega,he⟩
    subst y
    exact ⟨x,by omega,by rw [he,add_comm]⟩

private theorem prior_A {a : ℕ → ℕ} {r i j v : ℕ} (hc : Chain a r)
    (hi : i< j) (hj : j≤ r) (hS : a j=51*2^(v+1))
    (hs : small a j=small a i+1) (hLev : lvl (a (j-1))=lvl (a j))
    (hbase : a i≤47) (hx : ∃ l< j, a l=77*2^v) :
    a (j-1)=77*2^v ∧ small a (j-1)=small a i := by
  obtain ⟨l,hl,hA⟩ := hx
  have hpow : 0<(2:ℕ)^v := by positivity
  have hil : i< l := by
    by_contra! hli
    have := hc.le hli (hi.le.trans hj)
    omega
  have hL : lvl (a l)=lvl (a j) := by
    rw [hA,hS,scaled_lvl (by decide : 0<77),scaled_lvl (by decide : 0<51),level77,level51]
    omega
  have hn : small a (j-1)=small a i := by unfold small at hs ⊢; omega
  have hsl : small a i=small a l := le_antisymm
    (hc.small_mono hil.le (hl.le.trans hj))
    ((hc.small_mono (show l≤ j-1 by omega) (show j-1≤ r by omega)).trans_eq hn)
  have hh := hc.grow_only (show l≤ j-1 by omega) (show j-1≤ r by omega) (hsl.symm.trans hn.symm)
  have h := show l=j-1 by omega
  exact ⟨h ▸ hA,hn⟩

set_option maxHeartbeats 800000 in
theorem core_pair {a : ℕ → ℕ} {r u : ℕ} (hc : Chain a r)
    (hx : a r = 179 * 2^u) (hr : r ≤ u+11) (h47 : ∃ i≤ r, a i = 47) :
    ¬ ∃ j≤ r, ∃ k : ℕ, a j = 51 * 2^k := by
  rintro ⟨j,hj,k,hS⟩
  obtain ⟨i,hi,he⟩ := h47
  have hi8 := cost47 (hc.initialSubchain hi) he
  have hL : lvl (a r)=7+u := by rw [hx,scaled_lvl (by decide : 0<179),level179]
  have hI : lvl (a i)=5 := he.symm ▸ level47
  have hp : 0<(2:ℕ)^k := by positivity
  have hij : i< j := by
    by_contra! hh
    have := hc.le hh hi
    omega
  have hSm : small a r≤4 := by unfold small; omega
  have hSi : 3≤ small a i := by unfold small; omega
  have hSj := hc.small_mono hij.le hj
  have hSr := hc.small_mono hj (le_rfl : r≤ r)
  have hs : small a i< small a j := by
    by_contra! hh
    have h := mantissa_mono hc hij.le hj (le_antisymm hSj hh)
      (by decide : 0<47) (by decide : 0<51) (show a i=47*2^0 by simpa using he) hS
    norm_num [level47,level51] at h
  have h8 : i=8 := by
    have hh : small a i=3 := by omega
    unfold small at hh
    omega
  have hsmall : small a j=small a r := by omega
  have hsmall' : small a j=small a i+1 := by omega
  obtain ⟨v,hk,hJ,hF,hnd,hlev⟩ := after51 hc hx hj hS hsmall
  rw [hk] at hS
  have hu' : v≤ u := by
    have hl := hc.lvl_mono hJ (le_rfl : r≤ r)
    rw [hF,scaled_lvl (by decide : 0<179),level179,hL] at hl
    omega
  have hsmallF : small a (j+1)=small a r :=
    le_antisymm (hc.small_mono hJ le_rfl)
      (hsmall.symm.trans_le (hc.small_mono (by omega : j ≤ j+1) hJ))
  have hR : j≤ v+10 := by
    have hl : lvl (a (j+1))=7+v := by rw [hF,scaled_lvl (by decide : 0<179),level179]
    unfold small at hsmallF
    omega
  have hno : ¬∃ x< j, ∃ y< j, a (j+1)=a x+a y := by
    intro hbad
    have hd := (hc.initialSubchain hJ).drop_penult (by omega)
      (by simpa using hbad)
    have hd' : Chain (Function.update a j (a (j+1))) j := by simpa using hd
    apply core_no47 hd' (by simpa using hF) hR
    exact ⟨i,hij.le,by simpa [show i≠j by omega] using he⟩
  obtain ⟨l,hl,hw⟩ := witness_uses hc hJ hno hnd
  have hA : a l=77*2^v := by rw [hF,hS,pow_succ] at hw; omega
  obtain ⟨hA',hsc⟩ := prior_A hc hij hj hS hsmall' hlev (by omega) ⟨l,hl,hA⟩
  have hBnd (x : ℕ) (hx : x< j-1) : a x≤47*2^v := by
    by_cases hxi : x≤ i
    · have hu := hc.le hxi hi
      have hp : 0<(2:ℕ)^v := by positivity
      omega
    · have hx' : i≤ x := by omega
      have hx'' : x ≤ j-1 := by omega
      have hxlev' := hc.grow_only (show i≤ j-1 by omega) (show j-1≤ r by omega) hsc.symm
      rw [hA',scaled_lvl (by decide : 0<77),level77] at hxlev'
      have hp := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show x-i≤ v by omega)
      have hb := hc.exp_bound hx' (hx''.trans (show j-1≤ r by omega))
      rw [he] at hb
      exact hb.trans (by simpa [mul_comm] using Nat.mul_le_mul_right 47 hp)
  have hsno : ¬∃ x< j-1, ∃ y< j-1, a (j-1+1)=a x+a y := by
    rintro ⟨x,hx,y,hy,he'⟩
    have h₁ := hBnd x hx
    have h₂ := hBnd y hy
    have hp : 0<(2:ℕ)^v := by positivity
    rw [show j-1+1=j by omega,hS,pow_succ] at he'
    omega
  have hsnd : a (j-1+1)≠2*a (j-1) := by
    rw [show j-1+1=j by omega,hS,hA',pow_succ]
    have hp : 0<(2:ℕ)^v := by positivity
    omega
  obtain ⟨b,hb,hEq⟩ := witness_uses hc (j:=j-1) (by omega) hsno hsnd
  have hB : a b=25*2^v := by rw [show j-1+1=j by omega,hS,hA',pow_succ] at hEq; omega
  have hbi : b≤ i := by
    by_contra! hb'
    have hh := hc.grow_only hb'.le (hb.le.trans (show j-1≤ r by omega))
      (le_antisymm (hc.small_mono hb'.le (show b≤ r by omega))
        ((hc.small_mono hb.le (show j-1≤ r by omega)).trans_eq hsc))
    have hm := hc.exp_bound hb'.le (show b≤ r by omega)
    rw [hB,he] at hm
    rw [hB,scaled_lvl (by decide : 0<25),level25,hI] at hh
    have hv' : v=b-i+1 := by omega
    rw [hv',pow_succ] at hm
    have hp : 0<(2:ℕ)^(b-i) := by positivity
    omega
  have hv0 : v=0 := by
    have hh := hc.le hbi hi
    rw [hB,he] at hh
    by_contra! hne
    have hp := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤ v by omega)
    norm_num at hp
    omega
  have hl8 : j-1=9 := by
    have he' := hc.grow_only (show i≤ j-1 by omega) (show j-1≤ r by omega) hsc.symm
    rw [hA',scaled_lvl (by decide : 0<77),level77,hI,hv0] at he'
    omega
  have h9 : a 9=77 := by simpa [hl8,hv0] using hA'
  have h8' : a 8=47 := by simpa [h8] using he
  have h25 : ∃ i≤8, a i=25 := ⟨b,by omega,by simpa [hv0] using hB⟩
  apply obstruction77 (hc.initialSubchain (show 8≤ r by omega)) h8' h25
  obtain ⟨x,hx',y,hy',hxy⟩ := hc.step 9 (by omega) (by omega)
  exact ⟨x,by omega,y,by omega,hxy.symm.trans h9⟩


private theorem large_mantissa {c d : ℕ} (hd : 3*2^lvl d≤2*d) :
    (c+2^lvl c)*2^lvl d≤ d*2^(lvl c+1) := by
  have hc := lvl_upper c
  rw [pow_succ] at hc ⊢
  have h₁ : c+2^lvl c ≤ 3*2^lvl c := by omega
  calc
    _ ≤ (3*2^lvl c)*2^lvl d := Nat.mul_le_mul_right _ h₁
    _ = (3*2^lvl d)*2^lvl c := by ring
    _ ≤ (2*d)*2^lvl c := Nat.mul_le_mul_right _ hd
    _ = _ := by ring

private theorem forbid_two_at51 {a : ℕ → ℕ} {r i j k : ℕ} (hc : Chain a r)
    (hi : i≤ r) (hj : j≤ r) (hbase : a i≤46) (hS : a j=51*2^k)
    (hs : small a j≤2) (hsp : ∃ x≤ i, ∃ y≤ i, ∃ e : ℕ, a x+2^e*a y=47) : False := by
  have hpow : 0<(2:ℕ)^k := by positivity
  have hij : i< j := by
    by_contra! hh
    have := hc.le hh hi
    omega
  have h₂ := split_low_cost (hc.initialSubchain hi) hbase hsp
  obtain ⟨v,hv,s,hSJ,hR,hF,hpos,hnd⟩ :=
    (hc.initialSubchain hj).last_non_double hS (by decide) (by decide)
  have hvs : i< s := by
    by_contra! hh
    have := hc.le hh hi
    have hp : 0<(2:ℕ)^v := by positivity
    omega
  have hsi := hc.small_mono hvs.le (hSJ.trans hj)
  have hsj := hc.small_mono hSJ hj
  have he := last_non_double_early hc hvs (hSJ.trans hj) (show small a i=small a s by omega)
    (hc.pos hi) (by decide : 0<51) (show a i=a i*2^0 by simp) hF hnd
    (large_mantissa (by decide +kernel : 3*2^lvl 51≤2*51))
  have hh := hc.step_le_double (show i< r by omega)
  rw [←he,hF] at hh
  have hv0 : v=0 := by
    by_contra! h
    have pp := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤ v by omega)
    norm_num at pp
    omega
  have h51 : a s=51 := by simpa [hv0] using hF
  obtain ⟨x,hx,y,hy,e,heq⟩ := hsp
  exact split_no51 (hc.initialSubchain (hSJ.trans hj)) h51 (by omega)
    ⟨x,by omega,y,by omega,e,heq⟩

set_option maxHeartbeats 800000 in
theorem core_split {a : ℕ → ℕ} {r u : ℕ} (hc : Chain a r)
    (hx : a r = 179 * 2^u) (hr : r ≤ u+10)
    (h47 : ∃ i≤ r, ∃ j≤ r, ∃ e : ℕ, a i + 2^e * a j = 47) :
    ¬ ∃ j≤ r, ∃ k : ℕ, a j = 51 * 2^k := by
  rintro ⟨j,hj,k,hS⟩
  obtain ⟨x,hxr,y,hyr,e,hes⟩ := h47
  let i := max x y
  have hxi : x≤ i := le_max_left _ _
  have hyi : y≤ i := le_max_right _ _
  have hir : i≤ r := max_le hxr hyr
  have hposX := hc.pos hxr
  have hposY := hc.pos hyr
  have hpowE : 0<(2:ℕ)^e := by positivity
  have hprod := Nat.le_mul_of_pos_left (a y) hpowE
  have hI : a i≤46 := by
    dsimp [i]
    rcases le_total x y with h|h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h]
      omega
  have hspl : ∃ p≤ i, ∃ q≤ i, ∃ e : ℕ, a p+2^e*a q=47 := ⟨x,hxi,y,hyi,e,hes⟩
  have hSli := split_low_cost (hc.initialSubchain hir) hI hspl
  have hL : lvl (a r)=7+u := by rw [hx,scaled_lvl (by decide : 0<179),level179]
  have hsmallR : small a r≤3 := by unfold small; omega
  have hsmallJ : 3≤ small a j := by
    by_contra! hh
    exact forbid_two_at51 hc hir hj hI hS (by omega) hspl
  have hSj := hc.small_mono hj le_rfl
  have hpowK : 0<(2:ℕ)^k := by positivity
  have hij : i< j := by
    by_contra! hh
    have := hc.le hh hir
    omega
  obtain ⟨v,hk,hJ,hF,hnd,hlev⟩ := after51 hc hx hj hS (by omega)
  rw [hk] at hS
  have hsmallF := hc.small_mono hJ le_rfl
  have hR : j< v+10 := by
    have hf : lvl (a (j+1))=7+v := by rw [hF,scaled_lvl (by decide : 0<179),level179]
    unfold small at hsmallF
    omega
  have hno : ¬∃ p< j, ∃ q< j, a (j+1)=a p+a q := by
    intro hbad
    have hd := (hc.initialSubchain hJ).drop_penult (by omega) (by simpa using hbad)
    have hd' : Chain (Function.update a j (a (j+1))) j := by simpa using hd
    have hh := core_length hd' (show (Function.update a j (a (j+1))) j=179*2^v by simpa using hF)
    omega
  obtain ⟨l,hl,hh⟩ := witness_uses hc hJ hno hnd
  have hA : a l=77*2^v := by rw [hF,hS,pow_succ] at hh; omega
  have hpow : 0<(2:ℕ)^v := by positivity
  have hil : i< l := by
    by_contra! hs
    have := hc.le hs hir
    omega
  have hsc := hc.small_mono hij.le hj
  have hn : small a (j-1)=2 := by unfold small at hsmallJ hSj ⊢; unfold small at hsmallR; omega
  have hsic := hc.small_mono (show i≤ j-1 by omega) (show j-1≤ r by omega)
  have hsmallI : small a i=2 := by omega
  obtain ⟨hA',hsc'⟩ := prior_A hc hij hj hS (by omega) hlev (by omega) ⟨l,hl,hA⟩
  have hnoA : ¬∃ p< j-1, ∃ q< j-1, a (j-1+1)=a p+a q := by
    intro hbad
    rw [show j-1+1=j by omega] at hbad
    have hd := (hc.initialSubchain hj).drop_penult (by omega) hbad
    let aa := Function.update a (j-1) (a j)
    have hNewS : aa (j-1)=51*2^(v+1) := by simpa [aa] using hS
    have hNewI : aa i≤46 := by simpa [aa,show i≠j-1 by omega] using hI
    have hNewX : aa x=a x := by simp [aa,show x≠j-1 by omega]
    have hNewY : aa y=a y := by simp [aa,show y≠j-1 by omega]
    have hNewSm : small aa (j-1)≤2 := by
      have hh : aa (j-1)=a j := by simp [aa]
      unfold small
      rw [hh]
      unfold small at hsmallJ hSj hsmallR
      omega
    exact forbid_two_at51 hd (by omega : i≤ j-1) le_rfl hNewI hNewS hNewSm
      ⟨x,hxi,y,hyi,e,by change aa x+2^e*aa y=47; rwa [hNewX,hNewY]⟩
  have hndA : a (j-1+1)≠2*a (j-1) := by
    rw [show j-1+1=j by omega,hS,hA',pow_succ]
    omega
  obtain ⟨b,hb,hEq⟩ := witness_uses hc (j:=j-1) (by omega) hnoA hndA
  have hB : a b=25*2^v := by rw [show j-1+1=j by omega,hS,hA',pow_succ] at hEq; omega
  have hw25 : wt (a b)=3 := by
    rw [hB]
    -- Two leading lower bits plus the high bit of 25 survive binary shifts.
    have hshift : wt (25*2^v)=wt 25 := by rw [mul_comm]; simp [wt]
    rw [hshift]
    decide +kernel
  have hsB : small a b=2 := by
    have hs := hc.small_mono hb.le (show j-1≤ r by omega)
    by_contra hne
    have hh := hc.one_small_wt (show b≤ r by omega) (by omega : small a b≤1)
    omega
  have hbLev : lvl (a b)=4+v := by rw [hB,scaled_lvl (by decide : 0<25),level25]
  have haLev : lvl (a (j-1))=6+v := by rw [hA',scaled_lvl (by decide : 0<77),level77]
  have hBl := hc.grow_only hb.le (show j-1≤ r by omega) (show small a b=small a (j-1) by omega)
  have hJ2 : j-1=b+2 := by omega
  have hE : a (b+1)≤2*a b := hc.step_le_double (by omega)
  have hAE : a (b+2)=2*a (b+1) := by
    by_contra hne
    obtain ⟨p,hp,q,hq,he⟩ := hc.step (b+2) (by omega) (by omega)
    have hlt : p≤ b ∨ q≤ b := by
      by_contra! hh
      have hp' : p=b+1 := by omega
      have hq' : q=b+1 := by omega
      rw [hp',hq'] at he
      exact hne (by omega)
    have hA2 : a (b+2)=77*2^v := by simpa [hJ2] using hA'
    rcases hlt with h|h
    · have h₁ := hc.le h (show b≤ r by omega)
      have h₂ := hc.le (show q≤ b+1 by omega) (show b+1≤ r by omega)
      omega
    · have h₁ := hc.le h (show b≤ r by omega)
      have h₂ := hc.le (show p≤ b+1 by omega) (show b+1≤ r by omega)
      omega
  have hA2 : a (b+2)=77*2^v := by simpa [hJ2] using hA'
  have hv1 : 0< v := by
    by_contra! hh
    have hv0 : v=0 := by omega
    simp [hv0] at hA2
    omega
  have hlV := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤ v by omega)
  norm_num at hlV
  have hib : i< b := by by_contra! hh; have := hc.le hh hir; omega
  obtain ⟨w,hw,s,hs,hRs,hB',hs0,hN⟩ := (hc.initialSubchain (show b≤ r by omega)).last_non_double hB
    (by decide) (by decide)
  have hPrev : a (b-1)*2 = a b := by
    by_cases hlt : s< b
    · have hExp : a b=2^(b-s)*a s := by
        rw [hB,hB',show b-s=v-w by omega]
        calc
          _ = 25*2^((v-w)+w) := by rw [show v-w+w=v by omega]
          _ = _ := by rw [pow_add]; ring
      have hEq := exp_exact_at (hc.initialSubchain (show b≤ r by omega))
        (show s≤ b-1 by omega) (show b-1≤ b by omega) hExp
      rw [hEq,hExp,show b-s=(b-1-s)+1 by omega,pow_succ]
      ring
    · have hsb : s=b := by omega
      subst s
      have hsE := last_non_double_early hc hib (show b≤ r by omega) (show small a i=small a b by omega)
        (hc.pos hir) (by decide : 0<25) (show a i=a i*2^0 by simp) hB hN
        (large_mantissa (by decide +kernel : 3*2^lvl 25≤2*25))
      have h50 := hc.step_le_double (show i< r by omega)
      rw [←hsE,hB] at h50
      have hv' : v=1 := by
        by_contra! hh
        have hp := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 2≤ v by omega)
        norm_num at hp
        omega
      have hb50 : a b=50 := by simpa [hv'] using hB
      have hb25 := split_prev50 (hc.initialSubchain (show b≤ r by omega)) hb50 hsB.le
        ⟨x,by omega,y,by omega,e,hes⟩
      omega
  obtain ⟨p,hp,q,hq,hSum⟩ := hc.step (b+1) (by omega) (by omega)
  have hne : a (b+1)≠2*a b := by omega
  have hlt : p< b ∨ q< b := by
    by_contra! hh
    have hp' : p=b := by omega
    have hq' : q=b := by omega
    rw [hp',hq'] at hSum
    exact hne (by omega)
  rcases hlt with hl|hl
  · have h₁ := hc.le (show p≤ b-1 by omega) (show b-1≤ r by omega)
    have h₂ := hc.le (show q≤ b by omega) (show b≤ r by omega)
    omega
  · have h₁ := hc.le (show q≤ b-1 by omega) (show b-1≤ r by omega)
    have h₂ := hc.le (show p≤ b by omega) (show b≤ r by omega)
    omega

end A261
end

-- A261Upper
section
namespace A261

open Finset

/-- Extend a built set by one addition, charging at most one new value. -/
theorem Built.insert_add {S : Finset ℕ} (h : Built S) {x y : ℕ} (hx : x∈S) (hy : y∈S) :
    Built (insert (x+y) S) := by
  constructor
  · exact mem_insert_of_mem h.one
  · intro z hz
    rcases mem_insert.mp hz with he|hm
    · rw [he]
      exact Nat.add_pos_left (h.pos x hx) y
    · exact h.pos z hm
  · intro z hz hn
    rcases mem_insert.mp hz with he|hm
    · exact ⟨x,mem_insert_of_mem hx,y,mem_insert_of_mem hy,he⟩
    · obtain ⟨u,hu,v,hv,he⟩ := h.step z hm hn
      exact ⟨u,mem_insert_of_mem hu,v,mem_insert_of_mem hv,he⟩

theorem Built.extend_doubles {S : Finset ℕ} {x : ℕ} (h : Built S) (hx : x∈S) (k : ℕ) :
    ∃ T : Finset ℕ, Built T ∧ S⊆T ∧ x*2^k∈T ∧ T.card≤ S.card+k := by
  induction k with
  | zero => exact ⟨S,h,Subset.rfl,by simpa using hx,by simp⟩
  | succ k ih =>
    obtain ⟨T,hT,hST,hv,hcard⟩ := ih
    let u := x*2^k
    have hu : u∈T := hv
    have he : x*2^(k+1)=u+u := by rw [pow_succ]; simp [u,Nat.mul_two,Nat.mul_add]
    refine ⟨insert (u+u) T,hT.insert_add hu hu,fun z hz => mem_insert_of_mem (hST hz),
      he ▸ mem_insert_self _ _,?_⟩
    have h' := card_insert_le (u+u) T
    omega

def seedA : Finset ℕ := {1,2,4,8,12,13,26,39,47,51,102,153,179}
def seedB : Finset ℕ := {1,2,4,8,9,17,34,51,85,94,179}

private theorem seedA_built : Built seedA := by
  constructor <;> decide +kernel

private theorem seedB_built : Built seedB := by
  constructor <;> decide +kernel

def exampleN (L M : ℕ) : ℕ := 179*2^M+51*2^L+47

/-- A common continuation of the two short seed computations. -/
private theorem upper_aux {S : Finset ℕ} (hS : Built S) (h179 : 179∈S) (h51 : 51∈S)
    {e : ℕ} (he : e∈S) {L M : ℕ} (hlm : L≤ M) (h : ℕ) :
    ∃ T : Finset ℕ, Built T ∧ (179*2^M+51*2^L)*2^h+e∈T ∧
      T.card≤ S.card+M+h+2 := by
  obtain ⟨X,hX,hSX,hH,hcx⟩ := hS.extend_doubles h179 (M-L)
  let u : ℕ := 179*2^(M-L)+51
  let X' := insert u X
  have hX' : Built X' := hX.insert_add hH (hSX h51)
  have hu : u∈X' := mem_insert_self _ _
  obtain ⟨Y,hY,hXY,hv,hcy⟩ := hX'.extend_doubles hu (L+h)
  have heY : e∈Y := hXY (mem_insert_of_mem (hSX he))
  let v : ℕ := u*2^(L+h)
  have hvY : v∈Y := hv
  have hmul : v=(179*2^M+51*2^L)*2^h := by
    have hn : M-L+L=M := Nat.sub_add_cancel hlm
    unfold v u
    rw [pow_add,←Nat.mul_assoc,Nat.add_mul, Nat.mul_assoc 179,←pow_add,hn]
  refine ⟨insert (v+e) Y,hY.insert_add hvY heY,?_ ,?_⟩
  · rw [←hmul]
    exact mem_insert_self _ _
  · have hc1 := card_insert_le u X
    have hc2 := card_insert_le (v+e) Y
    change Y.card≤(insert u X).card+(L+h) at hcy
    omega

theorem upper_zero {L M : ℕ} (hlm : L≤ M) :
    ∃ S : Finset ℕ, Built S ∧ exampleN L M∈S ∧ S.card≤ M+15 := by
  obtain ⟨S,hS,hm,hc⟩ := upper_aux seedA_built (by decide +kernel) (by decide +kernel)
    (e:=47) (by decide +kernel) hlm 0
  have hs : seedA.card=13 := by decide +kernel
  refine ⟨S,hS,?_,by omega⟩
  simpa only [exampleN,pow_zero,Nat.mul_one] using hm

theorem upper_one {L M : ℕ} (hlm : L≤ M) :
    ∃ S : Finset ℕ, Built S ∧ 2*exampleN L M∈S ∧ S.card≤ M+14 := by
  obtain ⟨S,hS,hm,hc⟩ := upper_aux seedB_built (by decide +kernel) (by decide +kernel)
    (e:=94) (by decide +kernel) hlm 1
  have hs : seedB.card=11 := by decide +kernel
  refine ⟨S,hS,?_,by omega⟩
  have he : (179*2^M+51*2^L)*2^1+94=2*exampleN L M := by
    unfold exampleN
    simp only [pow_one]
    ring
  rwa [he] at hm

theorem upper_two {L M : ℕ} (hlm : L≤ M) :
    ∃ S : Finset ℕ, Built S ∧ 2^2*exampleN L M∈S ∧ S.card≤ M+15 := by
  obtain ⟨S,hS,hm,hc⟩ := upper_one hlm
  let x := 2*exampleN L M
  have hxs : x∈S := hm
  have hh : 2^2*exampleN L M=x+x := by
    dsimp only [x]
    ring
  refine ⟨insert (x+x) S,hS.insert_add hxs hxs,?_,?_⟩
  · rw [hh]
    exact mem_insert_self _ _
  · have := card_insert_le (x+x) S
    omega

end A261
end

-- A261Bridge
section
open Finset
open OMA.S_oeis_a261986 (IsAdditionChain additionChainLength)

namespace A261

/-- Forget the order and repetitions of an arbitrary frozen chain. -/
theorem frozen_built {n r : ℕ} {c : ℕ → ℕ} (hc : IsAdditionChain n r c) :
    ∃ S : Finset ℕ, Built S ∧ n∈S ∧ S.card≤ r+1 := by
  obtain ⟨h1,hn,hstep⟩ := hc
  let S := (range (r+1)).image c
  have hp (i : ℕ) (hi : i≤ r) : 0< c i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hz : i=0
      · simp [hz,h1]
      · obtain ⟨j,hj,k,hk,he⟩ := hstep i (by omega) hi
        rw [he]
        exact Nat.add_pos_left (ih j hj (by omega)) (c k)
  have hm (i : ℕ) (hi : i≤ r) : c i∈S := mem_image_of_mem c (mem_range.mpr (by omega))
  refine ⟨S,⟨by simpa only [h1] using hm 0 (Nat.zero_le r),?_,?_⟩,
    by simpa only [hn] using hm r le_rfl,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hp i (by have := mem_range.mp hi; omega)
  · intro x hx hx1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi' := mem_range.mp hi
    have hi1 : 1≤ i := by
      by_contra h
      have : i=0 := by omega
      exact hx1 (by simpa only [this] using h1)
    obtain ⟨j,hj,k,hk,he⟩ := hstep i hi1 (by omega)
    exact ⟨c j,hm j (by omega),c k,hm k (by omega),he⟩
  · simpa [S] using (card_image_le (s:=range (r+1)) (f:=c))

/-- Sort a minimum-cardinality built set to get a strict chain with the exact Least premise. -/
theorem least_chain {n : ℕ} (h : ∃ S : Finset ℕ, Built S ∧ n∈S) :
    ∃ c : ℕ → ℕ, ∃ r, Chain c r ∧ c r=n ∧ Least n r := by
  classical
  let P : ℕ → Prop := fun k => ∃ S : Finset ℕ, Built S ∧ n∈S ∧ S.card=k
  have hP : ∃ k, P k := by
    obtain ⟨S,hb,hm⟩ := h
    exact ⟨S.card,S,hb,hm,rfl⟩
  obtain ⟨S,hS,hSn,hSc⟩ := Nat.find_spec hP
  obtain ⟨T,hTS,hT⟩ := hS.tight hSn
  obtain ⟨a,r,ha,han,hr,_,_⟩ := tight_sorted hT
  refine ⟨a,r,ha,han,?_⟩
  intro U hU hUn
  have hle : Nat.find hP≤ U.card := Nat.find_min' hP ⟨U,hU,hUn,rfl⟩
  have hcard := card_le_card hTS
  omega

theorem chain_frozen {a : ℕ → ℕ} {r n : ℕ} (ha : Chain a r) (he : a r=n) :
    IsAdditionChain n r a := ⟨ha.one,he,ha.step⟩

theorem frozen_length_eq {n : ℕ} (h : ∃ S : Finset ℕ, Built S ∧ n∈S)
    {a : ℕ → ℕ} {r : ℕ} (ha : Chain a r) (he : a r=n) (hmin : Least n r) :
    additionChainLength n=r := by
  have hm : r ∈ {k : ℕ | ∃ c, IsAdditionChain n k c} := ⟨a,chain_frozen ha he⟩
  have hle : additionChainLength n≤ r := Nat.sInf_le hm
  have hfin : additionChainLength n ∈ {k : ℕ | ∃ c, IsAdditionChain n k c} :=
    Nat.sInf_mem ⟨r,hm⟩
  obtain ⟨b,hb⟩ := hfin
  obtain ⟨S,hS,hSn,hc⟩ := frozen_built hb
  have := hmin S hS hSn
  omega

theorem exact_length (hlow :
    ∀ {a : ℕ → ℕ} {r L M h : ℕ}, (hc : Chain a r) → (hL : 2^40≤ L) →
      (hM : 128*L≤ M) → (hh : h=0 ∨ h=2) →
      (he : a r=2^h*(179*2^M+51*2^L+47)) → (hmin : Least (a r) r) →
      M+14≤ r)
    {L M h : ℕ} (hL : 2^40≤ L) (hM : 128*L≤ M) (hh : h=0 ∨ h=2) :
    additionChainLength (2^h*exampleN L M)=M+14 := by
  let n := 2^h*exampleN L M
  change additionChainLength n=M+14
  have hlm : L≤ M := by omega
  have hupper : ∃ S : Finset ℕ, Built S ∧ n∈S ∧ S.card≤ M+15 := by
    rcases hh with h0|h2
    · simpa only [n,h0,pow_zero,one_mul] using upper_zero hlm
    · simpa only [n,h2] using upper_two hlm
  obtain ⟨S,hS,hSn,hSc⟩ := hupper
  obtain ⟨a,r,ha,he,hmin⟩ := least_chain ⟨S,hS,hSn⟩
  have hcard := hmin S hS hSn
  have hex := frozen_length_eq ⟨S,hS,hSn⟩ ha he hmin
  have hlow' : M+14≤ r :=
    hlow ha hL hM hh (by simpa only [n,exampleN] using he) (by rw [he]; exact hmin)
  omega

theorem disproof (hlow :
    ∀ {a : ℕ → ℕ} {r L M h : ℕ}, (hc : Chain a r) → (hL : 2^40≤ L) →
      (hM : 128*L≤ M) → (hh : h=0 ∨ h=2) →
      (he : a r=2^h*(179*2^M+51*2^L+47)) → (hmin : Least (a r) r) →
      M+14≤ r) :
    ¬ (∀ m k : ℕ, 1≤ m → 1< k →
      additionChainLength m≠additionChainLength (m*2^k)) := by
  intro hall
  let L : ℕ := 2^40
  let M : ℕ := 128*L
  let n : ℕ := exampleN L M
  have hL : 2^40≤ L := le_rfl
  have hM : 128*L≤ M := le_rfl
  have hn : 1≤ n := (show 1≤47 from by decide).trans
    (Nat.le_add_left 47 (179*2^M+51*2^L))
  have hz := exact_length hlow hL hM (h:=0) (Or.inl rfl)
  have ht := exact_length hlow hL hM (h:=2) (Or.inr rfl)
  have hzero : additionChainLength n=M+14 := by simpa only [pow_zero,one_mul] using hz
  have htwo : additionChainLength (n*2^2)=M+14 := by simpa only [n,Nat.mul_comm] using ht
  exact hall n 2 hn (by decide) (hzero.trans htwo.symm)

end A261
end

-- A261Main
section
namespace A261

theorem lower {a : ℕ → ℕ} {r L M h : ℕ} (hc : Chain a r)
    (hL : 2^40 ≤ L) (hM : 128*L ≤ M) (hh : h=0 ∨ h=2)
    (he : a r = 2^h*(179*2^M+51*2^L+47)) (hmin : Least (a r) r) :
    M+14 ≤ r := by
  by_contra! hr
  obtain ⟨X,Y,A,B,ps,hx,hy,ha,hb,hcost,hp,hC,hZ⟩ := high hc hL hM hh he hmin hr
  have K : Costs := ⟨core_length,cost47,core_no47,core_pair,core_split⟩
  exact K.finish hL hh hx hy ha hb ps hcost hp hC hZ

end A261
end


theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a261986.main) :=
  A261.disproof A261.lower
