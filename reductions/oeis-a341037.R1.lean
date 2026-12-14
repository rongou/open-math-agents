import OMAStatements.S_oeis_a341037

/-!
# A341037: extremal predecessors and coverage of the greedy sequence

For an admissible move x to y, the sum x+y divides y(10^d−2), where d is
the decimal length of y. Define F(y)=y(10^d−3). This is the largest possible
predecessor of y, and y is its least admissible successor. Hence any visit
to an iterate of F at y forces a visit to y. For any prescribed depth f(y),
coverage of the integers is equivalent to hitting the values F^[f(y)](y).
With f(y)=y these values are at least 2^(2^y)+2 for y≥4.

Every x has arbitrarily large successors: choose a modulus D with x≤D<10x
and 10^d≡2 modulo D for a progression of lengths d. Then x((10^d−2)/D−1)
is an admissible successor of decimal length d for all sufficiently large d.
For x≥5 the modulus comes from the leading magnitude of 2x.

On an F-chain, the levels occupied by the actual sequence form an initial
segment. The remaining questions are whether each chain is visited (H1)
and whether any inhabited chain has a last occupied level (H2).

Source: https://oeis.org/A341037
-/

namespace OMA.R_oeis_a341037_R1
open OMA.S_oeis_a341037

private theorem dec_width (m : ℕ) (hm : 0 < m) : 10 ≤ 10^(Nat.digits 10 m).length := by
  rw [Nat.length_digits 10 m (by decide) hm.ne']
  rw [pow_succ]
  have h : 0 < 10^(Nat.log 10 m) := by positivity
  omega

theorem edge_iff_left (x y : ℕ) (hy : 0 < y) :
    concat x y % (x+y) = x ↔ x+y ∣ x*(10^(Nat.digits 10 y).length-2) := by
  let T := 10^(Nat.digits 10 y).length
  have ht' : 10 ≤ T := dec_width y hy
  have ht : 2 ≤ T := by omega
  have hT : T-2+2=T := by omega
  have e : concat x y = x + (x+y) + x*(T-2) := by
    change x*T+y = _
    nlinarith [congrArg (fun z : ℕ => x*z) hT]
  have hlt : x < x+y := by omega
  change concat x y % (x+y) = x ↔ x+y ∣ x*(T-2)
  rw [e, Nat.add_right_comm, Nat.add_mod_right]
  constructor
  · intro h
    have hh : x+x*(T-2) ≡ x+0 [MOD x+y] := by
      simpa only [Nat.ModEq, add_zero, Nat.mod_eq_of_lt hlt] using h
    exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.refl x).add_left_cancel hh)
  · intro h
    rw [Nat.add_mod, Nat.mod_eq_of_lt hlt, Nat.mod_eq_zero_of_dvd h, add_zero, Nat.mod_eq_of_lt hlt]

theorem edge_iff_right (x y : ℕ) (hy : 0 < y) :
    concat x y % (x+y) = x ↔ x+y ∣ y*(10^(Nat.digits 10 y).length-2) := by
  rw [edge_iff_left x y hy]
  let t := 10^(Nat.digits 10 y).length-2
  have h : x+y ∣ x*t+y*t := by rw [← add_mul]; exact dvd_mul_right _ _
  exact ⟨fun hx => (Nat.dvd_add_iff_right hx).mpr h, fun hy' => (Nat.dvd_add_iff_left hy').mpr h⟩

private theorem near_modulus (x : ℕ) (hx : 0 < x) :
    ∃ D r : ℕ, x ≤ D ∧ D < 10*x ∧ (10 : ℕ).Coprime D ∧ 10^(r+1) ≡ 2 [MOD D] := by
  by_cases hx5 : x < 5
  · by_cases hx1 : x=1
    · subst x
      exact ⟨1,0,by decide,by decide, by decide,by decide⟩
    · exact ⟨7,1,by omega,by omega,by decide,by decide⟩
  let r := Nat.log 10 (2*x)
  have hlo : 10^r ≤ 2*x := Nat.pow_log_le_self _ (by omega)
  have hhi : 2*x < 10^(r+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hr : r ≠ 0 := by
    intro hz
    rw [hz] at hhi
    norm_num at hhi
    omega
  let D := 5*10^r-1
  have hdpos : 0 < 10^r := by positivity
  have hD : D+1=5*10^r := by dsimp [D]; omega
  have hdvd : 10 ∣ 10^r := dvd_pow_self 10 hr
  have hcop : (10 : ℕ).Coprime D := by
    unfold Nat.Coprime
    rw [Nat.gcd_rec]
    obtain ⟨v,hv⟩ := hdvd
    have hmod : D % 10 = 9 := by rw [hv] at hD; omega
    rw [hmod]
    decide
  have hh : 10^(r+1) = D*2+2 := by rw [pow_succ]; omega
  refine ⟨D,r,by omega,by omega,hcop,?_⟩
  rw [hh]
  exact Nat.ModEq.modulus_mul_add

private theorem large_successor_of_modulus {x D r B : ℕ} (hx : 0 < x)
    (hxD : x ≤ D) (hDx : D < 10*x) (hcop : (10 : ℕ).Coprime D)
    (hmod : 10^(r+1) ≡ 2 [MOD D]) :
    ∃ y > B, concat x y % (x+y) = x := by
  let N := max B (x*(D+2))+1
  let e := r + D.totient*N
  have hDpos : 0 < D := by omega
  have hphi := Nat.totient_pos.mpr hDpos
  have heN : N ≤ e := by dsimp [e]; nlinarith [Nat.mul_le_mul_right N hphi]
  have hS : N ≤ 10^e := (heN.trans (Nat.lt_pow_self (by decide : 1 < 10)).le)
  have hpe : 10^(e+1) ≡ 2 [MOD D] := by
    have he : e+1 = (r+1) + D.totient*N := by dsimp [e]; omega
    rw [he, pow_add, pow_mul]
    simpa only [one_pow,mul_one] using hmod.mul ((Nat.ModEq.pow_totient hcop).pow N)
  have hl : 2 ≤ 10^(e+1) := by rw [pow_succ]; dsimp [N] at hS; omega
  have hd : D ∣ 10^(e+1)-2 := (Nat.modEq_iff_dvd' hl).mp hpe.symm
  obtain ⟨v,hv⟩ := hd
  have hV : D*v+2 = 10^(e+1) := by omega
  have hSx : x*(D+2) ≤ 10^e := by dsimp [N] at hS; omega
  have hvpos : 0 < v := by
    by_contra! hz
    rw [show v=0 by omega, mul_zero,zero_add,pow_succ] at hV
    omega
  let y := x*(v-1)
  have hxy : x+y = x*v := by
    change x+x*(v-1)=x*v
    simpa only [Nat.mul_add, Nat.mul_one, Nat.add_comm x] using
      congrArg (fun z : ℕ => x*z) (Nat.sub_add_cancel hvpos : v-1+1=v)
  have hyD : y*D+x*(D+2) = x*10^(e+1) := by
    nlinarith [congrArg (fun z : ℕ => D*z) hxy,congrArg (fun z : ℕ => x*z) hV]
  have hlo : 10^e ≤ y := by
    by_contra! h
    have h1 := Nat.mul_lt_mul_of_pos_right h hDpos
    have h2 := Nat.mul_le_mul_right (10^e) (show D+1 ≤ 10*x by omega)
    rw [pow_succ] at hyD
    nlinarith
  have hhi : y < 10^(e+1) := by
    by_contra! h
    have h1 := Nat.mul_le_mul h hxD
    nlinarith
  have hw : (Nat.digits 10 y).length = e+1 := by
    have h1 := (Nat.lt_digits_length_iff (by decide : 1 < 10) y).mpr hlo
    have h2 := (Nat.digits_length_le_iff (by decide : 1 < 10) y).mpr hhi
    omega
  have hBy : B < y := by dsimp [N] at hS; omega
  refine ⟨y,hBy,(edge_iff_left x y (by omega)).mpr ?_⟩
  rw [hw,hv,hxy]
  exact ⟨D,by ring⟩

theorem unbounded_successors (x B : ℕ) (hx : 0 < x) :
    ∃ y > B, concat x y % (x+y) = x := by
  obtain ⟨D,r,hD,h10,hcop,hm⟩ := near_modulus x hx
  exact large_successor_of_modulus hx hD h10 hcop hm


private theorem next_spec (L : List ℕ) (hx : 0 < L.getLastD 0) :
    0 < next L ∧ next L ∉ L ∧ concat (L.getLastD 0) (next L) % (L.getLastD 0 + next L) = L.getLastD 0 := by
  obtain ⟨y,hy,he⟩ := unbounded_successors (L.getLastD 0) (L.toFinset.sup id) hx
  have hn : y ∉ L := by
    intro hm
    exact (not_le_of_gt hy) (Finset.le_sup (f := id) (List.mem_toFinset.mpr hm))
  exact Nat.sInf_mem (s := {k | 1 ≤ k ∧ k ∉ L ∧ concat (L.getLastD 0) k % (L.getLastD 0+k)=L.getLastD 0})
    ⟨y,by omega,hn,he⟩

private theorem last_pos (j : ℕ) : 0 < (terms j).getLastD 0 := by
  induction j with
  | zero => decide +kernel
  | succ j ih => simpa [terms] using (next_spec _ ih).1

theorem terms_nodup (j : ℕ) : (terms j).Nodup := by
  induction j with
  | zero => simp [terms]
  | succ j ih =>
    rw [terms, List.nodup_append]
    refine ⟨ih,by simp,?_⟩
    intro a ha b hb he
    rw [List.mem_singleton.mp hb] at he
    exact (next_spec _ (last_pos j)).2.1 (he ▸ ha)

private theorem mem_occurs {m j : ℕ} (hm : m ∈ terms j) :
    ∃ n : ℕ, 1 ≤ n ∧ a n=m := by
  induction j with
  | zero =>
    have he : m=1 := List.mem_singleton.mp hm
    exact ⟨1,by decide,by simpa [a,terms] using he.symm⟩
  | succ j ih =>
    rcases List.mem_append.mp hm with hm | hm
    · exact ih hm
    · exact ⟨j+2,by omega,by simpa [a,terms] using (List.mem_singleton.mp hm).symm⟩

/-- The largest possible predecessor of y is y times (10^digits(y)-3). -/
theorem predecessor_bound {x y : ℕ} (hy : 0 < y)
    (h : concat x y % (x+y)=x) :
    x ≤ y*(10^(Nat.digits 10 y).length-3) := by
  let T := 10^(Nat.digits 10 y).length
  have h3 : 3 ≤ T := (by decide : 3 ≤ 10).trans (dec_width y hy)
  have hd : x+y ∣ y*(T-2) := (edge_iff_right x y hy).mp h
  have hl := Nat.le_of_dvd (Nat.mul_pos hy (by omega)) hd
  have hh : T-3+1=T-2 := by omega
  have he := congrArg (fun z : ℕ => y*z) hh
  simp only [Nat.mul_add,Nat.mul_one] at he
  change x ≤ y*(T-3)
  omega

private theorem parent_mono : StrictMono (fun y : ℕ => y*(10^(Nat.digits 10 y).length-3)) := by
  intro x y hxy
  have hy : 0 < y := by omega
  have h3 : 3 < 10^(Nat.digits 10 y).length := (by decide : 3 < 10).trans_le (dec_width y hy)
  have hv := Nat.le_length_digits_le 10 x y hxy.le
  have ht : 10^(Nat.digits 10 x).length ≤ 10^(Nat.digits 10 y).length :=
    Nat.pow_le_pow_right (by decide) hv
  exact (Nat.mul_le_mul_left x (Nat.sub_le_sub_right ht 3)).trans_lt
    (Nat.mul_lt_mul_of_pos_right hxy (by omega))

private theorem parent_edge {y : ℕ} (hy : 0 < y) :
    let x := y*(10^(Nat.digits 10 y).length-3)
    concat x y % (x+y)=x := by
  let T := 10^(Nat.digits 10 y).length
  have ht : 3 ≤ T := (by decide : 3 ≤ 10).trans (dec_width y hy)
  apply (edge_iff_right _ _ hy).mpr
  change y*(T-3)+y ∣ y*(T-2)
  have he : T-2=T-3+1 := by omega
  rw [he,mul_add,mul_one]

theorem parent_forces_child {m : ℕ} (hm : 0 < m)
    (h : ∃ n : ℕ, 1 ≤ n ∧ a n=m*(10^(Nat.digits 10 m).length-3)) :
    ∃ n : ℕ, 1 ≤ n ∧ a n=m := by
  obtain ⟨n,hn,ha⟩ := h
  let L := terms (n-1)
  have he : L.getLastD 0=m*(10^(Nat.digits 10 m).length-3) := ha
  by_cases hu : m ∈ L
  · exact mem_occurs hu
  have hmE : concat (L.getLastD 0) m % (L.getLastD 0+m) = L.getLastD 0 := he ▸ parent_edge hm
  have hupp : next L ≤ m := Nat.sInf_le ⟨hm,hu,hmE⟩
  have hs := next_spec L (last_pos (n-1))
  have hl := predecessor_bound hs.1 hs.2.2
  rw [he] at hl
  have hl' : m ≤ next L := parent_mono.le_iff_le.mp hl
  have hnext : next L = m := le_antisymm hupp hl'
  refine ⟨n+1,by omega,?_⟩
  have hn' : n=n-1+1 := by omega
  change (terms n).getLastD 0=m
  conv_lhs => rw [hn',terms]
  simpa [L] using hnext

/-- An iterated extremal predecessor forces its entire chain of descendants. -/
theorem iterate_forces_child (j m : ℕ) (hm : 0 < m)
    (h : ∃ n : ℕ, 1 ≤ n ∧ a n=((fun y : ℕ => y*(10^(Nat.digits 10 y).length-3))^[j]) m) :
    ∃ n : ℕ, 1 ≤ n ∧ a n=m := by
  induction j with
  | zero => exact h
  | succ j ih =>
    let F := fun y : ℕ => y*(10^(Nat.digits 10 y).length-3)
    have h0 : F 0=0 := by simp [F]
    have hj : 0 < (F^[j]) m := by
      have hh := (parent_mono.iterate j) hm
      change (F^[j]) 0 < (F^[j]) m at hh
      rwa [(show Function.IsFixedPt F 0 from h0).iterate j] at hh
    apply ih
    apply parent_forces_child hj
    simpa only [Function.iterate_succ_apply'] using h

private theorem terms_mono {i j : ℕ} (h : i ≤ j) : terms i ⊆ terms j := by
  induction j, h using Nat.le_induction with
  | base => exact fun _ h => h
  | succ j _ ih =>
    intro x hx
    exact List.mem_append_left _ (ih hx)

private theorem a_mem (j : ℕ) : a (j+1) ∈ terms j := by
  cases j with
  | zero => simp [a,terms]
  | succ j => simp [a,terms]

theorem injective_positive : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  have step {i j : ℕ} (hij : i < j) : a (i+1) ≠ a (j+1) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    have hmem : a (i+1) ∈ terms j := terms_mono (by omega : i ≤ j) (a_mem i)
    intro he
    have hh : a (j+1+1) = next (terms j) := by simp [a,terms]
    exact (next_spec _ (last_pos j)).2.1 (he.trans hh ▸ hmem)
  intro x hx y hy he
  change 1 ≤ x at hx
  change 1 ≤ y at hy
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show y ≠ 0 by omega)
  rcases lt_trichotomy i j with h | h | h
  · exact (step h he).elim
  · omega
  · exact (step h he.symm).elim

/-- The diagonal sequence of iterated predecessors grows at least doubly
exponentially; the estimate is given for arbitrary iteration depth. -/
theorem iterate_lower_bound (m j : ℕ) (hm : 4 ≤ m) :
    (m-2)^(2^j)+2 ≤ ((fun y : ℕ => y*(10^(Nat.digits 10 y).length-3))^[j]) m := by
  let F := fun y : ℕ => y*(10^(Nat.digits 10 y).length-3)
  have hg (y : ℕ) (hy : 4 ≤ y) : (y-2)^2+2 ≤ F y := by
    have hlen : y < 10^(Nat.digits 10 y).length :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) y).mp le_rfl
    have hab : y-2 ≤ 10^(Nat.digits 10 y).length-3 := by omega
    have hb := Nat.mul_le_mul_left y hab
    have he : y-2+2=y := by omega
    change (y-2)^2+2 ≤ y*(10^(Nat.digits 10 y).length-3)
    nlinarith [congrArg (fun z : ℕ => z*(y-2)) he]
  change _ ≤ (F^[j]) m
  induction j with
  | zero => simp; omega
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ (a := 2),pow_mul]
    have h2 : 2 ≤ (m-2)^(2^j) := by
      exact (show 2 ≤ m-2 by omega).trans
        (Nat.le_self_pow (by positivity : 2^j ≠ 0) _)
    have hge : 4 ≤ (F^[j]) m := by omega
    have hle : (m-2)^(2^j) ≤ (F^[j]) m-2 := by omega
    exact (Nat.add_le_add_right (Nat.pow_le_pow_left hle 2) 2).trans (hg _ hge)

/-- An arbitrary choice of iteration depth, separately for each m, is sufficient. -/
theorem sparse_criterion (depth : ℕ → ℕ) :
    (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧
      a n=((fun y : ℕ => y*(10^(Nat.digits 10 y).length-3))^[depth m]) m) ↔
    (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n=m) := by
  constructor
  · intro h m hm
    exact iterate_forces_child _ _ hm (h m hm)
  · intro h m hm
    let F := fun y : ℕ => y*(10^(Nat.digits 10 y).length-3)
    have h0 : Function.IsFixedPt F 0 := by simp [Function.IsFixedPt,F]
    have hh := (parent_mono.iterate (depth m)) hm
    change (F^[depth m]) 0 < (F^[depth m]) m at hh
    rw [h0.iterate (depth m)] at hh
    exact h _ hh

/-- Each predecessor chain preserves parity. -/
theorem parent_parity (m : ℕ) :
    (m*(10^(Nat.digits 10 m).length-3)) % 2=m%2 := by
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · decide +kernel
  rw [Nat.length_digits 10 m (by decide) hm.ne',pow_succ]
  have hpos : 0 < 10^(Nat.log 10 m) := by positivity
  have he : (10^(Nat.log 10 m)*10-3)%2=1 := by omega
  rw [Nat.mul_mod,he,mul_one,Nat.mod_mod]


private theorem parent_grows {m : ℕ} (hm : 0 < m) :
    m < m*(10^(Nat.digits 10 m).length-3) := by
  rw [Nat.length_digits 10 m (by decide) hm.ne',pow_succ]
  have hpos : 0 < 10^(Nat.log 10 m) := by positivity
  simpa only [mul_one] using
    (Nat.mul_lt_mul_of_pos_left (show 1 < 10^(Nat.log 10 m)*10-3 by omega) hm)

theorem finite_predecessors (m : ℕ) (hm : 0 < m) :
    {x : ℕ | concat x m % (x+m)=x}.Finite := by
  apply (Finset.range (m*(10^(Nat.digits 10 m).length-3)+1)).finite_toSet.subset
  intro x hx
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (predecessor_bound hm hx))

/-- Each chain whose first member has no positive extremal parent preimage
is visited at some level. -/
def H1 : Prop :=
  ∀ s : ℕ, 1 ≤ s → (∀ z : ℕ, 1 ≤ z → z*(10^(Nat.digits 10 z).length-3) ≠ s) →
    ∃ j n : ℕ, 1 ≤ n ∧ a n=((fun y : ℕ => y*(10^(Nat.digits 10 y).length-3))^[j]) s

/-- An occupied chain has no last occupied level. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → (∃ n : ℕ, 1 ≤ n ∧ a n=m) →
    ∃ j n : ℕ, 1 ≤ j ∧ 1 ≤ n ∧ a n=((fun y : ℕ => y*(10^(Nat.digits 10 y).length-3))^[j]) m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341037.main := by
  intro hs hu m
  let F := fun y : ℕ => y*(10^(Nat.digits 10 y).length-3)
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hpre : ∃ z : ℕ, 1 ≤ z ∧ F z=m
    · obtain ⟨z,hz,rfl⟩ := hpre
      have hlt : z < F z := parent_grows hz
      obtain ⟨j,n,hj,hn,ha⟩ := hu z hz (ih z hlt hz)
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
      apply iterate_forces_child j (F z) (by omega)
      refine ⟨n,hn,?_⟩
      simpa only [Function.iterate_succ_apply] using ha
    · obtain ⟨j,n,hn,ha⟩ := hs m hm (fun z hz h => hpre ⟨z,hz,h⟩)
      exact iterate_forces_child j m hm ⟨n,hn,ha⟩

theorem diagonal_doubly_exponential (m : ℕ) (hm : 4 ≤ m) :
    2^(2^m)+2 ≤ ((fun y : ℕ => y*(10^(Nat.digits 10 y).length-3))^[m]) m :=
  (Nat.add_le_add_right
    (Nat.pow_le_pow_left (by omega : 2 ≤ m-2) (2^m)) 2).trans (iterate_lower_bound m m hm)

theorem iff_components : (H1 ∧ H2) ↔ ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n=m := by
  constructor
  · exact fun h => main h.1 h.2
  · intro h
    constructor
    · intro s hs _
      obtain ⟨n,hn,ha⟩ := h s hs
      exact ⟨0,n,hn,ha⟩
    · intro m hm _
      obtain ⟨n,hn,ha⟩ := h _ (hm.trans (parent_grows hm).le)
      exact ⟨1,n,by decide,hn,ha⟩

end OMA.R_oeis_a341037_R1

