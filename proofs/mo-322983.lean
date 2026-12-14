import OMAStatements.S_mo_322983

open Filter Hindman OMA.S_mo_322983

local instance : Add (Ultrafilter ℕ+) := Ultrafilter.add

private def multiples (m : ℕ) : Set ℕ+ := {x | m ∣ (x : ℕ)}

private theorem multiples_mem (U : Ultrafilter ℕ+) (idem : U + U = U)
    (m : ℕ) (hm : 0 < m) : multiples m ∈ U := by
  haveI : NeZero m := ⟨hm.ne'⟩
  let residue (x : ℕ+) : ZMod m := (x : ℕ)
  have hAdd (x y : ℕ+) : residue (x + y) = residue x + residue y := by
    simp [residue, PNat.add_coe, Nat.cast_add]
  have hex : ∀ᶠ x in U, ∃ r : ZMod m, residue x = r :=
    Filter.Eventually.of_forall fun x => ⟨residue x, rfl⟩
  obtain ⟨r, hr⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hex
  have hsum : ∀ᶠ x in (↑(U + U) : Filter ℕ+), residue x = r + r := by
    apply (Ultrafilter.eventually_add U U _).mpr
    filter_upwards [hr] with x hx
    filter_upwards [hr] with y hy
    rw [hAdd, hx, hy]
  rw [idem] at hsum
  obtain ⟨x, hx, hxx⟩ := (hr.and hsum).exists
  have hr₀ : r = 0 := add_left_cancel (show r + r = r + 0 from calc
    r + r = residue x := hxx.symm
    _ = r := hx
    _ = r + 0 := (add_zero r).symm)
  change ∀ᶠ (x : ℕ+) in (U : Filter ℕ+), m ∣ (x : ℕ)
  filter_upwards [hr] with y hy
  exact (ZMod.natCast_eq_zero_iff (y : ℕ) m).mp (hy.trans hr₀)

private def prefixTotal (n : ℕ) (a : Stream' ℕ+) : ℕ :=
  ∑ i ∈ Finset.range n, (a.get i : ℕ)

private theorem prefixTotal_succ (n : ℕ) (a : Stream' ℕ+) :
    prefixTotal (n + 1) a = (a.head : ℕ) + prefixTotal n a.tail := by
  simp only [prefixTotal, Finset.sum_range_succ', Stream'.get_tail, Stream'.head, add_comm]

private theorem split_sum (n : ℕ) (a : Stream' ℕ+) {x : ℕ+} (hx : x ∈ FS a) :
    ∃ r ≤ prefixTotal n a,
      r = (x : ℕ) ∨ ∃ y ∈ FS (a.drop n), (x : ℕ) = r + (y : ℕ) := by
  induction n generalizing a x with
  | zero =>
    refine ⟨0, Nat.zero_le _, Or.inr ⟨x, ?_, (Nat.zero_add _).symm⟩⟩
    simpa only [Stream'.drop_zero] using hx
  | succ n ih =>
    cases hx with
    | head' a =>
      refine ⟨(a.head : ℕ), ?_, Or.inl rfl⟩
      rw [prefixTotal_succ]
      omega
    | tail' a x h =>
      obtain ⟨r, hr, hsplit⟩ := ih a.tail h
      refine ⟨r, ?_, ?_⟩
      · rw [prefixTotal_succ]
        omega
      · simpa only [Stream'.drop_succ] using hsplit
    | cons' a x h =>
      obtain ⟨r, hr, hsplit⟩ := ih a.tail h
      refine ⟨(a.head : ℕ) + r, ?_, ?_⟩
      · rw [prefixTotal_succ]
        omega
      · simp only [PNat.add_coe, Stream'.drop_succ]
        rcases hsplit with heq | ⟨y, hy, heq⟩
        · exact Or.inl (congrArg ((a.head : ℕ) + ·) heq)
        · exact Or.inr ⟨y, hy, by rw [heq, add_assoc]⟩

private theorem sum_in_tail (n m : ℕ) (a : Stream' ℕ+) (hm : prefixTotal n a < m)
    (htail : FS (a.drop n) ⊆ multiples m) {x : ℕ+} (hx : x ∈ FS a)
    (hdvd : x ∈ multiples m) : x ∈ FS (a.drop n) := by
  change m ∣ (x : ℕ) at hdvd
  obtain ⟨r, hr, heq | ⟨y, hy, heq⟩⟩ := split_sum n a hx
  · have hle := Nat.le_of_dvd x.pos hdvd
    omega
  · have hdy : m ∣ (y : ℕ) := htail hy
    have hxmod := Nat.mod_eq_zero_of_dvd hdvd
    rw [heq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdy, Nat.add_zero, Nat.mod_mod] at hxmod
    have hr₀ : r = 0 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hxmod)
      (lt_of_le_of_lt hr hm)
    have hxy : x = y := Subtype.ext (by rw [hr₀, Nat.zero_add] at heq; exact heq)
    simpa only [hxy] using hy

private structure AvoidState (U : Ultrafilter ℕ+) where
  index : ℕ
  total : ℕ
  large : Set ℕ+
  mem_large : large ∈ U

private theorem exists_next (U : Ultrafilter ℕ+) (idem : U + U = U) (s : AvoidState U) :
    (s.large ∩ {x | ∀ᶠ y in U, x + y ∈ s.large}).Nonempty := by
  apply U.nonempty_of_mem (inter_mem s.mem_large ?_)
  have h : ∀ᶠ x in (↑(U + U) : Filter ℕ+), x ∈ s.large := by
    rw [idem]
    exact s.mem_large
  exact (Ultrafilter.eventually_add U U _).mp h

private noncomputable def pick (U : Ultrafilter ℕ+) (idem : U + U = U)
    (s : AvoidState U) : ℕ+ := (exists_next U idem s).some

private theorem pick_spec (U : Ultrafilter ℕ+) (idem : U + U = U) (s : AvoidState U) :
    pick U idem s ∈ s.large ∩ {x | ∀ᶠ y in U, x + y ∈ s.large} :=
  (exists_next U idem s).some_mem

private noncomputable def advance (U : Ultrafilter ℕ+) (idem : U + U = U)
    (bad : ℕ → Set ℕ+) (hbad : ∀ i, bad i ∉ U) (s : AvoidState U) : AvoidState U :=
  let x := pick U idem s
  let total := s.total + (x : ℕ)
  ⟨s.index + 1, total,
    (s.large ∩ {y | x + y ∈ s.large}) ∩ ((bad s.index)ᶜ ∩ multiples (total + 1)),
    inter_mem (inter_mem s.mem_large (pick_spec U idem s).2)
      (inter_mem (Ultrafilter.compl_mem_iff_notMem.mpr (hbad s.index))
        (multiples_mem U idem _ (Nat.succ_pos _)))⟩

private theorem corec_sums (U : Ultrafilter ℕ+) (idem : U + U = U)
    (bad : ℕ → Set ℕ+) (hbad : ∀ i, bad i ∉ U) (s : AvoidState U) :
    FS (Stream'.corec (pick U idem) (advance U idem bad hbad) s) ⊆ s.large := by
  let f := pick U idem
  let g := advance U idem bad hbad
  suffices h : ∀ a : Stream' ℕ+, ∀ x ∈ FS a,
      ∀ p, a = Stream'.corec f g p → x ∈ p.large by
    exact fun _ hx => h _ _ hx s rfl
  intro a x hx
  induction hx with
  | head' a =>
    rintro p rfl
    rw [Stream'.corec_eq, Stream'.head_cons]
    exact (pick_spec U idem p).1
  | tail' a x hx ih =>
    rintro p rfl
    have h := ih (g p) (by rw [Stream'.corec_eq, Stream'.tail_cons])
    change x ∈ (advance U idem bad hbad p).large at h
    exact h.1.1
  | cons' a x hx ih =>
    rintro p rfl
    rw [Stream'.corec_eq, Stream'.head_cons]
    have h := ih (g p) (by rw [Stream'.corec_eq, Stream'.tail_cons])
    change x ∈ (advance U idem bad hbad p).large at h
    exact h.1.2

private def stage {σ : Type} (g : σ → σ) (s : σ) : ℕ → σ
  | 0 => s
  | n + 1 => g (stage g s n)

private theorem drop_corec {σ α : Type} (f : σ → α) (g : σ → σ) (s : σ) (n : ℕ) :
    (Stream'.corec f g s).drop n = Stream'.corec f g (stage g s n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Stream'.tail_drop', ih, Stream'.corec_eq, Stream'.tail_cons]
    rfl

/-- Each forbidden set misses the sums divisible by a suitable modulus. -/
private theorem diagonal (U : Ultrafilter ℕ+) (idem : U + U = U)
    (bad : ℕ → Set ℕ+) (hbad : ∀ i, bad i ∉ U) :
    ∃ a : Stream' ℕ+, ∀ i, ∃ m : ℕ, 0 < m ∧
      FS a ∩ multiples m ⊆ (bad i)ᶜ := by
  let f := pick U idem
  let g := advance U idem bad hbad
  let initial : AvoidState U := ⟨0, 0, Set.univ, univ_mem⟩
  let states := stage g initial
  let a := Stream'.corec f g initial
  have hdrop (n : ℕ) : a.drop n = Stream'.corec f g (states n) :=
    drop_corec f g initial n
  have hindex (n : ℕ) : (states n).index = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (states n).index + 1 = n + 1
      rw [ih]
  have htotal (n : ℕ) : (states n).total = prefixTotal n a := by
    induction n with
    | zero => simp [prefixTotal, states, stage, initial]
    | succ n ih =>
      change (states n).total + (f (states n) : ℕ) = prefixTotal (n + 1) a
      have hget : a.get n = f (states n) := by
        rw [← Stream'.head_drop, hdrop n, Stream'.corec_eq, Stream'.head_cons]
      rw [ih]
      simp only [prefixTotal, Finset.sum_range_succ, hget]
  refine ⟨a, fun i => ?_⟩
  let m := (states (i + 1)).total + 1
  have ht : prefixTotal (i + 1) a < m := by
    rw [← htotal]
    exact Nat.lt_succ_self _
  have htail : FS (a.drop (i + 1)) ⊆ (bad i)ᶜ ∩ multiples m := by
    rw [hdrop]
    intro x hx
    have h := corec_sums U idem bad hbad (states (i + 1)) hx
    change x ∈ (advance U idem bad hbad (states i)).large at h
    have h' : x ∈ (bad (states i).index)ᶜ ∩ multiples m := h.2
    simpa only [hindex] using h'
  refine ⟨m, Nat.succ_pos _, fun x hx => ?_⟩
  have hxt := sum_in_tail (i + 1) m a ht (fun y hy => (htail hy).2) hx.1 hx.2
  exact (htail hxt).1

theorem OMA.solution : type_of% @OMA.S_mo_322983.main := by
  intro A
  constructor
  · intro h s
    obtain ⟨U, hU, hs⟩ := exists_idempotent_ultrafilter_le_FS s
    obtain ⟨a, b, hab⟩ := h U hU
    obtain ⟨t, ht⟩ := exists_FS_of_large U hU _ (inter_mem hs hab)
    exact ⟨t, a, b, ht⟩
  · intro h U hU
    by_contra hn
    push Not at hn
    let bad (i : ℕ) : Set ℕ+ :=
      match Encodable.decode (α := ℕ+ × ℤ) i with
      | none => ∅
      | some (a, b) => affinePreimage A a b
    have hbad (i : ℕ) : bad i ∉ U := by
      change (match Encodable.decode (α := ℕ+ × ℤ) i with
        | none => ∅
        | some (a, b) => affinePreimage A a b) ∉ U
      cases Encodable.decode (α := ℕ+ × ℤ) i with
      | none => simp
      | some p =>
        rcases p with ⟨a, b⟩
        exact hn a b
    obtain ⟨s, hs⟩ := diagonal U hU bad hbad
    obtain ⟨t, a, b, ht⟩ := h s
    let i := Encodable.encode (a, b)
    have hi : bad i = affinePreimage A a b := by
      dsimp only [bad, i]
      rw [Encodable.encodek]
    obtain ⟨m, hm, hd⟩ := hs i
    obtain ⟨V, hV, hFt⟩ := exists_idempotent_ultrafilter_le_FS t
    obtain ⟨x, hx, hxm⟩ := V.nonempty_of_mem (inter_mem hFt (multiples_mem V hV m hm))
    have hxb : x ∈ bad i := by rw [hi]; exact (ht hx).2
    exact hd ⟨(ht hx).1, hxm⟩ hxb
