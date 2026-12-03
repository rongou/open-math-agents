import OMAStatements.S_oeis_a064224

namespace OMA.R_oeis_a064224_R2

open scoped BigOperators

private theorem between_squares {q z : ℤ} (hq : 0 ≤ q) (hz : 0 ≤ z)
    (hlo : (q-1)^2 < z^2) (hhi : z^2 < q^2) : False := by
  by_cases h : q ≤ z
  · have hm : q*q ≤ z*z := mul_le_mul h h hq hz
    nlinarith
  · have hzq : z ≤ q-1 := by omega
    have hm : z*z ≤ (q-1)*(q-1) := mul_le_mul hzq hzq hz (hz.trans hzq)
    nlinarith

private theorem length4 (x y : ℕ) (hx : 1 < x) :
    x*(x+1) ≠ ∏ i ∈ Finset.range 4, (y+i) := by
  intro h
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, add_zero] at h
  have he : (y^2+3*y+1)^2 = y*(y+1)*(y+2)*(y+3)+1 := by ring
  have he' : (y^2+3*y+1)^2 = x*(x+1)+1 := by omega
  have hz : ((y : ℤ)^2+3*y+1)^2 = (x : ℤ)*((x : ℤ)+1)+1 := by exact_mod_cast he'
  have hxp : (0 : ℤ) < x := by exact_mod_cast (show 0 < x by omega)
  apply between_squares (q := (x : ℤ)+1) (z := (y : ℤ)^2+3*y+1) (by positivity) (by positivity)
  · nlinarith
  · nlinarith


private theorem long6 (y z : ℤ) (hy : 32 ≤ y) (hz : 0 ≤ z) :
    8^2 * (4 * ∏ i ∈ Finset.range 6, (y + i) + 1) ≠ (8 * z)^2 := by
  intro h
  let t : ℤ := y - 32
  have ht : 0 ≤ t := by dsimp [t]; omega
  let q : ℤ := 654603
        + 57062 * t
        + 1656 * t^2
        + 16 * t^3
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have lo : (q - 1)^2 < 8^2 * (4 * ∏ i ∈ Finset.range 6, (y + i) + 1) := by
    have hh : 8^2 * (4 * ∏ i ∈ Finset.range 6, (y + i) + 1) - (q - 1)^2 =
        408540
        + 61960 * t
        + 2556 * t^2
        + 32 * t^3 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
      dsimp [q, t]
      ring
    have hpos : (0 : ℤ) < 408540
        + 61960 * t
        + 2556 * t^2
        + 32 * t^3 := by positivity
    omega
  have hi : 8^2 * (4 * ∏ i ∈ Finset.range 6, (y + i) + 1) < q^2 := by
    have hh : q^2 - 8^2 * (4 * ∏ i ∈ Finset.range 6, (y + i) + 1) =
        900665
        + 52164 * t
        + 756 * t^2 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
      dsimp [q, t]
      ring
    have hpos : (0 : ℤ) < 900665
        + 52164 * t
        + 756 * t^2 := by positivity
    omega
  rw [h] at lo hi
  exact between_squares hq (by positivity) lo hi

private theorem small6 : ∀ i : Fin 32, 1 < i.val →
    (Nat.sqrt (4 * (∏ j ∈ Finset.range 6, ((i : ℕ) + j)) + 1))^2 ≠
      4 * (∏ j ∈ Finset.range 6, ((i : ℕ) + j)) + 1 := by
  decide +kernel

private theorem length6 (x y : ℕ) (hy : 1 < y) :
    x * (x + 1) ≠ ∏ i ∈ Finset.range 6, (y + i) := by
  intro h
  have he : (2*x + 1)^2 = 4 * (∏ j ∈ Finset.range 6, (y + j)) + 1 := by
    linear_combination 4*h
  by_cases hb : y < 32
  · have hs := small6 ⟨y,hb⟩ hy
    change (Nat.sqrt (4 * (∏ j ∈ Finset.range 6, (y+j)) + 1))^2 ≠ _ at hs
    rw [← he, Nat.sqrt_eq'] at hs
    exact hs rfl
  · have hn := long6 (y : ℤ) (2*(x : ℤ)+1) (by exact_mod_cast (show 32 ≤ y by omega)) (by positivity)
    have he' : (2*(x : ℤ)+1)^2 = 4 * (∏ j ∈ Finset.range 6, ((y : ℤ) + j)) + 1 := by exact_mod_cast he
    apply hn
    rw [← he']
    ring


private theorem long8 (y z : ℤ) (hy : 6 ≤ y) (hz : 0 ≤ z) :
    1^2 * (4 * ∏ i ∈ Finset.range 8, (y + i) + 1) ≠ (1 * z)^2 := by
  intro h
  let t : ℤ := y - 6
  have ht : 0 ≤ t := by dsimp [t]; omega
  let q : ℤ := 14408
        + 6460 * t
        + 1062 * t^2
        + 76 * t^3
        + 2 * t^4
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have lo : (q - 1)^2 < 1^2 * (4 * ∏ i ∈ Finset.range 8, (y + i) + 1) := by
    have hh : 1^2 * (4 * ∏ i ∈ Finset.range 8, (y + i) + 1) - (q - 1)^2 =
        5712
        + 8056 * t
        + 1868 * t^2
        + 152 * t^3
        + 4 * t^4 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
      dsimp [q, t]
      ring
    have hpos : (0 : ℤ) < 5712
        + 8056 * t
        + 1868 * t^2
        + 152 * t^3
        + 4 * t^4 := by positivity
    omega
  have hi : 1^2 * (4 * ∏ i ∈ Finset.range 8, (y + i) + 1) < q^2 := by
    have hh : q^2 - 1^2 * (4 * ∏ i ∈ Finset.range 8, (y + i) + 1) =
        23103
        + 4864 * t
        + 256 * t^2 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
      dsimp [q, t]
      ring
    have hpos : (0 : ℤ) < 23103
        + 4864 * t
        + 256 * t^2 := by positivity
    omega
  rw [h] at lo hi
  exact between_squares hq (by positivity) lo hi

private theorem small8 : ∀ i : Fin 6, 1 < i.val →
    (Nat.sqrt (4 * (∏ j ∈ Finset.range 8, ((i : ℕ) + j)) + 1))^2 ≠
      4 * (∏ j ∈ Finset.range 8, ((i : ℕ) + j)) + 1 := by
  decide +kernel

private theorem length8 (x y : ℕ) (hy : 1 < y) :
    x * (x + 1) ≠ ∏ i ∈ Finset.range 8, (y + i) := by
  intro h
  have he : (2*x + 1)^2 = 4 * (∏ j ∈ Finset.range 8, (y + j)) + 1 := by
    linear_combination 4*h
  by_cases hb : y < 6
  · have hs := small8 ⟨y,hb⟩ hy
    change (Nat.sqrt (4 * (∏ j ∈ Finset.range 8, (y+j)) + 1))^2 ≠ _ at hs
    rw [← he, Nat.sqrt_eq'] at hs
    exact hs rfl
  · have hn := long8 (y : ℤ) (2*(x : ℤ)+1) (by exact_mod_cast (show 6 ≤ y by omega)) (by positivity)
    have he' : (2*(x : ℤ)+1)^2 = 4 * (∏ j ∈ Finset.range 8, ((y : ℤ) + j)) + 1 := by exact_mod_cast he
    apply hn
    rw [← he']
    ring


private theorem long12 (y z : ℤ) (hy : 90 ≤ y) (hz : 0 ≤ z) :
    1^2 * (4 * ∏ i ∈ Finset.range 12, (y + i) + 1) ≠ (1 * z)^2 := by
  intro h
  let t : ℤ := y - 90
  have ht : 0 ≤ t := by dsimp [t]; omega
  let q : ℤ := 1511283252321
        + 95074085853 * t
        + 2491456733 * t^2
        + 34812042 * t^3
        + 273536 * t^4
        + 1146 * t^5
        + 2 * t^6
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have lo : (q - 1)^2 < 1^2 * (4 * ∏ i ∈ Finset.range 12, (y + i) + 1) := by
    have hh : 1^2 * (4 * ∏ i ∈ Finset.range 12, (y + i) + 1) - (q - 1)^2 =
        134816537601
        + 69140105280 * t
        + 3081685111 * t^2
        + 56349966 * t^3
        + 512323 * t^4
        + 2292 * t^5
        + 4 * t^6 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
      dsimp [q, t]
      ring
    have hpos : (0 : ℤ) < 134816537601
        + 69140105280 * t
        + 3081685111 * t^2
        + 56349966 * t^3
        + 512323 * t^4
        + 2292 * t^5
        + 4 * t^6 := by positivity
    omega
  have hi : 1^2 * (4 * ∏ i ∈ Finset.range 12, (y + i) + 1) < q^2 := by
    have hh : q^2 - 1^2 * (4 * ∏ i ∈ Finset.range 12, (y + i) + 1) =
        2887749967040
        + 121008066426 * t
        + 1901228355 * t^2
        + 13274118 * t^3
        + 34749 * t^4 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
      dsimp [q, t]
      ring
    have hpos : (0 : ℤ) < 2887749967040
        + 121008066426 * t
        + 1901228355 * t^2
        + 13274118 * t^3
        + 34749 * t^4 := by positivity
    omega
  rw [h] at lo hi
  exact between_squares hq (by positivity) lo hi

private theorem small12 : ∀ i : Fin 90, 1 < i.val →
    (Nat.sqrt (4 * (∏ j ∈ Finset.range 12, ((i : ℕ) + j)) + 1))^2 ≠
      4 * (∏ j ∈ Finset.range 12, ((i : ℕ) + j)) + 1 := by
  decide +kernel

private theorem length12 (x y : ℕ) (hy : 1 < y) :
    x * (x + 1) ≠ ∏ i ∈ Finset.range 12, (y + i) := by
  intro h
  have he : (2*x + 1)^2 = 4 * (∏ j ∈ Finset.range 12, (y + j)) + 1 := by
    linear_combination 4*h
  by_cases hb : y < 90
  · have hs := small12 ⟨y,hb⟩ hy
    change (Nat.sqrt (4 * (∏ j ∈ Finset.range 12, (y+j)) + 1))^2 ≠ _ at hs
    rw [← he, Nat.sqrt_eq'] at hs
    exact hs rfl
  · have hn := long12 (y : ℤ) (2*(x : ℤ)+1) (by exact_mod_cast (show 90 ≤ y by omega)) (by positivity)
    have he' : (2*(x : ℤ)+1)^2 = 4 * (∏ j ∈ Finset.range 12, ((y : ℤ) + j)) + 1 := by exact_mod_cast he
    apply hn
    rw [← he']
    ring


private theorem long16 (y z : ℤ) (hy : 1440 ≤ y) (hz : 0 ≤ z) :
    1^2 * (4 * ∏ i ∈ Finset.range 16, (y + i) + 1) ≠ (1 * z)^2 := by
  intro h
  let t : ℤ := y - 1440
  have ht : 0 ≤ t := by dsimp [t]; omega
  let q : ℤ := 38544370417670426129372032
        + 213028041948956016679200 * t
        + 515098188936664984760 * t^2
        + 711712498082429880 * t^3
        + 614608482543522 * t^4
        + 339681466800 * t^5
        + 117334180 * t^6
        + 23160 * t^7
        + 2 * t^8
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have lo : (q - 1)^2 < 1^2 * (4 * ∏ i ∈ Finset.range 16, (y + i) + 1) := by
    have hh : 1^2 * (4 * ∏ i ∈ Finset.range 16, (y + i) + 1) - (q - 1)^2 =
        229736417475702663735040
        + 107467875490987770753600 * t
        + 479955380136665946480 * t^2
        + 916580809996007280 * t^3
        + 966602849259332 * t^4
        + 606792463200 * t^5
        + 226312520 * t^6
        + 46320 * t^7
        + 4 * t^8 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
      dsimp [q, t]
      ring
    have hpos : (0 : ℤ) < 229736417475702663735040
        + 107467875490987770753600 * t
        + 479955380136665946480 * t^2
        + 916580809996007280 * t^3
        + 966602849259332 * t^4
        + 606792463200 * t^5
        + 226312520 * t^6
        + 46320 * t^7
        + 4 * t^8 := by positivity
    omega
  have hi : 1^2 * (4 * ∏ i ∈ Finset.range 16, (y + i) + 1) < q^2 := by
    have hh : q^2 - 1^2 * (4 * ∏ i ∈ Finset.range 16, (y + i) + 1) =
        76859004417865149595009023
        + 318588208406924262604800 * t
        + 550240997736664023040 * t^2
        + 506844186168852480 * t^3
        + 262614115827712 * t^4
        + 72570470400 * t^5
        + 8355840 * t^6 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
      dsimp [q, t]
      ring
    have hpos : (0 : ℤ) < 76859004417865149595009023
        + 318588208406924262604800 * t
        + 550240997736664023040 * t^2
        + 506844186168852480 * t^3
        + 262614115827712 * t^4
        + 72570470400 * t^5
        + 8355840 * t^6 := by positivity
    omega
  rw [h] at lo hi
  exact between_squares hq (by positivity) lo hi

private theorem small16 : ∀ i : Fin 1440, 1 < i.val →
    (Nat.sqrt (4 * (∏ j ∈ Finset.range 16, ((i : ℕ) + j)) + 1))^2 ≠
      4 * (∏ j ∈ Finset.range 16, ((i : ℕ) + j)) + 1 := by
  decide +kernel

private theorem length16 (x y : ℕ) (hy : 1 < y) :
    x * (x + 1) ≠ ∏ i ∈ Finset.range 16, (y + i) := by
  intro h
  have he : (2*x + 1)^2 = 4 * (∏ j ∈ Finset.range 16, (y + j)) + 1 := by
    linear_combination 4*h
  by_cases hb : y < 1440
  · have hs := small16 ⟨y,hb⟩ hy
    change (Nat.sqrt (4 * (∏ j ∈ Finset.range 16, (y+j)) + 1))^2 ≠ _ at hs
    rw [← he, Nat.sqrt_eq'] at hs
    exact hs rfl
  · have hn := long16 (y : ℤ) (2*(x : ℤ)+1) (by exact_mod_cast (show 1440 ≤ y by omega)) (by positivity)
    have he' : (2*(x : ℤ)+1)^2 = 4 * (∏ j ∈ Finset.range 16, ((y : ℤ) + j)) + 1 := by exact_mod_cast he
    apply hn
    rw [← he']
    ring



private theorem long20 (y z : ℤ) (hy : 56150 ≤ y) (hz : 0 ≤ z) :
    4^2 * (4 * ∏ i ∈ Finset.range 20, (y + i) + 1) ≠ (4 * z)^2 := by
  intro h
  let t : ℤ := y - 56150
  have ht : 0 ≤ t := by dsimp [t]; omega
  let q : ℤ := 2496446649256593560568350846392019007703339211325
        + 444527938385398427627788580605083769894320645 * t
        + 35619543291519767452320980974205304386983 * t^2
        + 1691351410825295408958554457087073900 * t^3
        + 52704617914106434149957784376440 * t^4
        + 1126177082548005075013317220 * t^5
        + 16710991132767527293684 * t^6
        + 170036019261394000 * t^7
        + 1135400197160 * t^8
        + 4492760 * t^9
        + 8 * t^10
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have lo : (q - 1)^2 < 4^2 * (4 * ∏ i ∈ Finset.range 20, (y + i) + 1) := by
    have hh : 4^2 * (4 * ∏ i ∈ Finset.range 20, (y + i) + 1) - (q - 1)^2 =
        811797615466194180662778602269600349401367040
        + 177926819983810665985021129328254061573360040 * t
        + 26919751252292573596093136298210612914591 * t^2
        + 1804364854438703581174612825476729050 * t^3
        + 70278537259272429532107616687255 * t^4
        + 1751912406661589905773634440 * t^5
        + 28966442603001148137368 * t^6
        + 317404255986888000 * t^7
        + 2220346369320 * t^8
        + 8985520 * t^9
        + 16 * t^10 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
      dsimp [q, t]
      ring
    have hpos : (0 : ℤ) < 811797615466194180662778602269600349401367040
        + 177926819983810665985021129328254061573360040 * t
        + 26919751252292573596093136298210612914591 * t^2
        + 1804364854438703581174612825476729050 * t^3
        + 70278537259272429532107616687255 * t^4
        + 1751912406661589905773634440 * t^5
        + 28966442603001148137368 * t^6
        + 317404255986888000 * t^7
        + 2220346369320 * t^8
        + 8985520 * t^9
        + 16 * t^10 := by positivity
    omega
  have hi : 4^2 * (4 * ∏ i ∈ Finset.range 20, (y + i) + 1) < q^2 := by
    have hh : q^2 - 4^2 * (4 * ∏ i ∈ Finset.range 20, (y + i) + 1) =
        4992081500897720926956038914181768415057277055609
        + 711129056786986189270556031881913478215281250 * t
        + 44319335330746961308548825650199995859375 * t^2
        + 1578337967211887236742496088697418750 * t^3
        + 35130698568940438767807952065625 * t^4
        + 500441758434420244253000000 * t^5
        + 4455539662533906450000 * t^6
        + 22667782535900000 * t^7
        + 50454025000 * t^8 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
      dsimp [q, t]
      ring
    have hpos : (0 : ℤ) < 4992081500897720926956038914181768415057277055609
        + 711129056786986189270556031881913478215281250 * t
        + 44319335330746961308548825650199995859375 * t^2
        + 1578337967211887236742496088697418750 * t^3
        + 35130698568940438767807952065625 * t^4
        + 500441758434420244253000000 * t^5
        + 4455539662533906450000 * t^6
        + 22667782535900000 * t^7
        + 50454025000 * t^8 := by positivity
    omega
  rw [h] at lo hi
  exact between_squares hq (by positivity) lo hi

private theorem length20_large (x y : ℕ) (hy : 56150 ≤ y) :
    x*(x+1) ≠ ∏ i ∈ Finset.range 20, (y+i) := by
  intro h
  have he : (2*x+1)^2 = 4 * (∏ j ∈ Finset.range 20, (y+j)) + 1 := by
    linear_combination 4*h
  have he' : (2*(x : ℤ)+1)^2 =
      4 * (∏ j ∈ Finset.range 20, ((y : ℤ) + j)) + 1 := by
    have hc := congrArg (fun n : ℕ => (n : ℤ)) he
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_prod] using hc
  have hiy : (56150 : ℤ) ≤ (y : ℤ) := Int.ofNat_le.mpr hy
  have hiz : (0 : ℤ) ≤ 2*(x : ℤ)+1 := by omega
  have he2 : 4^2 * (4 * (∏ j ∈ Finset.range 20, ((y : ℤ) + j)) + 1) =
      (4*(2*(x : ℤ)+1))^2 := by
    rw [← he']
    ring
  exact (long20 (y : ℤ) (2*(x : ℤ)+1) hiy hiz) he2


namespace SquareGap20

/-- Bit masks for products of two consecutive residues and starts of admissible blocks. -/
private structure Row where
  modulus : ℕ
  products : ℕ
  starts : ℕ

private def product20 (i : ℕ) : ℕ :=
  let t := (i + 2) * (i + 21)
  t * (t + 18) * (t + 34) * (t + 48) * (t + 60) * (t + 70) *
    (t + 78) * (t + 84) * (t + 88) * (t + 90)

private theorem product_eq (i : ℕ) :
    product20 i = ∏ j ∈ Finset.range 20, (i+2+j) := by
  simp only [product20, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  norm_num
  ring

private theorem product_mod (i p : ℕ) : product20 (i%p) ≡ product20 i [MOD p] := by
  have h := Nat.mod_modEq i p
  have ht := (h.add_right 2).mul (h.add_right 21)
  exact ht
    |>.mul (ht.add_right 18)
    |>.mul (ht.add_right 34)
    |>.mul (ht.add_right 48)
    |>.mul (ht.add_right 60)
    |>.mul (ht.add_right 70)
    |>.mul (ht.add_right 78)
    |>.mul (ht.add_right 84)
    |>.mul (ht.add_right 88)
    |>.mul (ht.add_right 90)

private def valid (r : Row) : Bool := decide (
  0 < r.modulus ∧ 56148 ≤ r.modulus * 2^10 ∧
  (∀ a : Fin r.modulus, r.products.testBit ((a.val * (a.val+1)) % r.modulus) = true) ∧
  (∀ b : Fin r.modulus, r.products.testBit (product20 b.val % r.modulus) = true →
    r.starts.testBit b.val = true))

/-- Repeat a modulus-wide mask by doubling the number of periods at each step. -/
private def spread (p mask : ℕ) : ℕ → ℕ
  | 0 => mask
  | n+1 =>
    let prev := spread p mask n
    prev ||| (prev <<< (p * 2^n))

private theorem spread_spec (p mask n i : ℕ) (hi : i < p * 2^n)
    (hb : mask.testBit (i%p) = true) : (spread p mask n).testBit i = true := by
  induction n generalizing i with
  | zero =>
    simp only [pow_zero, mul_one] at hi
    simpa [spread, Nat.mod_eq_of_lt hi] using hb
  | succ n ih =>
    simp only [spread, Nat.testBit_or, Bool.or_eq_true]
    by_cases hs : i < p * 2^n
    · exact Or.inl (ih i hs hb)
    · right
      have hle : p * 2^n ≤ i := Nat.le_of_not_gt hs
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
      have hj : j < p*2^n := by
        rw [pow_succ, ← mul_assoc] at hi
        omega
      have hjb : mask.testBit (j % p) = true := by
        simpa [Nat.add_mod] using hb
      simpa [Nat.testBit_shiftLeft] using ih j hj hjb

private theorem survives (r : Row) (v : valid r = true) (x i : ℕ) (hi : i < 56148)
    (he : x*(x+1) = product20 i) : (spread r.modulus r.starts 10).testBit i = true := by
  unfold valid at v
  obtain ⟨hp, hs, hx, hy⟩ := of_decide_eq_true v
  apply spread_spec _ _ _ _ (hi.trans_le hs)
  apply hy ⟨i%r.modulus, Nat.mod_lt _ hp⟩
  have h := hx ⟨x%r.modulus, Nat.mod_lt _ hp⟩
  have hm := Nat.mod_modEq x r.modulus
  have hm' : (x%r.modulus)*((x%r.modulus)+1) ≡ x*(x+1) [MOD r.modulus] := by gcongr
  have hres : ((x%r.modulus)*((x%r.modulus)+1)) % r.modulus =
      product20 (i%r.modulus) % r.modulus := by
    rw [he] at hm'
    exact hm'.trans (product_mod i r.modulus).symm
  simpa only [hres] using h

/-- For each modulus the kernel checks both masks, then intersects their periodic extensions. -/
private def masks : List Row := [
  ⟨241, 2016320541577261511057815350595397888355155527722402090303229870671969479, 3533693744794059327746883276514202008501802690373082849580760431890032849⟩,
  ⟨181, 2135929942599257807844726975876668817718875106460376015, 3064990925783104239938583721036620360137431629817739923⟩,
  ⟨281, 999973091928072901782544491478091005214731693242448915099441004536032734058976016855, 3885336883805495273289777136984524084780583178060140047902207562173000856596559010016⟩,
  ⟨271, 2345159625680702586034687550873620073855309943205155381576719402094586425593495127, 1897136319704938603454159320243974465508714094857988957364562973311975476175175961⟩,
  ⟨199, 584640039871575907259712622773303452221601427245709766293967, 401734287382384440836704850336637660906722380937754907560107⟩,
  ⟨277, 195731213495481918315344753768515633051302418049471690523448542115513119857471280365, 121416740914604076738385848687198431571315385720812766853721771704059816630046098055⟩,
  ⟨179, 300874358051608424592600241850417668575326487904377055, 383123628076877657163223293579557774796643638512047593⟩,
  ⟨163, 10916248844194846769827384150514762776719507846501, 11692012591758932526366621537142102204974320111243⟩,
  ⟨193, 9766529076493303659860589916951168180098997608942440484965, 6277096558415560265205016102363173962109597483828063837346⟩,
  ⟨263, 5100242742100277221771443887282080947819701438817418004478588493064658016703325, 7410688882055474342005448591754102288885288796617999864636833975994615920288837⟩,
  ⟨137, 81845935821653842969725545771845220799061, 174224530444021509124018282766068209540352⟩,
  ⟨97, 101318144299900432695747260741, 158456298349786943587575131346⟩,
  ⟨167, 15296831994618456084249754975427437934228568396261, 93536051675005668055988998895623819350686058792179⟩]

private def combine : List Row → ℕ
  | [] => 2^56148 - 1
  | r::rs => (spread r.modulus r.starts 10) &&& combine rs

private theorem surviving_bit (rs : List Row) (hv : rs.all valid = true)
    (x i : ℕ) (hi : i < 56148) (he : x*(x+1) = product20 i) :
    (combine rs).testBit i = true := by
  induction rs with
  | nil => simp only [combine, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact hi
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hv
    simp only [combine, Nat.testBit_and, Bool.and_eq_true]
    exact ⟨survives r hv.1 x i hi he, ih hv.2⟩

private theorem rows_checked : masks.all valid = true := by decide +kernel

private theorem intersection_empty : combine masks = 0 := by decide +kernel

theorem finite_length20 (x y : ℕ) (hy : 1 < y) (ht : y < 56150) :
    x*(x+1) ≠ ∏ j ∈ Finset.range 20, (y+j) := by
  intro he
  have he' : x*(x+1) = product20 (y-2) := by
    rw [product_eq, Nat.sub_add_cancel (show 2 ≤ y by omega)]
    exact he
  have h := surviving_bit masks rows_checked x (y-2) (by omega) he'
  simp only [intersection_empty, Nat.zero_testBit, Bool.false_eq_true] at h

end SquareGap20

/-- Two consecutive integers never have the same product as twenty consecutive integers starting above one. -/
theorem length20 (x y : ℕ) (hy : 1 < y) :
    x*(x+1) ≠ ∏ j ∈ Finset.range 20, (y+j) := by
  by_cases ht : y < 56150
  · exact SquareGap20.finite_length20 x y hy ht
  · exact length20_large x y (by omega)

/-- For prime modulus p congruent to 2 modulo 3, a consecutive
block beginning at 1 or 2 modulo p and ending at -1 modulo p cannot be a product of two consecutive
integers. -/
theorem wilson_obstruction (p x y s : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 2) (hs : s = 1 ∨ s = 2) (hy : y ≡ s [MOD p]) :
    x*(x+1) ≠ ∏ i ∈ Finset.range (p-s), (y+i) := by
  intro h
  let : Fact p.Prime := ⟨hp⟩
  have hy' := (ZMod.natCast_eq_natCast_iff y s p).mpr hy
  have hh : (x : ZMod p) * ((x : ZMod p) + 1) =
      ∏ i ∈ Finset.range (p-s), ((y : ZMod p) + i) := by
    have hcast := congrArg (fun n : ℕ => (n : ZMod p)) h
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_prod] using hcast
  have hpw : (∏ i ∈ Finset.range (p-s), ((y : ZMod p) + i)) = -1 := by
    rw [hy']
    suffices hg : (∏ i ∈ Finset.range (p-s), ((s : ZMod p) + i)) =
        ((p-1).factorial : ZMod p) by
      exact hg.trans (ZMod.wilsons_lemma p)
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
    simp only [Nat.cast_add, Nat.cast_one]
    rcases hs with rfl | rfl
    · apply Finset.prod_congr rfl
      intro j _
      simp only [Nat.cast_one, add_comm]
    · rw [show p - 1 = (p-2)+1 by omega, Finset.prod_range_succ']
      simp only [Nat.cast_zero, zero_add, mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      apply Finset.prod_congr rfl
      intro j _
      ring
  let a : ZMod p := x
  have ha : a^2+a+1=0 := by
    have hx : a*(a+1) = -1 := hh.trans hpw
    linear_combination hx
  have h3 : a^3 = 1 := by linear_combination (a-1)*ha
  have hn : a ≠ 0 := by
    intro hz
    simp [hz] at ha
  have hf := ZMod.pow_card_sub_one_eq_one hn
  have he : p-1 = 3*((p-1)/3)+1 := by omega
  conv at hf => lhs; congr; rfl; rw [he]
  simp [pow_add, pow_mul, h3] at hf
  rw [hf] at ha
  have hc : ((3:ℕ) : ZMod p) = 0 := by norm_num at ha ⊢; exact ha
  have hd := (ZMod.natCast_eq_zero_iff 3 p).mp hc
  have := Nat.le_of_dvd (by decide : 0 < 3) hd
  omega

/-- Odd block lengths after excluding the Wilson residue. -/
def H1 : Prop := ∀ k : ℕ, 4 ≤ k → Odd k → ∀ x y : ℕ, 1 < x → 1 < y →
    ¬ ((k+2).Prime ∧ (k+2)%3 = 2 ∧ y ≡ 2 [MOD k+2]) →
    x*(x+1) ≠ ∏ i ∈ Finset.range k, (y+i)

/-- The even case after the explicit complete-length and Wilson exclusions. -/
def H2 : Prop := ∀ k : ℕ, 4 ≤ k → Even k → k ∉ ({4,6,8,12,16,20} : Finset ℕ) →
    ∀ x y : ℕ, 1 < x → 1 < y →
      ¬ ((k+1).Prime ∧ (k+1)%3 = 2 ∧ y ≡ 1 [MOD k+1]) →
      x*(x+1) ≠ ∏ i ∈ Finset.range k, (y+i)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a064224.main := by
  intro hodd heven k hk x y hx hy
  by_cases ho : Odd k
  · by_cases hmod : (k+2).Prime ∧ (k+2)%3 = 2 ∧ y ≡ 2 [MOD k+2]
    · simpa using wilson_obstruction (k+2) x y 2 hmod.1 (by omega) hmod.2.1 (Or.inr rfl) hmod.2.2
    · exact hodd k hk ho x y hx hy hmod
  by_cases small : k ∈ ({4,6,8,12,16,20} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at small
    rcases small with h | h | h | h | h | h <;> subst k
    · exact length4 x y hx
    · exact length6 x y hy
    · exact length8 x y hy
    · exact length12 x y hy
    · exact length16 x y hy
    · exact length20 x y hy
  by_cases hmod : (k+1).Prime ∧ (k+1)%3 = 2 ∧ y ≡ 1 [MOD k+1]
  · simpa using wilson_obstruction (k+1) x y 1 hmod.1 (by omega) hmod.2.1 (Or.inl rfl) hmod.2.2
  exact heven k hk (Nat.not_odd_iff_even.mp ho) small x y hx hy hmod

/-- The remaining odd and even assertions are jointly equivalent to the original. -/
theorem residual_iff : (type_of% @OMA.S_oeis_a064224.main) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    refine ⟨fun k hk _ x y hx hy _ => h k hk x y hx hy, fun k hk _ _ x y hx hy _ => h k hk x y hx hy⟩
  · rintro ⟨h1,h2⟩
    exact main h1 h2

end OMA.R_oeis_a064224_R2
