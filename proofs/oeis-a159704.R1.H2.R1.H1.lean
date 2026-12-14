import OMAReductions.R_oeis_a159704_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a159704_R1_H2_R1_H1

theorem w (m p q : ℕ) (h1 : p < q := by norm_num) (h2 : p + q = 2 * m := by norm_num)
    (h3 : p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19 := by norm_num)
    (h4 : q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19 := by norm_num) (h5 : p % 30 ≠ q % 30 := by norm_num)
    (h6 : p.Prime := by norm_num) (h7 : (p + 4).Prime := by norm_num) (h8 : q.Prime := by norm_num)
    (h9 : (q + 4).Prime := by norm_num) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧
      (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧
      (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧
      p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨p, q, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5572 : ∀ m : ℕ, 5572 ≤ m → m ≤ 6071 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · omega
  · omega
  · exact w 5575 37 11113
  · omega
  · omega
  · exact w 5578 1609 9547
  · omega
  · omega
  · exact w 5581 79 11083
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5590 7 11173
  · omega
  · omega
  · exact w 5593 457 10729
  · omega
  · omega
  · exact w 5596 19 11173
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5605 37 11173
  · omega
  · omega
  · exact w 5608 487 10729
  · omega
  · omega
  · exact w 5611 109 11113
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5620 67 11173
  · omega
  · omega
  · exact w 5623 7 11239
  · omega
  · omega
  · exact w 5626 13 11239
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5635 13 11257
  · omega
  · omega
  · exact w 5638 19 11257
  · omega
  · omega
  · exact w 5641 43 11239
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5650 43 11257
  · omega
  · omega
  · exact w 5653 67 11239
  · omega
  · omega
  · exact w 5656 229 11083
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5665 13 11317
  · omega
  · omega
  · exact w 5668 19 11317
  · omega
  · omega
  · exact w 5671 103 11239
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5680 43 11317
  · omega
  · omega
  · exact w 5683 109 11257
  · omega
  · omega
  · exact w 5686 643 10729
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5695 277 11113
  · omega
  · omega
  · exact w 5698 79 11317
  · omega
  · omega
  · exact w 5701 163 11239
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5710 103 11317
  · omega
  · omega
  · exact w 5713 109 11317
  · omega
  · omega
  · exact w 5716 193 11239
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5725 7 11443
  · omega
  · omega
  · exact w 5728 769 10687
  · omega
  · omega
  · exact w 5731 19 11443
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5740 13 11467
  · omega
  · omega
  · exact w 5743 19 11467
  · omega
  · omega
  · exact w 5746 379 11113
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5755 43 11467
  · omega
  · omega
  · exact w 5758 277 11239
  · omega
  · omega
  · exact w 5761 79 11443
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5770 97 11443
  · omega
  · omega
  · exact w 5773 79 11467
  · omega
  · omega
  · exact w 5776 109 11443
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5785 103 11467
  · omega
  · omega
  · exact w 5788 109 11467
  · omega
  · omega
  · exact w 5791 499 11083
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5800 7 11593
  · omega
  · omega
  · exact w 5803 349 11257
  · omega
  · omega
  · exact w 5806 19 11593
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5815 13 11617
  · omega
  · omega
  · exact w 5818 19 11617
  · omega
  · omega
  · exact w 5821 1213 10429
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5830 43 11617
  · omega
  · omega
  · exact w 5833 349 11317
  · omega
  · omega
  · exact w 5836 79 11593
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5845 13 11677
  · omega
  · omega
  · exact w 5848 19 11677
  · omega
  · omega
  · exact w 5851 109 11593
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5860 43 11677
  · omega
  · omega
  · exact w 5863 109 11617
  · omega
  · omega
  · exact w 5866 1279 10453
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5875 307 11443
  · omega
  · omega
  · exact w 5878 79 11677
  · omega
  · omega
  · exact w 5881 1303 10459
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5890 103 11677
  · omega
  · omega
  · exact w 5893 7 11779
  · omega
  · omega
  · exact w 5896 13 11779
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5905 193 11617
  · omega
  · omega
  · exact w 5908 37 11779
  · omega
  · omega
  · exact w 5911 43 11779
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5920 13 11827
  · omega
  · omega
  · exact w 5923 19 11827
  · omega
  · omega
  · exact w 5926 613 11239
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5935 7 11863
  · omega
  · omega
  · exact w 5938 97 11779
  · omega
  · omega
  · exact w 5941 19 11863
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5950 37 11863
  · omega
  · omega
  · exact w 5953 79 11827
  · omega
  · omega
  · exact w 5956 673 11239
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5965 7 11923
  · omega
  · omega
  · exact w 5968 109 11827
  · omega
  · omega
  · exact w 5971 19 11923
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5980 37 11923
  · omega
  · omega
  · exact w 5983 349 11617
  · omega
  · omega
  · exact w 5986 109 11863
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 5995 67 11923
  · omega
  · omega
  · exact w 5998 379 11617
  · omega
  · omega
  · exact w 6001 79 11923
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6010 13 12007
  · omega
  · omega
  · exact w 6013 19 12007
  · omega
  · omega
  · exact w 6016 109 11923
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6025 13 12037
  · omega
  · omega
  · exact w 6028 19 12037
  · omega
  · omega
  · exact w 6031 823 11239
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6040 43 12037
  · omega
  · omega
  · exact w 6043 79 12007
  · omega
  · omega
  · exact w 6046 229 11863
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6055 13 12097
  · omega
  · omega
  · exact w 6058 7 12109
  · omega
  · omega
  · exact w 6061 13 12109
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6070 43 12097
  · omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6072 : ∀ m : ℕ, 6072 ≤ m → m ≤ 6571 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · exact w 6073 37 12109
  · omega
  · omega
  · exact w 6076 43 12109
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6085 13 12157
  · omega
  · omega
  · exact w 6088 19 12157
  · omega
  · omega
  · exact w 6091 739 11443
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6100 43 12157
  · omega
  · omega
  · exact w 6103 97 12109
  · omega
  · omega
  · exact w 6106 103 12109
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6115 193 12037
  · omega
  · omega
  · exact w 6118 79 12157
  · omega
  · omega
  · exact w 6121 379 11863
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6130 103 12157
  · omega
  · omega
  · exact w 6133 109 12157
  · omega
  · omega
  · exact w 6136 163 12109
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6145 13 12277
  · omega
  · omega
  · exact w 6148 19 12277
  · omega
  · omega
  · exact w 6151 193 12109
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6160 43 12277
  · omega
  · omega
  · exact w 6163 229 12097
  · omega
  · omega
  · exact w 6166 223 12109
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6175 7 12343
  · omega
  · omega
  · exact w 6178 79 12277
  · omega
  · omega
  · exact w 6181 19 12343
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6190 7 12373
  · omega
  · omega
  · exact w 6193 109 12277
  · omega
  · omega
  · exact w 6196 19 12373
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6205 37 12373
  · omega
  · omega
  · exact w 6208 7 12409
  · omega
  · omega
  · exact w 6211 13 12409
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6220 7 12433
  · omega
  · omega
  · exact w 6223 37 12409
  · omega
  · omega
  · exact w 6226 19 12433
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6235 37 12433
  · omega
  · omega
  · exact w 6238 67 12409
  · omega
  · omega
  · exact w 6241 109 12373
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6250 13 12487
  · omega
  · omega
  · exact w 6253 19 12487
  · omega
  · omega
  · exact w 6256 79 12433
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6265 43 12487
  · omega
  · omega
  · exact w 6268 127 12409
  · omega
  · omega
  · exact w 6271 109 12433
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6280 127 12433
  · omega
  · omega
  · exact w 6283 79 12487
  · omega
  · omega
  · exact w 6286 163 12409
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6295 103 12487
  · omega
  · omega
  · exact w 6298 109 12487
  · omega
  · omega
  · exact w 6301 193 12409
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6310 277 12343
  · omega
  · omega
  · exact w 6313 349 12277
  · omega
  · omega
  · exact w 6316 223 12409
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6325 13 12637
  · omega
  · omega
  · exact w 6328 19 12637
  · omega
  · omega
  · exact w 6331 229 12433
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6340 43 12637
  · omega
  · omega
  · exact w 6343 277 12409
  · omega
  · omega
  · exact w 6346 349 12343
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6355 223 12487
  · omega
  · omega
  · exact w 6358 79 12637
  · omega
  · omega
  · exact w 6361 313 12409
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6370 103 12637
  · omega
  · omega
  · exact w 6373 7 12739
  · omega
  · omega
  · exact w 6376 13 12739
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6385 397 12373
  · omega
  · omega
  · exact w 6388 37 12739
  · omega
  · omega
  · exact w 6391 43 12739
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6400 163 12637
  · omega
  · omega
  · exact w 6403 67 12739
  · omega
  · omega
  · exact w 6406 379 12433
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6415 193 12637
  · omega
  · omega
  · exact w 6418 97 12739
  · omega
  · omega
  · exact w 6421 103 12739
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6430 223 12637
  · omega
  · omega
  · exact w 6433 127 12739
  · omega
  · omega
  · exact w 6436 439 12433
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6445 457 12433
  · omega
  · omega
  · exact w 6448 7 12889
  · omega
  · omega
  · exact w 6451 13 12889
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6460 13 12907
  · omega
  · omega
  · exact w 6463 7 12919
  · omega
  · omega
  · exact w 6466 13 12919
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6475 43 12907
  · omega
  · omega
  · exact w 6478 37 12919
  · omega
  · omega
  · exact w 6481 43 12919
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6490 823 12157
  · omega
  · omega
  · exact w 6493 7 12979
  · omega
  · omega
  · exact w 6496 13 12979
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6505 7 13003
  · omega
  · omega
  · exact w 6508 37 12979
  · omega
  · omega
  · exact w 6511 19 13003
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6520 7 13033
  · omega
  · omega
  · exact w 6523 67 12979
  · omega
  · omega
  · exact w 6526 19 13033
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6535 37 13033
  · omega
  · omega
  · exact w 6538 97 12979
  · omega
  · omega
  · exact w 6541 79 13003
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6550 67 13033
  · omega
  · omega
  · exact w 6553 7 13099
  · omega
  · omega
  · exact w 6556 13 13099
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6565 97 13033
  · omega
  · omega
  · exact w 6568 37 13099
  · omega
  · omega
  · exact w 6571 43 13099
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6572 : ∀ m : ℕ, 6572 ≤ m → m ≤ 7071 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6580 13 13147
  · omega
  · omega
  · exact w 6583 7 13159
  · omega
  · omega
  · exact w 6586 13 13159
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6595 7 13183
  · omega
  · omega
  · exact w 6598 37 13159
  · omega
  · omega
  · exact w 6601 19 13183
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6610 37 13183
  · omega
  · omega
  · exact w 6613 67 13159
  · omega
  · omega
  · exact w 6616 229 13003
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6625 67 13183
  · omega
  · omega
  · exact w 6628 97 13159
  · omega
  · omega
  · exact w 6631 79 13183
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6640 97 13183
  · omega
  · omega
  · exact w 6643 127 13159
  · omega
  · omega
  · exact w 6646 109 13183
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6655 127 13183
  · omega
  · omega
  · exact w 6658 7 13309
  · omega
  · omega
  · exact w 6661 13 13309
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6670 13 13327
  · omega
  · omega
  · exact w 6673 19 13327
  · omega
  · omega
  · exact w 6676 43 13309
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6685 43 13327
  · omega
  · omega
  · exact w 6688 67 13309
  · omega
  · omega
  · exact w 6691 223 13159
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6700 397 13003
  · omega
  · omega
  · exact w 6703 79 13327
  · omega
  · omega
  · exact w 6706 103 13309
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6715 13 13417
  · omega
  · omega
  · exact w 6718 19 13417
  · omega
  · omega
  · exact w 6721 439 13003
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6730 43 13417
  · omega
  · omega
  · exact w 6733 307 13159
  · omega
  · omega
  · exact w 6736 163 13309
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6745 163 13327
  · omega
  · omega
  · exact w 6748 79 13417
  · omega
  · omega
  · exact w 6751 193 13309
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6760 103 13417
  · omega
  · omega
  · exact w 6763 109 13417
  · omega
  · omega
  · exact w 6766 223 13309
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6775 223 13327
  · omega
  · omega
  · exact w 6778 229 13327
  · omega
  · omega
  · exact w 6781 379 13183
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6790 163 13417
  · omega
  · omega
  · exact w 6793 277 13309
  · omega
  · omega
  · exact w 6796 613 12979
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6805 193 13417
  · omega
  · omega
  · exact w 6808 307 13309
  · omega
  · omega
  · exact w 6811 313 13309
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6820 223 13417
  · omega
  · omega
  · exact w 6823 229 13417
  · omega
  · omega
  · exact w 6826 673 12979
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6835 487 13183
  · omega
  · omega
  · exact w 6838 349 13327
  · omega
  · omega
  · exact w 6841 499 13183
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6850 7 13693
  · omega
  · omega
  · exact w 6853 19 13687
  · omega
  · omega
  · exact w 6856 19 13693
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6865 37 13693
  · omega
  · omega
  · exact w 6868 757 12979
  · omega
  · omega
  · exact w 6871 643 13099
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6880 67 13693
  · omega
  · omega
  · exact w 6883 7 13759
  · omega
  · omega
  · exact w 6886 13 13759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6895 97 13693
  · omega
  · omega
  · exact w 6898 37 13759
  · omega
  · omega
  · exact w 6901 43 13759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6910 127 13693
  · omega
  · omega
  · exact w 6913 67 13759
  · omega
  · omega
  · exact w 6916 673 13159
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6925 163 13687
  · omega
  · omega
  · exact w 6928 97 13759
  · omega
  · omega
  · exact w 6931 103 13759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6940 7 13873
  · omega
  · omega
  · exact w 6943 7 13879
  · omega
  · omega
  · exact w 6946 13 13879
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6955 7 13903
  · omega
  · omega
  · exact w 6958 37 13879
  · omega
  · omega
  · exact w 6961 19 13903
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6970 37 13903
  · omega
  · omega
  · exact w 6973 67 13879
  · omega
  · omega
  · exact w 6976 79 13873
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 6985 7 13963
  · omega
  · omega
  · exact w 6988 97 13879
  · omega
  · omega
  · exact w 6991 19 13963
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7000 37 13963
  · omega
  · omega
  · exact w 7003 127 13879
  · omega
  · omega
  · exact w 7006 109 13903
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7015 67 13963
  · omega
  · omega
  · exact w 7018 7 14029
  · omega
  · omega
  · exact w 7021 13 14029
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7030 97 13963
  · omega
  · omega
  · exact w 7033 37 14029
  · omega
  · omega
  · exact w 7036 43 14029
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7045 7 14083
  · omega
  · omega
  · exact w 7048 67 14029
  · omega
  · omega
  · exact w 7051 19 14083
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7060 37 14083
  · omega
  · omega
  · exact w 7063 97 14029
  · omega
  · omega
  · exact w 7066 103 14029
  · omega
  · omega
  · omega
  · omega
  · omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7072 : ∀ m : ℕ, 7072 ≤ m → m ≤ 7571 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · omega
  · omega
  · exact w 7075 67 14083
  · omega
  · omega
  · exact w 7078 7 14149
  · omega
  · omega
  · exact w 7081 13 14149
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7090 7 14173
  · omega
  · omega
  · exact w 7093 37 14149
  · omega
  · omega
  · exact w 7096 19 14173
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7105 37 14173
  · omega
  · omega
  · exact w 7108 67 14149
  · omega
  · omega
  · exact w 7111 193 14029
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7120 67 14173
  · omega
  · omega
  · exact w 7123 97 14149
  · omega
  · omega
  · exact w 7126 79 14173
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7135 97 14173
  · omega
  · omega
  · exact w 7138 127 14149
  · omega
  · omega
  · exact w 7141 109 14173
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7150 127 14173
  · omega
  · omega
  · exact w 7153 277 14029
  · omega
  · omega
  · exact w 7156 163 14149
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7165 7 14323
  · omega
  · omega
  · exact w 7168 307 14029
  · omega
  · omega
  · exact w 7171 19 14323
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7180 37 14323
  · omega
  · omega
  · exact w 7183 487 13879
  · omega
  · omega
  · exact w 7186 223 14149
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7195 67 14323
  · omega
  · omega
  · exact w 7198 1087 13309
  · omega
  · omega
  · exact w 7201 79 14323
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7210 13 14407
  · omega
  · omega
  · exact w 7213 7 14419
  · omega
  · omega
  · exact w 7216 13 14419
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7225 43 14407
  · omega
  · omega
  · exact w 7228 37 14419
  · omega
  · omega
  · exact w 7231 43 14419
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7240 307 14173
  · omega
  · omega
  · exact w 7243 67 14419
  · omega
  · omega
  · exact w 7246 463 14029
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7255 103 14407
  · omega
  · omega
  · exact w 7258 97 14419
  · omega
  · omega
  · exact w 7261 103 14419
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7270 7 14533
  · omega
  · omega
  · exact w 7273 127 14419
  · omega
  · omega
  · exact w 7276 19 14533
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7285 13 14557
  · omega
  · omega
  · exact w 7288 19 14557
  · omega
  · omega
  · exact w 7291 163 14419
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7300 43 14557
  · omega
  · omega
  · exact w 7303 457 14149
  · omega
  · omega
  · exact w 7306 79 14533
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7315 97 14533
  · omega
  · omega
  · exact w 7318 7 14629
  · omega
  · omega
  · exact w 7321 13 14629
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7330 7 14653
  · omega
  · omega
  · exact w 7333 37 14629
  · omega
  · omega
  · exact w 7336 19 14653
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7345 37 14653
  · omega
  · omega
  · exact w 7348 67 14629
  · omega
  · omega
  · exact w 7351 379 14323
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7360 7 14713
  · omega
  · omega
  · exact w 7363 97 14629
  · omega
  · omega
  · exact w 7366 19 14713
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7375 13 14737
  · omega
  · omega
  · exact w 7378 19 14737
  · omega
  · omega
  · exact w 7381 109 14653
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7390 13 14767
  · omega
  · omega
  · exact w 7393 7 14779
  · omega
  · omega
  · exact w 7396 13 14779
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7405 43 14767
  · omega
  · omega
  · exact w 7408 37 14779
  · omega
  · omega
  · exact w 7411 43 14779
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7420 13 14827
  · omega
  · omega
  · exact w 7423 19 14827
  · omega
  · omega
  · exact w 7426 223 14629
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7435 43 14827
  · omega
  · omega
  · exact w 7438 97 14779
  · omega
  · omega
  · exact w 7441 103 14779
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7450 13 14887
  · omega
  · omega
  · exact w 7453 19 14887
  · omega
  · omega
  · exact w 7456 379 14533
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7465 43 14887
  · omega
  · omega
  · exact w 7468 109 14827
  · omega
  · omega
  · exact w 7471 163 14779
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7480 13 14947
  · omega
  · omega
  · exact w 7483 19 14947
  · omega
  · omega
  · exact w 7486 193 14779
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7495 43 14947
  · omega
  · omega
  · exact w 7498 109 14887
  · omega
  · omega
  · exact w 7501 223 14779
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7510 7 15013
  · omega
  · omega
  · exact w 7513 79 14947
  · omega
  · omega
  · exact w 7516 19 15013
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7525 37 15013
  · omega
  · omega
  · exact w 7528 109 14947
  · omega
  · omega
  · exact w 7531 349 14713
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7540 7 15073
  · omega
  · omega
  · exact w 7543 307 14779
  · omega
  · omega
  · exact w 7546 19 15073
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7555 37 15073
  · omega
  · omega
  · exact w 7558 229 14887
  · omega
  · omega
  · exact w 7561 109 15013
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7570 67 15073
  · omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7572 : ∀ m : ℕ, 7572 ≤ m → m ≤ 8071 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · exact w 7573 379 14767
  · omega
  · omega
  · exact w 7576 79 15073
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7585 97 15073
  · omega
  · omega
  · exact w 7588 229 14947
  · omega
  · omega
  · exact w 7591 109 15073
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7600 127 15073
  · omega
  · omega
  · exact w 7603 379 14827
  · omega
  · omega
  · exact w 7606 499 14713
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7615 463 14767
  · omega
  · omega
  · exact w 7618 349 14887
  · omega
  · omega
  · exact w 7621 229 15013
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7630 313 14947
  · omega
  · omega
  · exact w 7633 7 15259
  · omega
  · omega
  · exact w 7636 13 15259
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7645 277 15013
  · omega
  · omega
  · exact w 7648 37 15259
  · omega
  · omega
  · exact w 7651 43 15259
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7660 307 15013
  · omega
  · omega
  · exact w 7663 67 15259
  · omega
  · omega
  · exact w 7666 1009 14323
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7675 277 15073
  · omega
  · omega
  · exact w 7678 97 15259
  · omega
  · omega
  · exact w 7681 103 15259
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7690 7 15373
  · omega
  · omega
  · exact w 7693 127 15259
  · omega
  · omega
  · exact w 7696 19 15373
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7705 37 15373
  · omega
  · omega
  · exact w 7708 859 14557
  · omega
  · omega
  · exact w 7711 163 15259
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7720 67 15373
  · omega
  · omega
  · exact w 7723 7 15439
  · omega
  · omega
  · exact w 7726 13 15439
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7735 97 15373
  · omega
  · omega
  · exact w 7738 37 15439
  · omega
  · omega
  · exact w 7741 43 15439
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7750 7 15493
  · omega
  · omega
  · exact w 7753 67 15439
  · omega
  · omega
  · exact w 7756 19 15493
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7765 37 15493
  · omega
  · omega
  · exact w 7768 97 15439
  · omega
  · omega
  · exact w 7771 103 15439
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7780 67 15493
  · omega
  · omega
  · exact w 7783 127 15439
  · omega
  · omega
  · exact w 7786 79 15493
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7795 97 15493
  · omega
  · omega
  · exact w 7798 769 14827
  · omega
  · omega
  · exact w 7801 109 15493
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7810 127 15493
  · omega
  · omega
  · exact w 7813 739 14887
  · omega
  · omega
  · exact w 7816 193 15439
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7825 7 15643
  · omega
  · omega
  · exact w 7828 397 15259
  · omega
  · omega
  · exact w 7831 19 15643
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7840 13 15667
  · omega
  · omega
  · exact w 7843 7 15679
  · omega
  · omega
  · exact w 7846 13 15679
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7855 43 15667
  · omega
  · omega
  · exact w 7858 37 15679
  · omega
  · omega
  · exact w 7861 43 15679
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7870 7 15733
  · omega
  · omega
  · exact w 7873 19 15727
  · omega
  · omega
  · exact w 7876 19 15733
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7885 37 15733
  · omega
  · omega
  · exact w 7888 97 15679
  · omega
  · omega
  · exact w 7891 103 15679
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7900 13 15787
  · omega
  · omega
  · exact w 7903 19 15787
  · omega
  · omega
  · exact w 7906 79 15733
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7915 43 15787
  · omega
  · omega
  · exact w 7918 109 15727
  · omega
  · omega
  · exact w 7921 109 15733
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7930 127 15733
  · omega
  · omega
  · exact w 7933 79 15787
  · omega
  · omega
  · exact w 7936 193 15679
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7945 13 15877
  · omega
  · omega
  · exact w 7948 19 15877
  · omega
  · omega
  · exact w 7951 223 15679
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7960 43 15877
  · omega
  · omega
  · exact w 7963 7 15919
  · omega
  · omega
  · exact w 7966 13 15919
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7975 163 15787
  · omega
  · omega
  · exact w 7978 37 15919
  · omega
  · omega
  · exact w 7981 43 15919
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 7990 103 15877
  · omega
  · omega
  · exact w 7993 67 15919
  · omega
  · omega
  · exact w 7996 313 15679
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8005 223 15787
  · omega
  · omega
  · exact w 8008 97 15919
  · omega
  · omega
  · exact w 8011 103 15919
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8020 163 15877
  · omega
  · omega
  · exact w 8023 127 15919
  · omega
  · omega
  · exact w 8026 613 15439
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8035 7 16063
  · omega
  · omega
  · exact w 8038 7 16069
  · omega
  · omega
  · exact w 8041 13 16069
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8050 13 16087
  · omega
  · omega
  · exact w 8053 19 16087
  · omega
  · omega
  · exact w 8056 43 16069
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8065 43 16087
  · omega
  · omega
  · exact w 8068 67 16069
  · omega
  · omega
  · exact w 8071 79 16063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8072 : ∀ m : ℕ, 8072 ≤ m → m ≤ 8571 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8080 97 16063
  · omega
  · omega
  · exact w 8083 79 16087
  · omega
  · omega
  · exact w 8086 103 16069
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8095 7 16183
  · omega
  · omega
  · exact w 8098 7 16189
  · omega
  · omega
  · exact w 8101 13 16189
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8110 37 16183
  · omega
  · omega
  · exact w 8113 37 16189
  · omega
  · omega
  · exact w 8116 43 16189
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8125 67 16183
  · omega
  · omega
  · exact w 8128 7 16249
  · omega
  · omega
  · exact w 8131 13 16249
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8140 97 16183
  · omega
  · omega
  · exact w 8143 37 16249
  · omega
  · omega
  · exact w 8146 43 16249
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8155 127 16183
  · omega
  · omega
  · exact w 8158 67 16249
  · omega
  · omega
  · exact w 8161 643 15679
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8170 277 16063
  · omega
  · omega
  · exact w 8173 97 16249
  · omega
  · omega
  · exact w 8176 103 16249
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8185 307 16063
  · omega
  · omega
  · exact w 8188 127 16249
  · omega
  · omega
  · exact w 8191 193 16189
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8200 313 16087
  · omega
  · omega
  · exact w 8203 349 16057
  · omega
  · omega
  · exact w 8206 163 16249
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8215 13 16417
  · omega
  · omega
  · exact w 8218 19 16417
  · omega
  · omega
  · exact w 8221 193 16249
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8230 13 16447
  · omega
  · omega
  · exact w 8233 19 16447
  · omega
  · omega
  · exact w 8236 223 16249
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8245 13 16477
  · omega
  · omega
  · exact w 8248 19 16477
  · omega
  · omega
  · exact w 8251 313 16189
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8260 43 16477
  · omega
  · omega
  · exact w 8263 79 16447
  · omega
  · omega
  · exact w 8266 349 16183
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8275 103 16447
  · omega
  · omega
  · exact w 8278 79 16477
  · omega
  · omega
  · exact w 8281 313 16249
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8290 103 16477
  · omega
  · omega
  · exact w 8293 109 16477
  · omega
  · omega
  · exact w 8296 673 15919
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8305 7 16603
  · omega
  · omega
  · exact w 8308 739 15877
  · omega
  · omega
  · exact w 8311 19 16603
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8320 37 16603
  · omega
  · omega
  · exact w 8323 229 16417
  · omega
  · omega
  · exact w 8326 463 16189
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8335 13 16657
  · omega
  · omega
  · exact w 8338 19 16657
  · omega
  · omega
  · exact w 8341 79 16603
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8350 43 16657
  · omega
  · omega
  · exact w 8353 7 16699
  · omega
  · omega
  · exact w 8356 13 16699
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8365 127 16603
  · omega
  · omega
  · exact w 8368 37 16699
  · omega
  · omega
  · exact w 8371 43 16699
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8380 103 16657
  · omega
  · omega
  · exact w 8383 7 16759
  · omega
  · omega
  · exact w 8386 13 16759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8395 313 16477
  · omega
  · omega
  · exact w 8398 37 16759
  · omega
  · omega
  · exact w 8401 43 16759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8410 163 16657
  · omega
  · omega
  · exact w 8413 67 16759
  · omega
  · omega
  · exact w 8416 229 16603
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8425 193 16657
  · omega
  · omega
  · exact w 8428 97 16759
  · omega
  · omega
  · exact w 8431 103 16759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8440 223 16657
  · omega
  · omega
  · exact w 8443 7 16879
  · omega
  · omega
  · exact w 8446 13 16879
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8455 307 16603
  · omega
  · omega
  · exact w 8458 37 16879
  · omega
  · omega
  · exact w 8461 43 16879
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8470 13 16927
  · omega
  · omega
  · exact w 8473 19 16927
  · omega
  · omega
  · exact w 8476 193 16759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8485 43 16927
  · omega
  · omega
  · exact w 8488 97 16879
  · omega
  · omega
  · exact w 8491 103 16879
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8500 397 16603
  · omega
  · omega
  · exact w 8503 79 16927
  · omega
  · omega
  · exact w 8506 313 16699
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8515 103 16927
  · omega
  · omega
  · exact w 8518 7 17029
  · omega
  · omega
  · exact w 8521 13 17029
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8530 457 16603
  · omega
  · omega
  · exact w 8533 37 17029
  · omega
  · omega
  · exact w 8536 43 17029
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8545 163 16927
  · omega
  · omega
  · exact w 8548 67 17029
  · omega
  · omega
  · exact w 8551 223 16879
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8560 193 16927
  · omega
  · omega
  · exact w 8563 97 17029
  · omega
  · omega
  · exact w 8566 103 17029
  · omega
  · omega
  · omega
  · omega
  · omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8572 : ∀ m : ℕ, 8572 ≤ m → m ≤ 9071 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · omega
  · omega
  · exact w 8575 223 16927
  · omega
  · omega
  · exact w 8578 127 17029
  · omega
  · omega
  · exact w 8581 463 16699
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8590 1093 16087
  · omega
  · omega
  · exact w 8593 307 16879
  · omega
  · omega
  · exact w 8596 163 17029
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8605 7 17203
  · omega
  · omega
  · exact w 8608 457 16759
  · omega
  · omega
  · exact w 8611 19 17203
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8620 37 17203
  · omega
  · omega
  · exact w 8623 487 16759
  · omega
  · omega
  · exact w 8626 223 17029
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8635 67 17203
  · omega
  · omega
  · exact w 8638 349 16927
  · omega
  · omega
  · exact w 8641 79 17203
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8650 97 17203
  · omega
  · omega
  · exact w 8653 277 17029
  · omega
  · omega
  · exact w 8656 109 17203
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8665 13 17317
  · omega
  · omega
  · exact w 8668 19 17317
  · omega
  · omega
  · exact w 8671 313 17029
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8680 43 17317
  · omega
  · omega
  · exact w 8683 439 16927
  · omega
  · omega
  · exact w 8686 613 16759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8695 7 17383
  · omega
  · omega
  · exact w 8698 7 17389
  · omega
  · omega
  · exact w 8701 13 17389
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8710 37 17383
  · omega
  · omega
  · exact w 8713 37 17389
  · omega
  · omega
  · exact w 8716 43 17389
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8725 67 17383
  · omega
  · omega
  · exact w 8728 67 17389
  · omega
  · omega
  · exact w 8731 79 17383
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8740 13 17467
  · omega
  · omega
  · exact w 8743 19 17467
  · omega
  · omega
  · exact w 8746 103 17389
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8755 43 17467
  · omega
  · omega
  · exact w 8758 127 17389
  · omega
  · omega
  · exact w 8761 643 16879
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8770 223 17317
  · omega
  · omega
  · exact w 8773 79 17467
  · omega
  · omega
  · exact w 8776 163 17389
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8785 103 17467
  · omega
  · omega
  · exact w 8788 7 17569
  · omega
  · omega
  · exact w 8791 13 17569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8800 397 17203
  · omega
  · omega
  · exact w 8803 37 17569
  · omega
  · omega
  · exact w 8806 43 17569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8815 7 17623
  · omega
  · omega
  · exact w 8818 67 17569
  · omega
  · omega
  · exact w 8821 19 17623
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8830 37 17623
  · omega
  · omega
  · exact w 8833 97 17569
  · omega
  · omega
  · exact w 8836 103 17569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8845 67 17623
  · omega
  · omega
  · exact w 8848 127 17569
  · omega
  · omega
  · exact w 8851 79 17623
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8860 97 17623
  · omega
  · omega
  · exact w 8863 967 16759
  · omega
  · omega
  · exact w 8866 109 17623
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8875 127 17623
  · omega
  · omega
  · exact w 8878 439 17317
  · omega
  · omega
  · exact w 8881 193 17569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8890 313 17467
  · omega
  · omega
  · exact w 8893 397 17389
  · omega
  · omega
  · exact w 8896 223 17569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8905 883 16927
  · omega
  · omega
  · exact w 8908 349 17467
  · omega
  · omega
  · exact w 8911 439 17383
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8920 457 17383
  · omega
  · omega
  · exact w 8923 277 17569
  · omega
  · omega
  · exact w 8926 229 17623
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8935 487 17383
  · omega
  · omega
  · exact w 8938 307 17569
  · omega
  · omega
  · exact w 8941 313 17569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8950 277 17623
  · omega
  · omega
  · exact w 8953 439 17467
  · omega
  · omega
  · exact w 8956 883 17029
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8965 307 17623
  · omega
  · omega
  · exact w 8968 907 17029
  · omega
  · omega
  · exact w 8971 739 17203
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8980 643 17317
  · omega
  · omega
  · exact w 8983 397 17569
  · omega
  · omega
  · exact w 8986 349 17623
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 8995 13 17977
  · omega
  · omega
  · exact w 8998 19 17977
  · omega
  · omega
  · exact w 9001 379 17623
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9010 43 17977
  · omega
  · omega
  · exact w 9013 457 17569
  · omega
  · omega
  · exact w 9016 463 17569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9025 7 18043
  · omega
  · omega
  · exact w 9028 79 17977
  · omega
  · omega
  · exact w 9031 19 18043
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9040 37 18043
  · omega
  · omega
  · exact w 9043 109 17977
  · omega
  · omega
  · exact w 9046 1213 16879
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9055 67 18043
  · omega
  · omega
  · exact w 9058 1087 17029
  · omega
  · omega
  · exact w 9061 79 18043
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9070 13 18127
  · omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C9072 : ∀ m : ℕ, 9072 ≤ m → m ≤ 9571 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · exact w 9073 19 18127
  · omega
  · omega
  · exact w 9076 109 18043
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9085 43 18127
  · omega
  · omega
  · exact w 9088 859 17317
  · omega
  · omega
  · exact w 9091 613 17569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9100 223 17977
  · omega
  · omega
  · exact w 9103 79 18127
  · omega
  · omega
  · exact w 9106 643 17569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9115 103 18127
  · omega
  · omega
  · exact w 9118 7 18229
  · omega
  · omega
  · exact w 9121 13 18229
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9130 7 18253
  · omega
  · omega
  · exact w 9133 37 18229
  · omega
  · omega
  · exact w 9136 19 18253
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9145 37 18253
  · omega
  · omega
  · exact w 9148 67 18229
  · omega
  · omega
  · exact w 9151 1423 16879
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9160 13 18307
  · omega
  · omega
  · exact w 9163 19 18307
  · omega
  · omega
  · exact w 9166 79 18253
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9175 43 18307
  · omega
  · omega
  · exact w 9178 127 18229
  · omega
  · omega
  · exact w 9181 109 18253
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9190 13 18367
  · omega
  · omega
  · exact w 9193 19 18367
  · omega
  · omega
  · exact w 9196 163 18229
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9205 13 18397
  · omega
  · omega
  · exact w 9208 19 18397
  · omega
  · omega
  · exact w 9211 193 18229
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9220 43 18397
  · omega
  · omega
  · exact w 9223 7 18439
  · omega
  · omega
  · exact w 9226 13 18439
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9235 13 18457
  · omega
  · omega
  · exact w 9238 19 18457
  · omega
  · omega
  · exact w 9241 43 18439
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9250 43 18457
  · omega
  · omega
  · exact w 9253 67 18439
  · omega
  · omega
  · exact w 9256 1483 17029
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9265 13 18517
  · omega
  · omega
  · exact w 9268 19 18517
  · omega
  · omega
  · exact w 9271 103 18439
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9280 43 18517
  · omega
  · omega
  · exact w 9283 109 18457
  · omega
  · omega
  · exact w 9286 1693 16879
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9295 7 18583
  · omega
  · omega
  · exact w 9298 79 18517
  · omega
  · omega
  · exact w 9301 19 18583
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9310 37 18583
  · omega
  · omega
  · exact w 9313 109 18517
  · omega
  · omega
  · exact w 9316 193 18439
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9325 67 18583
  · omega
  · omega
  · exact w 9328 349 18307
  · omega
  · omega
  · exact w 9331 79 18583
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9340 97 18583
  · omega
  · omega
  · exact w 9343 229 18457
  · omega
  · omega
  · exact w 9346 109 18583
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9355 127 18583
  · omega
  · omega
  · exact w 9358 277 18439
  · omega
  · omega
  · exact w 9361 1693 17029
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9370 223 18517
  · omega
  · omega
  · exact w 9373 229 18517
  · omega
  · omega
  · exact w 9376 313 18439
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9385 313 18457
  · omega
  · omega
  · exact w 9388 379 18397
  · omega
  · omega
  · exact w 9391 739 18043
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9400 7 18793
  · omega
  · omega
  · exact w 9403 349 18457
  · omega
  · omega
  · exact w 9406 19 18793
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9415 37 18793
  · omega
  · omega
  · exact w 9418 379 18457
  · omega
  · omega
  · exact w 9421 613 18229
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9430 67 18793
  · omega
  · omega
  · exact w 9433 349 18517
  · omega
  · omega
  · exact w 9436 79 18793
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9445 97 18793
  · omega
  · omega
  · exact w 9448 379 18517
  · omega
  · omega
  · exact w 9451 109 18793
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9460 7 18913
  · omega
  · omega
  · exact w 9463 487 18439
  · omega
  · omega
  · exact w 9466 19 18913
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9475 37 18913
  · omega
  · omega
  · exact w 9478 439 18517
  · omega
  · omega
  · exact w 9481 379 18583
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9490 67 18913
  · omega
  · omega
  · exact w 9493 757 18229
  · omega
  · omega
  · exact w 9496 79 18913
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9505 97 18913
  · omega
  · omega
  · exact w 9508 7 19009
  · omega
  · omega
  · exact w 9511 13 19009
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9520 127 18913
  · omega
  · omega
  · exact w 9523 37 19009
  · omega
  · omega
  · exact w 9526 43 19009
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9535 277 18793
  · omega
  · omega
  · exact w 9538 7 19069
  · omega
  · omega
  · exact w 9541 13 19069
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9550 307 18793
  · omega
  · omega
  · exact w 9553 37 19069
  · omega
  · omega
  · exact w 9556 43 19069
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9565 613 18517
  · omega
  · omega
  · exact w 9568 67 19069
  · omega
  · omega
  · exact w 9571 229 18913
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C9572 : ∀ m : ℕ, 9572 ≤ m → m ≤ 10071 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9580 643 18517
  · omega
  · omega
  · exact w 9583 97 19069
  · omega
  · omega
  · exact w 9586 103 19069
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9595 277 18913
  · omega
  · omega
  · exact w 9598 127 19069
  · omega
  · omega
  · exact w 9601 193 19009
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9610 13 19207
  · omega
  · omega
  · exact w 9613 19 19207
  · omega
  · omega
  · exact w 9616 163 19069
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9625 43 19207
  · omega
  · omega
  · exact w 9628 739 18517
  · omega
  · omega
  · exact w 9631 193 19069
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9640 487 18793
  · omega
  · omega
  · exact w 9643 79 19207
  · omega
  · omega
  · exact w 9646 223 19069
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9655 103 19207
  · omega
  · omega
  · exact w 9658 109 19207
  · omega
  · omega
  · exact w 9661 313 19009
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9670 757 18583
  · omega
  · omega
  · exact w 9673 277 19069
  · omega
  · omega
  · exact w 9676 439 18913
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9685 163 19207
  · omega
  · omega
  · exact w 9688 307 19069
  · omega
  · omega
  · exact w 9691 313 19069
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9700 13 19387
  · omega
  · omega
  · exact w 9703 19 19387
  · omega
  · omega
  · exact w 9706 499 18913
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9715 7 19423
  · omega
  · omega
  · exact w 9718 7 19429
  · omega
  · omega
  · exact w 9721 13 19429
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9730 37 19423
  · omega
  · omega
  · exact w 9733 37 19429
  · omega
  · omega
  · exact w 9736 43 19429
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9745 67 19423
  · omega
  · omega
  · exact w 9748 67 19429
  · omega
  · omega
  · exact w 9751 79 19423
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9760 97 19423
  · omega
  · omega
  · exact w 9763 97 19429
  · omega
  · omega
  · exact w 9766 103 19429
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9775 127 19423
  · omega
  · omega
  · exact w 9778 127 19429
  · omega
  · omega
  · exact w 9781 769 18793
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9790 163 19417
  · omega
  · omega
  · exact w 9793 379 19207
  · omega
  · omega
  · exact w 9796 163 19429
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9805 193 19417
  · omega
  · omega
  · exact w 9808 229 19387
  · omega
  · omega
  · exact w 9811 193 19429
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9820 223 19417
  · omega
  · omega
  · exact w 9823 229 19417
  · omega
  · omega
  · exact w 9826 223 19429
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9835 463 19207
  · omega
  · omega
  · exact w 9838 1279 18397
  · omega
  · omega
  · exact w 9841 613 19069
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9850 277 19423
  · omega
  · omega
  · exact w 9853 277 19429
  · omega
  · omega
  · exact w 9856 643 19069
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9865 307 19423
  · omega
  · omega
  · exact w 9868 307 19429
  · omega
  · omega
  · exact w 9871 313 19429
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9880 967 18793
  · omega
  · omega
  · exact w 9883 7 19759
  · omega
  · omega
  · exact w 9886 13 19759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9895 877 18913
  · omega
  · omega
  · exact w 9898 37 19759
  · omega
  · omega
  · exact w 9901 43 19759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9910 397 19423
  · omega
  · omega
  · exact w 9913 67 19759
  · omega
  · omega
  · exact w 9916 823 19009
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9925 463 19387
  · omega
  · omega
  · exact w 9928 97 19759
  · omega
  · omega
  · exact w 9931 103 19759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9940 457 19423
  · omega
  · omega
  · exact w 9943 127 19759
  · omega
  · omega
  · exact w 9946 463 19429
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9955 487 19423
  · omega
  · omega
  · exact w 9958 487 19429
  · omega
  · omega
  · exact w 9961 163 19759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9970 1423 18517
  · omega
  · omega
  · exact w 9973 739 19207
  · omega
  · omega
  · exact w 9976 193 19759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 9985 1663 18307
  · omega
  · omega
  · exact w 9988 769 19207
  · omega
  · omega
  · exact w 9991 223 19759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10000 7 19993
  · omega
  · omega
  · exact w 10003 937 19069
  · omega
  · omega
  · exact w 10006 19 19993
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10015 37 19993
  · omega
  · omega
  · exact w 10018 277 19759
  · omega
  · omega
  · exact w 10021 613 19429
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10030 13 20047
  · omega
  · omega
  · exact w 10033 19 20047
  · omega
  · omega
  · exact w 10036 79 19993
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10045 43 20047
  · omega
  · omega
  · exact w 10048 1087 19009
  · omega
  · omega
  · exact w 10051 109 19993
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10060 7 20113
  · omega
  · omega
  · exact w 10063 79 20047
  · omega
  · omega
  · exact w 10066 19 20113
  · omega
  · omega
  · omega
  · omega
  · omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10072 : ∀ m : ℕ, 10072 ≤ m → m ≤ 10571 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · omega
  · omega
  · exact w 10075 7 20143
  · omega
  · omega
  · exact w 10078 109 20047
  · omega
  · omega
  · exact w 10081 19 20143
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10090 7 20173
  · omega
  · omega
  · exact w 10093 757 19429
  · omega
  · omega
  · exact w 10096 19 20173
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10105 37 20173
  · omega
  · omega
  · exact w 10108 457 19759
  · omega
  · omega
  · exact w 10111 79 20143
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10120 67 20173
  · omega
  · omega
  · exact w 10123 487 19759
  · omega
  · omega
  · exact w 10126 79 20173
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10135 97 20173
  · omega
  · omega
  · exact w 10138 229 20047
  · omega
  · omega
  · exact w 10141 109 20173
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10150 127 20173
  · omega
  · omega
  · exact w 10153 877 19429
  · omega
  · omega
  · exact w 10156 883 19429
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10165 7 20323
  · omega
  · omega
  · exact w 10168 907 19429
  · omega
  · omega
  · exact w 10171 19 20323
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10180 7 20353
  · omega
  · omega
  · exact w 10183 937 19429
  · omega
  · omega
  · exact w 10186 19 20353
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10195 37 20353
  · omega
  · omega
  · exact w 10198 7 20389
  · omega
  · omega
  · exact w 10201 13 20389
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10210 13 20407
  · omega
  · omega
  · exact w 10213 19 20407
  · omega
  · omega
  · exact w 10216 43 20389
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10225 43 20407
  · omega
  · omega
  · exact w 10228 67 20389
  · omega
  · omega
  · exact w 10231 109 20353
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10240 127 20353
  · omega
  · omega
  · exact w 10243 7 20479
  · omega
  · omega
  · exact w 10246 13 20479
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10255 103 20407
  · omega
  · omega
  · exact w 10258 37 20479
  · omega
  · omega
  · exact w 10261 43 20479
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10270 397 20143
  · omega
  · omega
  · exact w 10273 67 20479
  · omega
  · omega
  · exact w 10276 163 20389
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10285 163 20407
  · omega
  · omega
  · exact w 10288 97 20479
  · omega
  · omega
  · exact w 10291 103 20479
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10300 193 20407
  · omega
  · omega
  · exact w 10303 127 20479
  · omega
  · omega
  · exact w 10306 223 20389
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10315 223 20407
  · omega
  · omega
  · exact w 10318 229 20407
  · omega
  · omega
  · exact w 10321 163 20479
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10330 307 20353
  · omega
  · omega
  · exact w 10333 277 20389
  · omega
  · omega
  · exact w 10336 193 20479
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10345 643 20047
  · omega
  · omega
  · exact w 10348 307 20389
  · omega
  · omega
  · exact w 10351 223 20479
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10360 313 20407
  · omega
  · omega
  · exact w 10363 967 19759
  · omega
  · omega
  · exact w 10366 379 20353
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10375 7 20743
  · omega
  · omega
  · exact w 10378 7 20749
  · omega
  · omega
  · exact w 10381 13 20749
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10390 37 20743
  · omega
  · omega
  · exact w 10393 37 20749
  · omega
  · omega
  · exact w 10396 43 20749
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10405 67 20743
  · omega
  · omega
  · exact w 10408 67 20749
  · omega
  · omega
  · exact w 10411 79 20743
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10420 97 20743
  · omega
  · omega
  · exact w 10423 97 20749
  · omega
  · omega
  · exact w 10426 103 20749
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10435 127 20743
  · omega
  · omega
  · exact w 10438 127 20749
  · omega
  · omega
  · exact w 10441 739 20143
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10450 757 20143
  · omega
  · omega
  · exact w 10453 7 20899
  · omega
  · omega
  · exact w 10456 13 20899
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10465 757 20173
  · omega
  · omega
  · exact w 10468 37 20899
  · omega
  · omega
  · exact w 10471 43 20899
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10480 967 19993
  · omega
  · omega
  · exact w 10483 7 20959
  · omega
  · omega
  · exact w 10486 13 20959
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10495 877 20113
  · omega
  · omega
  · exact w 10498 37 20959
  · omega
  · omega
  · exact w 10501 43 20959
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10510 7 21013
  · omega
  · omega
  · exact w 10513 7 21019
  · omega
  · omega
  · exact w 10516 13 21019
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10525 37 21013
  · omega
  · omega
  · exact w 10528 37 21019
  · omega
  · omega
  · exact w 10531 43 21019
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10540 67 21013
  · omega
  · omega
  · exact w 10543 67 21019
  · omega
  · omega
  · exact w 10546 79 21013
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10555 97 21013
  · omega
  · omega
  · exact w 10558 97 21019
  · omega
  · omega
  · exact w 10561 103 21019
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10570 127 21013
  · omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10572 : ∀ m : ℕ, 10572 ≤ m → m ≤ 11071 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · exact w 10573 7 21139
  · omega
  · omega
  · exact w 10576 13 21139
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10585 1783 19387
  · omega
  · omega
  · exact w 10588 37 21139
  · omega
  · omega
  · exact w 10591 43 21139
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10600 13 21187
  · omega
  · omega
  · exact w 10603 19 21187
  · omega
  · omega
  · exact w 10606 193 21019
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10615 43 21187
  · omega
  · omega
  · exact w 10618 97 21139
  · omega
  · omega
  · exact w 10621 103 21139
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10630 853 20407
  · omega
  · omega
  · exact w 10633 79 21187
  · omega
  · omega
  · exact w 10636 313 20959
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10645 103 21187
  · omega
  · omega
  · exact w 10648 109 21187
  · omega
  · omega
  · exact w 10651 163 21139
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10660 7 21313
  · omega
  · omega
  · exact w 10663 7 21319
  · omega
  · omega
  · exact w 10666 13 21319
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10675 37 21313
  · omega
  · omega
  · exact w 10678 37 21319
  · omega
  · omega
  · exact w 10681 43 21319
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10690 67 21313
  · omega
  · omega
  · exact w 10693 7 21379
  · omega
  · omega
  · exact w 10696 13 21379
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10705 13 21397
  · omega
  · omega
  · exact w 10708 19 21397
  · omega
  · omega
  · exact w 10711 43 21379
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10720 43 21397
  · omega
  · omega
  · exact w 10723 67 21379
  · omega
  · omega
  · exact w 10726 313 21139
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10735 457 21013
  · omega
  · omega
  · exact w 10738 79 21397
  · omega
  · omega
  · exact w 10741 103 21379
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10750 13 21487
  · omega
  · omega
  · exact w 10753 7 21499
  · omega
  · omega
  · exact w 10756 13 21499
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10765 13 21517
  · omega
  · omega
  · exact w 10768 19 21517
  · omega
  · omega
  · exact w 10771 43 21499
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10780 43 21517
  · omega
  · omega
  · exact w 10783 7 21559
  · omega
  · omega
  · exact w 10786 13 21559
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10795 103 21487
  · omega
  · omega
  · exact w 10798 37 21559
  · omega
  · omega
  · exact w 10801 43 21559
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10810 7 21613
  · omega
  · omega
  · exact w 10813 67 21559
  · omega
  · omega
  · exact w 10816 19 21613
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10825 37 21613
  · omega
  · omega
  · exact w 10828 97 21559
  · omega
  · omega
  · exact w 10831 103 21559
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10840 67 21613
  · omega
  · omega
  · exact w 10843 127 21559
  · omega
  · omega
  · exact w 10846 79 21613
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10855 97 21613
  · omega
  · omega
  · exact w 10858 229 21487
  · omega
  · omega
  · exact w 10861 109 21613
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10870 127 21613
  · omega
  · omega
  · exact w 10873 229 21517
  · omega
  · omega
  · exact w 10876 193 21559
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10885 457 21313
  · omega
  · omega
  · exact w 10888 277 21499
  · omega
  · omega
  · exact w 10891 223 21559
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10900 313 21487
  · omega
  · omega
  · exact w 10903 7 21799
  · omega
  · omega
  · exact w 10906 13 21799
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10915 13 21817
  · omega
  · omega
  · exact w 10918 19 21817
  · omega
  · omega
  · exact w 10921 43 21799
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10930 43 21817
  · omega
  · omega
  · exact w 10933 7 21859
  · omega
  · omega
  · exact w 10936 13 21859
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10945 277 21613
  · omega
  · omega
  · exact w 10948 37 21859
  · omega
  · omega
  · exact w 10951 43 21859
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10960 103 21817
  · omega
  · omega
  · exact w 10963 67 21859
  · omega
  · omega
  · exact w 10966 613 21319
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10975 463 21487
  · omega
  · omega
  · exact w 10978 97 21859
  · omega
  · omega
  · exact w 10981 103 21859
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 10990 163 21817
  · omega
  · omega
  · exact w 10993 127 21859
  · omega
  · omega
  · exact w 10996 193 21799
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11005 193 21817
  · omega
  · omega
  · exact w 11008 457 21559
  · omega
  · omega
  · exact w 11011 163 21859
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11020 13 22027
  · omega
  · omega
  · exact w 11023 19 22027
  · omega
  · omega
  · exact w 11026 193 21859
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11035 7 22063
  · omega
  · omega
  · exact w 11038 277 21799
  · omega
  · omega
  · exact w 11041 19 22063
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11050 37 22063
  · omega
  · omega
  · exact w 11053 79 22027
  · omega
  · omega
  · exact w 11056 313 21799
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11065 67 22063
  · omega
  · omega
  · exact w 11068 7 22129
  · omega
  · omega
  · exact w 11071 13 22129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11072 : ∀ m : ℕ, 11072 ≤ m → m ≤ 11571 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11080 7 22153
  · omega
  · omega
  · exact w 11083 37 22129
  · omega
  · omega
  · exact w 11086 19 22153
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11095 37 22153
  · omega
  · omega
  · exact w 11098 7 22189
  · omega
  · omega
  · exact w 11101 13 22189
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11110 67 22153
  · omega
  · omega
  · exact w 11113 37 22189
  · omega
  · omega
  · exact w 11116 43 22189
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11125 97 22153
  · omega
  · omega
  · exact w 11128 67 22189
  · omega
  · omega
  · exact w 11131 109 22153
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11140 7 22273
  · omega
  · omega
  · exact w 11143 7 22279
  · omega
  · omega
  · exact w 11146 13 22279
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11155 7 22303
  · omega
  · omega
  · exact w 11158 37 22279
  · omega
  · omega
  · exact w 11161 19 22303
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11170 37 22303
  · omega
  · omega
  · exact w 11173 67 22279
  · omega
  · omega
  · exact w 11176 79 22273
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11185 67 22303
  · omega
  · omega
  · exact w 11188 97 22279
  · omega
  · omega
  · exact w 11191 79 22303
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11200 97 22303
  · omega
  · omega
  · exact w 11203 127 22279
  · omega
  · omega
  · exact w 11206 109 22303
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11215 127 22303
  · omega
  · omega
  · exact w 11218 307 22129
  · omega
  · omega
  · exact w 11221 163 22279
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11230 307 22153
  · omega
  · omega
  · exact w 11233 277 22189
  · omega
  · omega
  · exact w 11236 193 22279
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11245 463 22027
  · omega
  · omega
  · exact w 11248 307 22189
  · omega
  · omega
  · exact w 11251 223 22279
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11260 457 22063
  · omega
  · omega
  · exact w 11263 397 22129
  · omega
  · omega
  · exact w 11266 229 22303
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11275 277 22273
  · omega
  · omega
  · exact w 11278 277 22279
  · omega
  · omega
  · exact w 11281 499 22063
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11290 13 22567
  · omega
  · omega
  · exact w 11293 19 22567
  · omega
  · omega
  · exact w 11296 313 22279
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11305 43 22567
  · omega
  · omega
  · exact w 11308 487 22129
  · omega
  · omega
  · exact w 11311 349 22273
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11320 487 22153
  · omega
  · omega
  · exact w 11323 7 22639
  · omega
  · omega
  · exact w 11326 13 22639
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11335 103 22567
  · omega
  · omega
  · exact w 11338 37 22639
  · omega
  · omega
  · exact w 11341 43 22639
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11350 397 22303
  · omega
  · omega
  · exact w 11353 67 22639
  · omega
  · omega
  · exact w 11356 439 22273
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11365 13 22717
  · omega
  · omega
  · exact w 11368 19 22717
  · omega
  · omega
  · exact w 11371 103 22639
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11380 43 22717
  · omega
  · omega
  · exact w 11383 127 22639
  · omega
  · omega
  · exact w 11386 499 22273
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11395 7 22783
  · omega
  · omega
  · exact w 11398 79 22717
  · omega
  · omega
  · exact w 11401 19 22783
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11410 13 22807
  · omega
  · omega
  · exact w 11413 19 22807
  · omega
  · omega
  · exact w 11416 193 22639
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11425 43 22807
  · omega
  · omega
  · exact w 11428 1297 21559
  · omega
  · omega
  · exact w 11431 79 22783
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11440 97 22783
  · omega
  · omega
  · exact w 11443 79 22807
  · omega
  · omega
  · exact w 11446 109 22783
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11455 103 22807
  · omega
  · omega
  · exact w 11458 109 22807
  · omega
  · omega
  · exact w 11461 643 22279
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11470 223 22717
  · omega
  · omega
  · exact w 11473 229 22717
  · omega
  · omega
  · exact w 11476 313 22639
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11485 163 22807
  · omega
  · omega
  · exact w 11488 1489 21487
  · omega
  · omega
  · exact w 11491 853 22129
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11500 193 22807
  · omega
  · omega
  · exact w 11503 439 22567
  · omega
  · omega
  · exact w 11506 229 22783
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11515 13 23017
  · omega
  · omega
  · exact w 11518 19 23017
  · omega
  · omega
  · exact w 11521 739 22303
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11530 7 23053
  · omega
  · omega
  · exact w 11533 7 23059
  · omega
  · omega
  · exact w 11536 13 23059
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11545 37 23053
  · omega
  · omega
  · exact w 11548 37 23059
  · omega
  · omega
  · exact w 11551 43 23059
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11560 67 23053
  · omega
  · omega
  · exact w 11563 67 23059
  · omega
  · omega
  · exact w 11566 79 23053
  · omega
  · omega
  · omega
  · omega
  · omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11572 : ∀ m : ℕ, 11572 ≤ m → m ≤ 12071 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · omega
  · omega
  · exact w 11575 97 23053
  · omega
  · omega
  · exact w 11578 97 23059
  · omega
  · omega
  · exact w 11581 103 23059
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11590 127 23053
  · omega
  · omega
  · exact w 11593 127 23059
  · omega
  · omega
  · exact w 11596 1579 21613
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11605 13 23197
  · omega
  · omega
  · exact w 11608 19 23197
  · omega
  · omega
  · exact w 11611 163 23059
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11620 43 23197
  · omega
  · omega
  · exact w 11623 229 23017
  · omega
  · omega
  · exact w 11626 193 23059
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11635 463 22807
  · omega
  · omega
  · exact w 11638 79 23197
  · omega
  · omega
  · exact w 11641 223 23059
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11650 7 23293
  · omega
  · omega
  · exact w 11653 109 23197
  · omega
  · omega
  · exact w 11656 19 23293
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11665 37 23293
  · omega
  · omega
  · exact w 11668 277 23059
  · omega
  · omega
  · exact w 11671 1213 22129
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11680 67 23293
  · omega
  · omega
  · exact w 11683 307 23059
  · omega
  · omega
  · exact w 11686 79 23293
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11695 97 23293
  · omega
  · omega
  · exact w 11698 379 23017
  · omega
  · omega
  · exact w 11701 109 23293
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11710 127 23293
  · omega
  · omega
  · exact w 11713 229 23197
  · omega
  · omega
  · exact w 11716 379 23053
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11725 397 23053
  · omega
  · omega
  · exact w 11728 397 23059
  · omega
  · omega
  · exact w 11731 823 22639
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11740 463 23017
  · omega
  · omega
  · exact w 11743 769 22717
  · omega
  · omega
  · exact w 11746 439 23053
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11755 313 23197
  · omega
  · omega
  · exact w 11758 457 23059
  · omega
  · omega
  · exact w 11761 229 23293
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11770 487 23053
  · omega
  · omega
  · exact w 11773 349 23197
  · omega
  · omega
  · exact w 11776 499 23053
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11785 7 23563
  · omega
  · omega
  · exact w 11788 19 23557
  · omega
  · omega
  · exact w 11791 19 23563
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11800 37 23563
  · omega
  · omega
  · exact w 11803 7 23599
  · omega
  · omega
  · exact w 11806 13 23599
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11815 7 23623
  · omega
  · omega
  · exact w 11818 7 23629
  · omega
  · omega
  · exact w 11821 13 23629
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11830 37 23623
  · omega
  · omega
  · exact w 11833 37 23629
  · omega
  · omega
  · exact w 11836 43 23629
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11845 67 23623
  · omega
  · omega
  · exact w 11848 67 23629
  · omega
  · omega
  · exact w 11851 79 23623
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11860 97 23623
  · omega
  · omega
  · exact w 11863 97 23629
  · omega
  · omega
  · exact w 11866 103 23629
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11875 7 23743
  · omega
  · omega
  · exact w 11878 127 23629
  · omega
  · omega
  · exact w 11881 19 23743
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11890 37 23743
  · omega
  · omega
  · exact w 11893 229 23557
  · omega
  · omega
  · exact w 11896 163 23629
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11905 67 23743
  · omega
  · omega
  · exact w 11908 757 23059
  · omega
  · omega
  · exact w 11911 79 23743
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11920 13 23827
  · omega
  · omega
  · exact w 11923 19 23827
  · omega
  · omega
  · exact w 11926 109 23743
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11935 43 23827
  · omega
  · omega
  · exact w 11938 7 23869
  · omega
  · omega
  · exact w 11941 13 23869
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11950 277 23623
  · omega
  · omega
  · exact w 11953 37 23869
  · omega
  · omega
  · exact w 11956 43 23869
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11965 103 23827
  · omega
  · omega
  · exact w 11968 67 23869
  · omega
  · omega
  · exact w 11971 313 23629
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11980 397 23563
  · omega
  · omega
  · exact w 11983 97 23869
  · omega
  · omega
  · exact w 11986 103 23869
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 11995 13 23977
  · omega
  · omega
  · exact w 11998 19 23977
  · omega
  · omega
  · exact w 12001 379 23623
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12010 43 23977
  · omega
  · omega
  · exact w 12013 7 24019
  · omega
  · omega
  · exact w 12016 13 24019
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12025 223 23827
  · omega
  · omega
  · exact w 12028 37 24019
  · omega
  · omega
  · exact w 12031 43 24019
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12040 103 23977
  · omega
  · omega
  · exact w 12043 67 24019
  · omega
  · omega
  · exact w 12046 223 23869
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12055 7 24103
  · omega
  · omega
  · exact w 12058 7 24109
  · omega
  · omega
  · exact w 12061 13 24109
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12070 7 24133
  · omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12072 : ∀ m : ℕ, 12072 ≤ m → m ≤ 12571 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · exact w 12073 37 24109
  · omega
  · omega
  · exact w 12076 19 24133
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12085 37 24133
  · omega
  · omega
  · exact w 12088 67 24109
  · omega
  · omega
  · exact w 12091 79 24103
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12100 67 24133
  · omega
  · omega
  · exact w 12103 97 24109
  · omega
  · omega
  · exact w 12106 79 24133
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12115 97 24133
  · omega
  · omega
  · exact w 12118 127 24109
  · omega
  · omega
  · exact w 12121 109 24133
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12130 13 24247
  · omega
  · omega
  · exact w 12133 19 24247
  · omega
  · omega
  · exact w 12136 163 24109
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12145 43 24247
  · omega
  · omega
  · exact w 12148 277 24019
  · omega
  · omega
  · exact w 12151 193 24109
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12160 757 23563
  · omega
  · omega
  · exact w 12163 79 24247
  · omega
  · omega
  · exact w 12166 223 24109
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12175 103 24247
  · omega
  · omega
  · exact w 12178 109 24247
  · omega
  · omega
  · exact w 12181 229 24133
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12190 277 24103
  · omega
  · omega
  · exact w 12193 277 24109
  · omega
  · omega
  · exact w 12196 769 23623
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12205 163 24247
  · omega
  · omega
  · exact w 12208 307 24109
  · omega
  · omega
  · exact w 12211 313 24109
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12220 193 24247
  · omega
  · omega
  · exact w 12223 7 24439
  · omega
  · omega
  · exact w 12226 13 24439
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12235 223 24247
  · omega
  · omega
  · exact w 12238 7 24469
  · omega
  · omega
  · exact w 12241 13 24469
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12250 397 24103
  · omega
  · omega
  · exact w 12253 37 24469
  · omega
  · omega
  · exact w 12256 43 24469
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12265 397 24133
  · omega
  · omega
  · exact w 12268 67 24469
  · omega
  · omega
  · exact w 12271 103 24439
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12280 13 24547
  · omega
  · omega
  · exact w 12283 19 24547
  · omega
  · omega
  · exact w 12286 103 24469
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12295 43 24547
  · omega
  · omega
  · exact w 12298 127 24469
  · omega
  · omega
  · exact w 12301 163 24439
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12310 487 24133
  · omega
  · omega
  · exact w 12313 79 24547
  · omega
  · omega
  · exact w 12316 163 24469
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12325 103 24547
  · omega
  · omega
  · exact w 12328 109 24547
  · omega
  · omega
  · exact w 12331 193 24469
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12340 853 23827
  · omega
  · omega
  · exact w 12343 439 24247
  · omega
  · omega
  · exact w 12346 223 24469
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12355 163 24547
  · omega
  · omega
  · exact w 12358 277 24439
  · omega
  · omega
  · exact w 12361 613 24109
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12370 193 24547
  · omega
  · omega
  · exact w 12373 277 24469
  · omega
  · omega
  · exact w 12376 313 24439
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12385 7 24763
  · omega
  · omega
  · exact w 12388 229 24547
  · omega
  · omega
  · exact w 12391 19 24763
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12400 37 24763
  · omega
  · omega
  · exact w 12403 937 23869
  · omega
  · omega
  · exact w 12406 1213 23599
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12415 67 24763
  · omega
  · omega
  · exact w 12418 397 24439
  · omega
  · omega
  · exact w 12421 79 24763
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12430 13 24847
  · omega
  · omega
  · exact w 12433 19 24847
  · omega
  · omega
  · exact w 12436 109 24763
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12445 43 24847
  · omega
  · omega
  · exact w 12448 349 24547
  · omega
  · omega
  · exact w 12451 463 24439
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12460 673 24247
  · omega
  · omega
  · exact w 12463 7 24919
  · omega
  · omega
  · exact w 12466 13 24919
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12475 103 24847
  · omega
  · omega
  · exact w 12478 37 24919
  · omega
  · omega
  · exact w 12481 43 24919
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12490 13 24967
  · omega
  · omega
  · exact w 12493 19 24967
  · omega
  · omega
  · exact w 12496 229 24763
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12505 43 24967
  · omega
  · omega
  · exact w 12508 97 24919
  · omega
  · omega
  · exact w 12511 103 24919
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12520 7 25033
  · omega
  · omega
  · exact w 12523 79 24967
  · omega
  · omega
  · exact w 12526 19 25033
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12535 37 25033
  · omega
  · omega
  · exact w 12538 109 24967
  · omega
  · omega
  · exact w 12541 163 24919
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12550 67 25033
  · omega
  · omega
  · exact w 12553 859 24247
  · omega
  · omega
  · exact w 12556 79 25033
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12565 13 25117
  · omega
  · omega
  · exact w 12568 19 25117
  · omega
  · omega
  · exact w 12571 109 25033
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12572 : ∀ m : ℕ, 12572 ≤ m → m ≤ 13071 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12580 43 25117
  · omega
  · omega
  · exact w 12583 1297 23869
  · omega
  · omega
  · exact w 12586 1303 23869
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12595 223 24967
  · omega
  · omega
  · exact w 12598 79 25117
  · omega
  · omega
  · exact w 12601 439 24763
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12610 103 25117
  · omega
  · omega
  · exact w 12613 109 25117
  · omega
  · omega
  · exact w 12616 313 24919
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12625 7 25243
  · omega
  · omega
  · exact w 12628 1009 24247
  · omega
  · omega
  · exact w 12631 19 25243
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12640 37 25243
  · omega
  · omega
  · exact w 12643 439 24847
  · omega
  · omega
  · exact w 12646 823 24469
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12655 7 25303
  · omega
  · omega
  · exact w 12658 349 24967
  · omega
  · omega
  · exact w 12661 19 25303
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12670 37 25303
  · omega
  · omega
  · exact w 12673 7 25339
  · omega
  · omega
  · exact w 12676 13 25339
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12685 67 25303
  · omega
  · omega
  · exact w 12688 37 25339
  · omega
  · omega
  · exact w 12691 43 25339
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12700 97 25303
  · omega
  · omega
  · exact w 12703 67 25339
  · omega
  · omega
  · exact w 12706 109 25303
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12715 127 25303
  · omega
  · omega
  · exact w 12718 97 25339
  · omega
  · omega
  · exact w 12721 103 25339
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12730 7 25453
  · omega
  · omega
  · exact w 12733 127 25339
  · omega
  · omega
  · exact w 12736 19 25453
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12745 37 25453
  · omega
  · omega
  · exact w 12748 379 25117
  · omega
  · omega
  · exact w 12751 163 25339
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12760 67 25453
  · omega
  · omega
  · exact w 12763 1087 24439
  · omega
  · omega
  · exact w 12766 79 25453
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12775 13 25537
  · omega
  · omega
  · exact w 12778 19 25537
  · omega
  · omega
  · exact w 12781 109 25453
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12790 43 25537
  · omega
  · omega
  · exact w 12793 7 25579
  · omega
  · omega
  · exact w 12796 13 25579
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12805 307 25303
  · omega
  · omega
  · exact w 12808 37 25579
  · omega
  · omega
  · exact w 12811 43 25579
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12820 103 25537
  · omega
  · omega
  · exact w 12823 7 25639
  · omega
  · omega
  · exact w 12826 13 25639
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12835 823 24847
  · omega
  · omega
  · exact w 12838 37 25639
  · omega
  · omega
  · exact w 12841 43 25639
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12850 163 25537
  · omega
  · omega
  · exact w 12853 67 25639
  · omega
  · omega
  · exact w 12856 1579 24133
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12865 193 25537
  · omega
  · omega
  · exact w 12868 97 25639
  · omega
  · omega
  · exact w 12871 103 25639
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12880 223 25537
  · omega
  · omega
  · exact w 12883 7 25759
  · omega
  · omega
  · exact w 12886 13 25759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12895 487 25303
  · omega
  · omega
  · exact w 12898 37 25759
  · omega
  · omega
  · exact w 12901 43 25759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12910 853 24967
  · omega
  · omega
  · exact w 12913 67 25759
  · omega
  · omega
  · exact w 12916 193 25639
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12925 313 25537
  · omega
  · omega
  · exact w 12928 97 25759
  · omega
  · omega
  · exact w 12931 103 25759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12940 2137 23743
  · omega
  · omega
  · exact w 12943 127 25759
  · omega
  · omega
  · exact w 12946 313 25579
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12955 457 25453
  · omega
  · omega
  · exact w 12958 277 25639
  · omega
  · omega
  · exact w 12961 163 25759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12970 487 25453
  · omega
  · omega
  · exact w 12973 7 25939
  · omega
  · omega
  · exact w 12976 13 25939
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 12985 853 25117
  · omega
  · omega
  · exact w 12988 37 25939
  · omega
  · omega
  · exact w 12991 43 25939
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13000 463 25537
  · omega
  · omega
  · exact w 13003 7 25999
  · omega
  · omega
  · exact w 13006 13 25999
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13015 13 26017
  · omega
  · omega
  · exact w 13018 19 26017
  · omega
  · omega
  · exact w 13021 43 25999
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13030 43 26017
  · omega
  · omega
  · exact w 13033 67 25999
  · omega
  · omega
  · exact w 13036 313 25759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13045 2347 23743
  · omega
  · omega
  · exact w 13048 79 26017
  · omega
  · omega
  · exact w 13051 103 25999
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13060 13 26107
  · omega
  · omega
  · exact w 13063 19 26107
  · omega
  · omega
  · exact w 13066 193 25939
  · omega
  · omega
  · omega
  · omega
  · omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13072 : ∀ m : ℕ, 13072 ≤ m → m ≤ 13571 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · omega
  · omega
  · exact w 13075 43 26107
  · omega
  · omega
  · exact w 13078 397 25759
  · omega
  · omega
  · exact w 13081 163 25999
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13090 163 26017
  · omega
  · omega
  · exact w 13093 79 26107
  · omega
  · omega
  · exact w 13096 193 25999
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13105 103 26107
  · omega
  · omega
  · exact w 13108 109 26107
  · omega
  · omega
  · exact w 13111 223 25999
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13120 223 26017
  · omega
  · omega
  · exact w 13123 229 26017
  · omega
  · omega
  · exact w 13126 313 25939
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13135 7 26263
  · omega
  · omega
  · exact w 13138 277 25999
  · omega
  · omega
  · exact w 13141 19 26263
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13150 7 26293
  · omega
  · omega
  · exact w 13153 307 25999
  · omega
  · omega
  · exact w 13156 19 26293
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13165 13 26317
  · omega
  · omega
  · exact w 13168 19 26317
  · omega
  · omega
  · exact w 13171 79 26263
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13180 43 26317
  · omega
  · omega
  · exact w 13183 349 26017
  · omega
  · omega
  · exact w 13186 79 26293
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13195 97 26293
  · omega
  · omega
  · exact w 13198 79 26317
  · omega
  · omega
  · exact w 13201 109 26293
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13210 103 26317
  · omega
  · omega
  · exact w 13213 109 26317
  · omega
  · omega
  · exact w 13216 673 25759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13225 1483 24967
  · omega
  · omega
  · exact w 13228 349 26107
  · omega
  · omega
  · exact w 13231 463 25999
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13240 163 26317
  · omega
  · omega
  · exact w 13243 379 26107
  · omega
  · omega
  · exact w 13246 229 26263
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13255 13 26497
  · omega
  · omega
  · exact w 13258 19 26497
  · omega
  · omega
  · exact w 13261 229 26293
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13270 43 26497
  · omega
  · omega
  · exact w 13273 229 26317
  · omega
  · omega
  · exact w 13276 613 25939
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13285 13 26557
  · omega
  · omega
  · exact w 13288 19 26557
  · omega
  · omega
  · exact w 13291 643 25939
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13300 43 26557
  · omega
  · omega
  · exact w 13303 109 26497
  · omega
  · omega
  · exact w 13306 349 26263
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13315 313 26317
  · omega
  · omega
  · exact w 13318 79 26557
  · omega
  · omega
  · exact w 13321 349 26293
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13330 103 26557
  · omega
  · omega
  · exact w 13333 109 26557
  · omega
  · omega
  · exact w 13336 379 26293
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13345 7 26683
  · omega
  · omega
  · exact w 13348 379 26317
  · omega
  · omega
  · exact w 13351 19 26683
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13360 7 26713
  · omega
  · omega
  · exact w 13363 229 26497
  · omega
  · omega
  · exact w 13366 19 26713
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13375 37 26713
  · omega
  · omega
  · exact w 13378 439 26317
  · omega
  · omega
  · exact w 13381 79 26683
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13390 67 26713
  · omega
  · omega
  · exact w 13393 229 26557
  · omega
  · omega
  · exact w 13396 79 26713
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13405 97 26713
  · omega
  · omega
  · exact w 13408 499 26317
  · omega
  · omega
  · exact w 13411 109 26713
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13420 127 26713
  · omega
  · omega
  · exact w 13423 349 26497
  · omega
  · omega
  · exact w 13426 853 25999
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13435 313 26557
  · omega
  · omega
  · exact w 13438 379 26497
  · omega
  · omega
  · exact w 13441 883 25999
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13450 883 26017
  · omega
  · omega
  · exact w 13453 349 26557
  · omega
  · omega
  · exact w 13456 229 26683
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13465 613 26317
  · omega
  · omega
  · exact w 13468 379 26557
  · omega
  · omega
  · exact w 13471 229 26713
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13480 13 26947
  · omega
  · omega
  · exact w 13483 19 26947
  · omega
  · omega
  · exact w 13486 1213 25759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13495 43 26947
  · omega
  · omega
  · exact w 13498 439 26557
  · omega
  · omega
  · exact w 13501 739 26263
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13510 307 26713
  · omega
  · omega
  · exact w 13513 79 26947
  · omega
  · omega
  · exact w 13516 349 26683
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13525 103 26947
  · omega
  · omega
  · exact w 13528 109 26947
  · omega
  · omega
  · exact w 13531 349 26713
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13540 7 27073
  · omega
  · omega
  · exact w 13543 769 26317
  · omega
  · omega
  · exact w 13546 19 27073
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13555 7 27103
  · omega
  · omega
  · exact w 13558 1009 26107
  · omega
  · omega
  · exact w 13561 19 27103
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13570 37 27103
  · omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13572 : ∀ m : ℕ, 13572 ≤ m → m ≤ 14071 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · exact w 13573 1567 25579
  · omega
  · omega
  · exact w 13576 79 27073
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13585 67 27103
  · omega
  · omega
  · exact w 13588 229 26947
  · omega
  · omega
  · exact w 13591 79 27103
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13600 97 27103
  · omega
  · omega
  · exact w 13603 1447 25759
  · omega
  · omega
  · exact w 13606 109 27103
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13615 127 27103
  · omega
  · omega
  · exact w 13618 739 26497
  · omega
  · omega
  · exact w 13621 1303 25939
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13630 313 26947
  · omega
  · omega
  · exact w 13633 769 26497
  · omega
  · omega
  · exact w 13636 1009 26263
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13645 13 27277
  · omega
  · omega
  · exact w 13648 19 27277
  · omega
  · omega
  · exact w 13651 229 27073
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13660 43 27277
  · omega
  · omega
  · exact w 13663 379 26947
  · omega
  · omega
  · exact w 13666 229 27103
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13675 277 27073
  · omega
  · omega
  · exact w 13678 79 27277
  · omega
  · omega
  · exact w 13681 1423 25939
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13690 103 27277
  · omega
  · omega
  · exact w 13693 109 27277
  · omega
  · omega
  · exact w 13696 2473 24919
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13705 307 27103
  · omega
  · omega
  · exact w 13708 859 26557
  · omega
  · omega
  · exact w 13711 349 27073
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13720 13 27427
  · omega
  · omega
  · exact w 13723 19 27427
  · omega
  · omega
  · exact w 13726 349 27103
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13735 43 27427
  · omega
  · omega
  · exact w 13738 2137 25339
  · omega
  · omega
  · exact w 13741 379 27103
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13750 223 27277
  · omega
  · omega
  · exact w 13753 79 27427
  · omega
  · omega
  · exact w 13756 439 27073
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13765 103 27427
  · omega
  · omega
  · exact w 13768 109 27427
  · omega
  · omega
  · exact w 13771 439 27103
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13780 457 27103
  · omega
  · omega
  · exact w 13783 1009 26557
  · omega
  · omega
  · exact w 13786 499 27073
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13795 163 27427
  · omega
  · omega
  · exact w 13798 1279 26317
  · omega
  · omega
  · exact w 13801 499 27103
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13810 193 27427
  · omega
  · omega
  · exact w 13813 349 27277
  · omega
  · omega
  · exact w 13816 1693 25939
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13825 223 27427
  · omega
  · omega
  · exact w 13828 229 27427
  · omega
  · omega
  · exact w 13831 1663 25999
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13840 967 26713
  · omega
  · omega
  · exact w 13843 739 26947
  · omega
  · omega
  · exact w 13846 1009 26683
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13855 13 27697
  · omega
  · omega
  · exact w 13858 19 27697
  · omega
  · omega
  · exact w 13861 1009 26713
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13870 7 27733
  · omega
  · omega
  · exact w 13873 7 27739
  · omega
  · omega
  · exact w 13876 13 27739
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13885 7 27763
  · omega
  · omega
  · exact w 13888 37 27739
  · omega
  · omega
  · exact w 13891 19 27763
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13900 37 27763
  · omega
  · omega
  · exact w 13903 7 27799
  · omega
  · omega
  · exact w 13906 13 27799
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13915 7 27823
  · omega
  · omega
  · exact w 13918 37 27799
  · omega
  · omega
  · exact w 13921 19 27823
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13930 13 27847
  · omega
  · omega
  · exact w 13933 19 27847
  · omega
  · omega
  · exact w 13936 109 27763
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13945 43 27847
  · omega
  · omega
  · exact w 13948 97 27799
  · omega
  · omega
  · exact w 13951 79 27823
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13960 97 27823
  · omega
  · omega
  · exact w 13963 79 27847
  · omega
  · omega
  · exact w 13966 109 27823
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13975 7 27943
  · omega
  · omega
  · exact w 13978 109 27847
  · omega
  · omega
  · exact w 13981 19 27943
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 13990 37 27943
  · omega
  · omega
  · exact w 13993 1429 26557
  · omega
  · omega
  · exact w 13996 193 27799
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14005 13 27997
  · omega
  · omega
  · exact w 14008 19 27997
  · omega
  · omega
  · exact w 14011 79 27943
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14020 13 28027
  · omega
  · omega
  · exact w 14023 19 28027
  · omega
  · omega
  · exact w 14026 109 27943
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14035 43 28027
  · omega
  · omega
  · exact w 14038 79 27997
  · omega
  · omega
  · exact w 14041 349 27733
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14050 103 27997
  · omega
  · omega
  · exact w 14053 79 28027
  · omega
  · omega
  · exact w 14056 313 27799
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14065 103 28027
  · omega
  · omega
  · exact w 14068 109 28027
  · omega
  · omega
  · exact w 14071 379 27763
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14072 : ∀ m : ℕ, 14072 ≤ m → m ≤ 14571 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14080 163 27997
  · omega
  · omega
  · exact w 14083 739 27427
  · omega
  · omega
  · exact w 14086 229 27943
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14095 163 28027
  · omega
  · omega
  · exact w 14098 349 27847
  · omega
  · omega
  · exact w 14101 379 27823
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14110 193 28027
  · omega
  · omega
  · exact w 14113 229 27997
  · omega
  · omega
  · exact w 14116 499 27733
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14125 223 28027
  · omega
  · omega
  · exact w 14128 229 28027
  · omega
  · omega
  · exact w 14131 439 27823
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14140 457 27823
  · omega
  · omega
  · exact w 14143 7 28279
  · omega
  · omega
  · exact w 14146 13 28279
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14155 313 27997
  · omega
  · omega
  · exact w 14158 37 28279
  · omega
  · omega
  · exact w 14161 43 28279
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14170 313 28027
  · omega
  · omega
  · exact w 14173 67 28279
  · omega
  · omega
  · exact w 14176 613 27739
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14185 673 27697
  · omega
  · omega
  · exact w 14188 97 28279
  · omega
  · omega
  · exact w 14191 103 28279
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14200 457 27943
  · omega
  · omega
  · exact w 14203 127 28279
  · omega
  · omega
  · exact w 14206 613 27799
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14215 487 27943
  · omega
  · omega
  · exact w 14218 7 28429
  · omega
  · omega
  · exact w 14221 13 28429
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14230 463 27997
  · omega
  · omega
  · exact w 14233 37 28429
  · omega
  · omega
  · exact w 14236 43 28429
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14245 463 28027
  · omega
  · omega
  · exact w 14248 67 28429
  · omega
  · omega
  · exact w 14251 223 28279
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14260 7 28513
  · omega
  · omega
  · exact w 14263 97 28429
  · omega
  · omega
  · exact w 14266 19 28513
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14275 13 28537
  · omega
  · omega
  · exact w 14278 19 28537
  · omega
  · omega
  · exact w 14281 739 27823
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14290 43 28537
  · omega
  · omega
  · exact w 14293 307 28279
  · omega
  · omega
  · exact w 14296 79 28513
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14305 7 28603
  · omega
  · omega
  · exact w 14308 79 28537
  · omega
  · omega
  · exact w 14311 19 28603
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14320 13 28627
  · omega
  · omega
  · exact w 14323 19 28627
  · omega
  · omega
  · exact w 14326 223 28429
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14335 13 28657
  · omega
  · omega
  · exact w 14338 19 28657
  · omega
  · omega
  · exact w 14341 79 28603
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14350 43 28657
  · omega
  · omega
  · exact w 14353 79 28627
  · omega
  · omega
  · exact w 14356 109 28603
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14365 103 28627
  · omega
  · omega
  · exact w 14368 79 28657
  · omega
  · omega
  · exact w 14371 229 28513
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14380 103 28657
  · omega
  · omega
  · exact w 14383 109 28657
  · omega
  · omega
  · exact w 14386 1009 27763
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14395 163 28627
  · omega
  · omega
  · exact w 14398 7 28789
  · omega
  · omega
  · exact w 14401 13 28789
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14410 7 28813
  · omega
  · omega
  · exact w 14413 37 28789
  · omega
  · omega
  · exact w 14416 19 28813
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14425 37 28813
  · omega
  · omega
  · exact w 14428 67 28789
  · omega
  · omega
  · exact w 14431 349 28513
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14440 13 28867
  · omega
  · omega
  · exact w 14443 19 28867
  · omega
  · omega
  · exact w 14446 79 28813
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14455 43 28867
  · omega
  · omega
  · exact w 14458 127 28789
  · omega
  · omega
  · exact w 14461 109 28813
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14470 127 28813
  · omega
  · omega
  · exact w 14473 79 28867
  · omega
  · omega
  · exact w 14476 163 28789
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14485 103 28867
  · omega
  · omega
  · exact w 14488 109 28867
  · omega
  · omega
  · exact w 14491 193 28789
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14500 397 28603
  · omega
  · omega
  · exact w 14503 349 28657
  · omega
  · omega
  · exact w 14506 223 28789
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14515 7 29023
  · omega
  · omega
  · exact w 14518 19 29017
  · omega
  · omega
  · exact w 14521 19 29023
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14530 37 29023
  · omega
  · omega
  · exact w 14533 7 29059
  · omega
  · omega
  · exact w 14536 13 29059
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14545 67 29023
  · omega
  · omega
  · exact w 14548 37 29059
  · omega
  · omega
  · exact w 14551 43 29059
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14560 97 29023
  · omega
  · omega
  · exact w 14563 67 29059
  · omega
  · omega
  · exact w 14566 109 29023
  · omega
  · omega
  · omega
  · omega
  · omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14572 : ∀ m : ℕ, 14572 ≤ m → m ≤ 15071 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · omega
  · omega
  · exact w 14575 127 29023
  · omega
  · omega
  · exact w 14578 97 29059
  · omega
  · omega
  · exact w 14581 103 29059
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14590 163 29017
  · omega
  · omega
  · exact w 14593 127 29059
  · omega
  · omega
  · exact w 14596 379 28813
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14605 193 29017
  · omega
  · omega
  · exact w 14608 349 28867
  · omega
  · omega
  · exact w 14611 163 29059
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14620 223 29017
  · omega
  · omega
  · exact w 14623 229 29017
  · omega
  · omega
  · exact w 14626 193 29059
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14635 457 28813
  · omega
  · omega
  · exact w 14638 487 28789
  · omega
  · omega
  · exact w 14641 223 29059
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14650 277 29023
  · omega
  · omega
  · exact w 14653 439 28867
  · omega
  · omega
  · exact w 14656 499 28813
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14665 307 29023
  · omega
  · omega
  · exact w 14668 277 29059
  · omega
  · omega
  · exact w 14671 739 28603
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14680 757 28603
  · omega
  · omega
  · exact w 14683 307 29059
  · omega
  · omega
  · exact w 14686 313 29059
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14695 7 29383
  · omega
  · omega
  · exact w 14698 379 29017
  · omega
  · omega
  · exact w 14701 19 29383
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14710 37 29383
  · omega
  · omega
  · exact w 14713 769 28657
  · omega
  · omega
  · exact w 14716 643 28789
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14725 67 29383
  · omega
  · omega
  · exact w 14728 397 29059
  · omega
  · omega
  · exact w 14731 79 29383
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14740 97 29383
  · omega
  · omega
  · exact w 14743 859 28627
  · omega
  · omega
  · exact w 14746 109 29383
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14755 127 29383
  · omega
  · omega
  · exact w 14758 457 29059
  · omega
  · omega
  · exact w 14761 463 29059
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14770 13 29527
  · omega
  · omega
  · exact w 14773 19 29527
  · omega
  · omega
  · exact w 14776 739 28813
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14785 43 29527
  · omega
  · omega
  · exact w 14788 7 29569
  · omega
  · omega
  · exact w 14791 13 29569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14800 1087 28513
  · omega
  · omega
  · exact w 14803 37 29569
  · omega
  · omega
  · exact w 14806 43 29569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14815 103 29527
  · omega
  · omega
  · exact w 14818 7 29629
  · omega
  · omega
  · exact w 14821 13 29629
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14830 277 29383
  · omega
  · omega
  · exact w 14833 37 29629
  · omega
  · omega
  · exact w 14836 43 29629
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14845 163 29527
  · omega
  · omega
  · exact w 14848 67 29629
  · omega
  · omega
  · exact w 14851 643 29059
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14860 193 29527
  · omega
  · omega
  · exact w 14863 97 29629
  · omega
  · omega
  · exact w 14866 103 29629
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14875 223 29527
  · omega
  · omega
  · exact w 14878 127 29629
  · omega
  · omega
  · exact w 14881 193 29569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14890 397 29383
  · omega
  · omega
  · exact w 14893 769 29017
  · omega
  · omega
  · exact w 14896 163 29629
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14905 1297 28513
  · omega
  · omega
  · exact w 14908 757 29059
  · omega
  · omega
  · exact w 14911 193 29629
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14920 7 29833
  · omega
  · omega
  · exact w 14923 277 29569
  · omega
  · omega
  · exact w 14926 19 29833
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14935 7 29863
  · omega
  · omega
  · exact w 14938 307 29569
  · omega
  · omega
  · exact w 14941 19 29863
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14950 37 29863
  · omega
  · omega
  · exact w 14953 277 29629
  · omega
  · omega
  · exact w 14956 79 29833
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14965 13 29917
  · omega
  · omega
  · exact w 14968 19 29917
  · omega
  · omega
  · exact w 14971 79 29863
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14980 43 29917
  · omega
  · omega
  · exact w 14983 397 29569
  · omega
  · omega
  · exact w 14986 109 29863
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 14995 127 29863
  · omega
  · omega
  · exact w 14998 79 29917
  · omega
  · omega
  · exact w 15001 1213 28789
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15010 103 29917
  · omega
  · omega
  · exact w 15013 109 29917
  · omega
  · omega
  · exact w 15016 463 29569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15025 1423 28627
  · omega
  · omega
  · exact w 15028 487 29569
  · omega
  · omega
  · exact w 15031 229 29833
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15040 163 29917
  · omega
  · omega
  · exact w 15043 457 29629
  · omega
  · omega
  · exact w 15046 229 29863
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15055 193 29917
  · omega
  · omega
  · exact w 15058 7 30109
  · omega
  · omega
  · exact w 15061 13 30109
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15070 7 30133
  · omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15072 : ∀ m : ℕ, 15072 ≤ m → m ≤ 15571 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · exact w 15073 37 30109
  · omega
  · omega
  · exact w 15076 19 30133
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15085 37 30133
  · omega
  · omega
  · exact w 15088 67 30109
  · omega
  · omega
  · exact w 15091 349 29833
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15100 67 30133
  · omega
  · omega
  · exact w 15103 97 30109
  · omega
  · omega
  · exact w 15106 79 30133
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15115 97 30133
  · omega
  · omega
  · exact w 15118 127 30109
  · omega
  · omega
  · exact w 15121 109 30133
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15130 127 30133
  · omega
  · omega
  · exact w 15133 349 29917
  · omega
  · omega
  · exact w 15136 163 30109
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15145 457 29833
  · omega
  · omega
  · exact w 15148 379 29917
  · omega
  · omega
  · exact w 15151 193 30109
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15160 457 29863
  · omega
  · omega
  · exact w 15163 7 30319
  · omega
  · omega
  · exact w 15166 13 30319
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15175 487 29863
  · omega
  · omega
  · exact w 15178 37 30319
  · omega
  · omega
  · exact w 15181 43 30319
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15190 463 29917
  · omega
  · omega
  · exact w 15193 67 30319
  · omega
  · omega
  · exact w 15196 823 29569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15205 277 30133
  · omega
  · omega
  · exact w 15208 97 30319
  · omega
  · omega
  · exact w 15211 103 30319
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15220 13 30427
  · omega
  · omega
  · exact w 15223 19 30427
  · omega
  · omega
  · exact w 15226 823 29629
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15235 43 30427
  · omega
  · omega
  · exact w 15238 907 29569
  · omega
  · omega
  · exact w 15241 163 30319
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15250 7 30493
  · omega
  · omega
  · exact w 15253 79 30427
  · omega
  · omega
  · exact w 15256 19 30493
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15265 37 30493
  · omega
  · omega
  · exact w 15268 109 30427
  · omega
  · omega
  · exact w 15271 223 30319
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15280 7 30553
  · omega
  · omega
  · exact w 15283 457 30109
  · omega
  · omega
  · exact w 15286 19 30553
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15295 37 30553
  · omega
  · omega
  · exact w 15298 277 30319
  · omega
  · omega
  · exact w 15301 109 30493
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15310 67 30553
  · omega
  · omega
  · exact w 15313 307 30319
  · omega
  · omega
  · exact w 15316 79 30553
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15325 97 30553
  · omega
  · omega
  · exact w 15328 229 30427
  · omega
  · omega
  · exact w 15331 109 30553
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15340 127 30553
  · omega
  · omega
  · exact w 15343 769 29917
  · omega
  · omega
  · exact w 15346 859 29833
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15355 7 30703
  · omega
  · omega
  · exact w 15358 397 30319
  · omega
  · omega
  · exact w 15361 19 30703
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15370 37 30703
  · omega
  · omega
  · exact w 15373 2749 27997
  · omega
  · omega
  · exact w 15376 643 30109
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15385 67 30703
  · omega
  · omega
  · exact w 15388 349 30427
  · omega
  · omega
  · exact w 15391 79 30703
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15400 97 30703
  · omega
  · omega
  · exact w 15403 379 30427
  · omega
  · omega
  · exact w 15406 109 30703
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15415 127 30703
  · omega
  · omega
  · exact w 15418 3037 27799
  · omega
  · omega
  · exact w 15421 349 30493
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15430 307 30553
  · omega
  · omega
  · exact w 15433 439 30427
  · omega
  · omega
  · exact w 15436 379 30493
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15445 397 30493
  · omega
  · omega
  · exact w 15448 2239 28657
  · omega
  · omega
  · exact w 15451 349 30553
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15460 1087 29833
  · omega
  · omega
  · exact w 15463 499 30427
  · omega
  · omega
  · exact w 15466 229 30703
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15475 13 30937
  · omega
  · omega
  · exact w 15478 19 30937
  · omega
  · omega
  · exact w 15481 643 30319
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15490 43 30937
  · omega
  · omega
  · exact w 15493 877 30109
  · omega
  · omega
  · exact w 15496 439 30553
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15505 307 30703
  · omega
  · omega
  · exact w 15508 79 30937
  · omega
  · omega
  · exact w 15511 1999 29023
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15520 103 30937
  · omega
  · omega
  · exact w 15523 109 30937
  · omega
  · omega
  · exact w 15526 349 30703
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15535 643 30427
  · omega
  · omega
  · exact w 15538 757 30319
  · omega
  · omega
  · exact w 15541 379 30703
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15550 163 30937
  · omega
  · omega
  · exact w 15553 1579 29527
  · omega
  · omega
  · exact w 15556 1279 29833
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15565 193 30937
  · omega
  · omega
  · exact w 15568 1567 29569
  · omega
  · omega
  · exact w 15571 439 30703
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15572 : ∀ m : ℕ, 15572 ≤ m → m ≤ 16071 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15580 13 31147
  · omega
  · omega
  · exact w 15583 19 31147
  · omega
  · omega
  · exact w 15586 853 30319
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15595 13 31177
  · omega
  · omega
  · exact w 15598 7 31189
  · omega
  · omega
  · exact w 15601 13 31189
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15610 43 31177
  · omega
  · omega
  · exact w 15613 7 31219
  · omega
  · omega
  · exact w 15616 13 31219
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15625 103 31147
  · omega
  · omega
  · exact w 15628 7 31249
  · omega
  · omega
  · exact w 15631 13 31249
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15640 13 31267
  · omega
  · omega
  · exact w 15643 19 31267
  · omega
  · omega
  · exact w 15646 43 31249
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15655 43 31267
  · omega
  · omega
  · exact w 15658 67 31249
  · omega
  · omega
  · exact w 15661 103 31219
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15670 7 31333
  · omega
  · omega
  · exact w 15673 79 31267
  · omega
  · omega
  · exact w 15676 19 31333
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15685 37 31333
  · omega
  · omega
  · exact w 15688 109 31267
  · omega
  · omega
  · exact w 15691 163 31219
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15700 7 31393
  · omega
  · omega
  · exact w 15703 19 31387
  · omega
  · omega
  · exact w 15706 19 31393
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15715 37 31393
  · omega
  · omega
  · exact w 15718 499 30937
  · omega
  · omega
  · exact w 15721 109 31333
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15730 67 31393
  · omega
  · omega
  · exact w 15733 79 31387
  · omega
  · omega
  · exact w 15736 79 31393
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15745 13 31477
  · omega
  · omega
  · exact w 15748 19 31477
  · omega
  · omega
  · exact w 15751 109 31393
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15760 7 31513
  · omega
  · omega
  · exact w 15763 277 31249
  · omega
  · omega
  · exact w 15766 19 31513
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15775 7 31543
  · omega
  · omega
  · exact w 15778 79 31477
  · omega
  · omega
  · exact w 15781 19 31543
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15790 37 31543
  · omega
  · omega
  · exact w 15793 109 31477
  · omega
  · omega
  · exact w 15796 79 31513
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15805 67 31543
  · omega
  · omega
  · exact w 15808 229 31387
  · omega
  · omega
  · exact w 15811 79 31543
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15820 97 31543
  · omega
  · omega
  · exact w 15823 379 31267
  · omega
  · omega
  · exact w 15826 109 31543
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15835 7 31663
  · omega
  · omega
  · exact w 15838 457 31219
  · omega
  · omega
  · exact w 15841 19 31663
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15850 37 31663
  · omega
  · omega
  · exact w 15853 229 31477
  · omega
  · omega
  · exact w 15856 379 31333
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15865 7 31723
  · omega
  · omega
  · exact w 15868 349 31387
  · omega
  · omega
  · exact w 15871 19 31723
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15880 37 31723
  · omega
  · omega
  · exact w 15883 379 31387
  · omega
  · omega
  · exact w 15886 109 31663
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15895 67 31723
  · omega
  · omega
  · exact w 15898 859 30937
  · omega
  · omega
  · exact w 15901 79 31723
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15910 97 31723
  · omega
  · omega
  · exact w 15913 349 31477
  · omega
  · omega
  · exact w 15916 109 31723
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15925 127 31723
  · omega
  · omega
  · exact w 15928 379 31477
  · omega
  · omega
  · exact w 15931 349 31513
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15940 487 31393
  · omega
  · omega
  · exact w 15943 499 31387
  · omega
  · omega
  · exact w 15946 229 31663
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15955 397 31513
  · omega
  · omega
  · exact w 15958 439 31477
  · omega
  · omega
  · exact w 15961 379 31543
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15970 277 31663
  · omega
  · omega
  · exact w 15973 757 31189
  · omega
  · omega
  · exact w 15976 229 31723
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 15985 307 31663
  · omega
  · omega
  · exact w 15988 499 31477
  · omega
  · omega
  · exact w 15991 439 31543
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16000 277 31723
  · omega
  · omega
  · exact w 16003 739 31267
  · omega
  · omega
  · exact w 16006 349 31663
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16015 307 31723
  · omega
  · omega
  · exact w 16018 769 31267
  · omega
  · omega
  · exact w 16021 379 31663
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16030 397 31663
  · omega
  · omega
  · exact w 16033 7 32059
  · omega
  · omega
  · exact w 16036 13 32059
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16045 613 31477
  · omega
  · omega
  · exact w 16048 37 32059
  · omega
  · omega
  · exact w 16051 43 32059
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16060 397 31723
  · omega
  · omega
  · exact w 16063 67 32059
  · omega
  · omega
  · exact w 16066 739 31393
  · omega
  · omega
  · omega
  · omega
  · omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C16072 : ∀ m : ℕ, 16072 ≤ m → m ≤ 16571 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · omega
  · omega
  · exact w 16075 487 31663
  · omega
  · omega
  · exact w 16078 97 32059
  · omega
  · omega
  · exact w 16081 103 32059
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16090 457 31723
  · omega
  · omega
  · exact w 16093 127 32059
  · omega
  · omega
  · exact w 16096 859 31333
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16105 487 31723
  · omega
  · omega
  · exact w 16108 739 31477
  · omega
  · omega
  · exact w 16111 163 32059
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16120 7 32233
  · omega
  · omega
  · exact w 16123 769 31477
  · omega
  · omega
  · exact w 16126 19 32233
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16135 13 32257
  · omega
  · omega
  · exact w 16138 19 32257
  · omega
  · omega
  · exact w 16141 223 32059
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16150 43 32257
  · omega
  · omega
  · exact w 16153 7 32299
  · omega
  · omega
  · exact w 16156 13 32299
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16165 7 32323
  · omega
  · omega
  · exact w 16168 37 32299
  · omega
  · omega
  · exact w 16171 19 32323
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16180 37 32323
  · omega
  · omega
  · exact w 16183 7 32359
  · omega
  · omega
  · exact w 16186 13 32359
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16195 13 32377
  · omega
  · omega
  · exact w 16198 19 32377
  · omega
  · omega
  · exact w 16201 43 32359
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16210 43 32377
  · omega
  · omega
  · exact w 16213 67 32359
  · omega
  · omega
  · exact w 16216 109 32323
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16225 127 32323
  · omega
  · omega
  · exact w 16228 79 32377
  · omega
  · omega
  · exact w 16231 103 32359
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16240 103 32377
  · omega
  · omega
  · exact w 16243 109 32377
  · omega
  · omega
  · exact w 16246 193 32299
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16255 7 32503
  · omega
  · omega
  · exact w 16258 457 32059
  · omega
  · omega
  · exact w 16261 19 32503
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16270 7 32533
  · omega
  · omega
  · exact w 16273 487 32059
  · omega
  · omega
  · exact w 16276 19 32533
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16285 37 32533
  · omega
  · omega
  · exact w 16288 7 32569
  · omega
  · omega
  · exact w 16291 13 32569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16300 67 32533
  · omega
  · omega
  · exact w 16303 37 32569
  · omega
  · omega
  · exact w 16306 43 32569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16315 97 32533
  · omega
  · omega
  · exact w 16318 67 32569
  · omega
  · omega
  · exact w 16321 109 32533
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16330 127 32533
  · omega
  · omega
  · exact w 16333 97 32569
  · omega
  · omega
  · exact w 16336 103 32569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16345 313 32377
  · omega
  · omega
  · exact w 16348 127 32569
  · omega
  · omega
  · exact w 16351 379 32323
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16360 7 32713
  · omega
  · omega
  · exact w 16363 349 32377
  · omega
  · omega
  · exact w 16366 19 32713
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16375 37 32713
  · omega
  · omega
  · exact w 16378 379 32377
  · omega
  · omega
  · exact w 16381 193 32569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16390 67 32713
  · omega
  · omega
  · exact w 16393 7 32779
  · omega
  · omega
  · exact w 16396 13 32779
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16405 13 32797
  · omega
  · omega
  · exact w 16408 19 32797
  · omega
  · omega
  · exact w 16411 43 32779
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16420 43 32797
  · omega
  · omega
  · exact w 16423 7 32839
  · omega
  · omega
  · exact w 16426 13 32839
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16435 613 32257
  · omega
  · omega
  · exact w 16438 37 32839
  · omega
  · omega
  · exact w 16441 43 32839
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16450 103 32797
  · omega
  · omega
  · exact w 16453 67 32839
  · omega
  · omega
  · exact w 16456 379 32533
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16465 397 32533
  · omega
  · omega
  · exact w 16468 97 32839
  · omega
  · omega
  · exact w 16471 103 32839
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16480 163 32797
  · omega
  · omega
  · exact w 16483 127 32839
  · omega
  · omega
  · exact w 16486 193 32779
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16495 7 32983
  · omega
  · omega
  · exact w 16498 739 32257
  · omega
  · omega
  · exact w 16501 19 32983
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16510 37 32983
  · omega
  · omega
  · exact w 16513 229 32797
  · omega
  · omega
  · exact w 16516 193 32839
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16525 67 32983
  · omega
  · omega
  · exact w 16528 7 33049
  · omega
  · omega
  · exact w 16531 13 33049
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16540 97 32983
  · omega
  · omega
  · exact w 16543 37 33049
  · omega
  · omega
  · exact w 16546 43 33049
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16555 127 32983
  · omega
  · omega
  · exact w 16558 67 33049
  · omega
  · omega
  · exact w 16561 823 32299
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16570 883 32257
  · omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C16572 : ∀ m : ℕ, 16572 ≤ m → m ≤ 17071 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · exact w 16573 97 33049
  · omega
  · omega
  · exact w 16576 103 33049
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16585 457 32713
  · omega
  · omega
  · exact w 16588 127 33049
  · omega
  · omega
  · exact w 16591 613 32569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16600 487 32713
  · omega
  · omega
  · exact w 16603 7 33199
  · omega
  · omega
  · exact w 16606 13 33199
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16615 853 32377
  · omega
  · omega
  · exact w 16618 37 33199
  · omega
  · omega
  · exact w 16621 43 33199
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16630 277 32983
  · omega
  · omega
  · exact w 16633 67 33199
  · omega
  · omega
  · exact w 16636 223 33049
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16645 307 32983
  · omega
  · omega
  · exact w 16648 97 33199
  · omega
  · omega
  · exact w 16651 103 33199
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16660 1087 32233
  · omega
  · omega
  · exact w 16663 127 33199
  · omega
  · omega
  · exact w 16666 349 32983
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16675 7 33343
  · omega
  · omega
  · exact w 16678 7 33349
  · omega
  · omega
  · exact w 16681 13 33349
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16690 37 33343
  · omega
  · omega
  · exact w 16693 37 33349
  · omega
  · omega
  · exact w 16696 43 33349
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16705 67 33343
  · omega
  · omega
  · exact w 16708 7 33409
  · omega
  · omega
  · exact w 16711 13 33409
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16720 97 33343
  · omega
  · omega
  · exact w 16723 37 33409
  · omega
  · omega
  · exact w 16726 43 33409
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16735 13 33457
  · omega
  · omega
  · exact w 16738 19 33457
  · omega
  · omega
  · exact w 16741 499 32983
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16750 43 33457
  · omega
  · omega
  · exact w 16753 97 33409
  · omega
  · omega
  · exact w 16756 103 33409
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16765 1297 32233
  · omega
  · omega
  · exact w 16768 7 33529
  · omega
  · omega
  · exact w 16771 13 33529
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16780 103 33457
  · omega
  · omega
  · exact w 16783 37 33529
  · omega
  · omega
  · exact w 16786 43 33529
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16795 13 33577
  · omega
  · omega
  · exact w 16798 19 33577
  · omega
  · omega
  · exact w 16801 193 33409
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16810 7 33613
  · omega
  · omega
  · exact w 16813 7 33619
  · omega
  · omega
  · exact w 16816 13 33619
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16825 13 33637
  · omega
  · omega
  · exact w 16828 19 33637
  · omega
  · omega
  · exact w 16831 43 33619
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16840 43 33637
  · omega
  · omega
  · exact w 16843 67 33619
  · omega
  · omega
  · exact w 16846 79 33613
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16855 97 33613
  · omega
  · omega
  · exact w 16858 79 33637
  · omega
  · omega
  · exact w 16861 103 33619
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16870 103 33637
  · omega
  · omega
  · exact w 16873 109 33637
  · omega
  · omega
  · exact w 16876 223 33529
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16885 193 33577
  · omega
  · omega
  · exact w 16888 7 33769
  · omega
  · omega
  · exact w 16891 13 33769
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16900 163 33637
  · omega
  · omega
  · exact w 16903 37 33769
  · omega
  · omega
  · exact w 16906 43 33769
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16915 193 33637
  · omega
  · omega
  · exact w 16918 67 33769
  · omega
  · omega
  · exact w 16921 223 33619
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16930 223 33637
  · omega
  · omega
  · exact w 16933 97 33769
  · omega
  · omega
  · exact w 16936 103 33769
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16945 277 33613
  · omega
  · omega
  · exact w 16948 7 33889
  · omega
  · omega
  · exact w 16951 13 33889
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16960 307 33613
  · omega
  · omega
  · exact w 16963 37 33889
  · omega
  · omega
  · exact w 16966 43 33889
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16975 13 33937
  · omega
  · omega
  · exact w 16978 19 33937
  · omega
  · omega
  · exact w 16981 193 33769
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 16990 43 33937
  · omega
  · omega
  · exact w 16993 97 33889
  · omega
  · omega
  · exact w 16996 103 33889
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17005 397 33613
  · omega
  · omega
  · exact w 17008 79 33937
  · omega
  · omega
  · exact w 17011 613 33409
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17020 103 33937
  · omega
  · omega
  · exact w 17023 109 33937
  · omega
  · omega
  · exact w 17026 163 33889
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17035 13 34057
  · omega
  · omega
  · exact w 17038 19 34057
  · omega
  · omega
  · exact w 17041 193 33889
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17050 43 34057
  · omega
  · omega
  · exact w 17053 487 33619
  · omega
  · omega
  · exact w 17056 223 33889
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17065 7 34123
  · omega
  · omega
  · exact w 17068 79 34057
  · omega
  · omega
  · exact w 17071 19 34123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C17072 : ∀ m : ℕ, 17072 ≤ m → m ≤ 17571 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17080 37 34123
  · omega
  · omega
  · exact w 17083 109 34057
  · omega
  · omega
  · exact w 17086 643 33529
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17095 67 34123
  · omega
  · omega
  · exact w 17098 307 33889
  · omega
  · omega
  · exact w 17101 79 34123
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17110 7 34213
  · omega
  · omega
  · exact w 17113 457 33769
  · omega
  · omega
  · exact w 17116 19 34213
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17125 37 34213
  · omega
  · omega
  · exact w 17128 487 33769
  · omega
  · omega
  · exact w 17131 643 33619
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17140 67 34213
  · omega
  · omega
  · exact w 17143 229 34057
  · omega
  · omega
  · exact w 17146 79 34213
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17155 13 34297
  · omega
  · omega
  · exact w 17158 19 34297
  · omega
  · omega
  · exact w 17161 109 34213
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17170 43 34297
  · omega
  · omega
  · exact w 17173 457 33889
  · omega
  · omega
  · exact w 17176 229 34123
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17185 313 34057
  · omega
  · omega
  · exact w 17188 79 34297
  · omega
  · omega
  · exact w 17191 613 33769
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17200 103 34297
  · omega
  · omega
  · exact w 17203 109 34297
  · omega
  · omega
  · exact w 17206 643 33769
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17215 307 34123
  · omega
  · omega
  · exact w 17218 379 34057
  · omega
  · omega
  · exact w 17221 229 34213
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17230 163 34297
  · omega
  · omega
  · exact w 17233 937 33529
  · omega
  · omega
  · exact w 17236 349 34123
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17245 7 34483
  · omega
  · omega
  · exact w 17248 439 34057
  · omega
  · omega
  · exact w 17251 19 34483
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17260 37 34483
  · omega
  · omega
  · exact w 17263 229 34297
  · omega
  · omega
  · exact w 17266 643 33889
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17275 67 34483
  · omega
  · omega
  · exact w 17278 499 34057
  · omega
  · omega
  · exact w 17281 79 34483
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17290 97 34483
  · omega
  · omega
  · exact w 17293 967 33619
  · omega
  · omega
  · exact w 17296 109 34483
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17305 7 34603
  · omega
  · omega
  · exact w 17308 1087 33529
  · omega
  · omega
  · exact w 17311 19 34603
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17320 37 34603
  · omega
  · omega
  · exact w 17323 349 34297
  · omega
  · omega
  · exact w 17326 439 34213
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17335 67 34603
  · omega
  · omega
  · exact w 17338 379 34297
  · omega
  · omega
  · exact w 17341 79 34603
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17350 97 34603
  · omega
  · omega
  · exact w 17353 769 33937
  · omega
  · omega
  · exact w 17356 109 34603
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17365 127 34603
  · omega
  · omega
  · exact w 17368 439 34297
  · omega
  · omega
  · exact w 17371 853 33889
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17380 277 34483
  · omega
  · omega
  · exact w 17383 7 34759
  · omega
  · omega
  · exact w 17386 13 34759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17395 307 34483
  · omega
  · omega
  · exact w 17398 37 34759
  · omega
  · omega
  · exact w 17401 43 34759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17410 883 33937
  · omega
  · omega
  · exact w 17413 67 34759
  · omega
  · omega
  · exact w 17416 229 34603
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17425 7 34843
  · omega
  · omega
  · exact w 17428 97 34759
  · omega
  · omega
  · exact w 17431 19 34843
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17440 37 34843
  · omega
  · omega
  · exact w 17443 127 34759
  · omega
  · omega
  · exact w 17446 769 34123
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17455 67 34843
  · omega
  · omega
  · exact w 17458 859 34057
  · omega
  · omega
  · exact w 17461 79 34843
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17470 97 34843
  · omega
  · omega
  · exact w 17473 1009 33937
  · omega
  · omega
  · exact w 17476 109 34843
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17485 127 34843
  · omega
  · omega
  · exact w 17488 1087 33889
  · omega
  · omega
  · exact w 17491 223 34759
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17500 397 34603
  · omega
  · omega
  · exact w 17503 1429 33577
  · omega
  · omega
  · exact w 17506 1483 33529
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17515 7 35023
  · omega
  · omega
  · exact w 17518 277 34759
  · omega
  · omega
  · exact w 17521 19 35023
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17530 37 35023
  · omega
  · omega
  · exact w 17533 307 34759
  · omega
  · omega
  · exact w 17536 229 34843
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17545 67 35023
  · omega
  · omega
  · exact w 17548 1567 33529
  · omega
  · omega
  · exact w 17551 79 35023
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17560 13 35107
  · omega
  · omega
  · exact w 17563 19 35107
  · omega
  · omega
  · exact w 17566 109 35023
  · omega
  · omega
  · omega
  · omega
  · omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C17572 : ∀ m : ℕ, 17572 ≤ m → m ≤ 18071 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · omega
  · omega
  · exact w 17575 43 35107
  · omega
  · omega
  · exact w 17578 7 35149
  · omega
  · omega
  · exact w 17581 13 35149
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17590 883 34297
  · omega
  · omega
  · exact w 17593 37 35149
  · omega
  · omega
  · exact w 17596 43 35149
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17605 103 35107
  · omega
  · omega
  · exact w 17608 67 35149
  · omega
  · omega
  · exact w 17611 379 34843
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17620 397 34843
  · omega
  · omega
  · exact w 17623 97 35149
  · omega
  · omega
  · exact w 17626 103 35149
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17635 163 35107
  · omega
  · omega
  · exact w 17638 127 35149
  · omega
  · omega
  · exact w 17641 439 34843
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17650 193 35107
  · omega
  · omega
  · exact w 17653 1009 34297
  · omega
  · omega
  · exact w 17656 163 35149
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17665 7 35323
  · omega
  · omega
  · exact w 17668 229 35107
  · omega
  · omega
  · exact w 17671 19 35323
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17680 37 35323
  · omega
  · omega
  · exact w 17683 1429 33937
  · omega
  · omega
  · exact w 17686 223 35149
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17695 67 35323
  · omega
  · omega
  · exact w 17698 1867 33529
  · omega
  · omega
  · exact w 17701 79 35323
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17710 97 35323
  · omega
  · omega
  · exact w 17713 7 35419
  · omega
  · omega
  · exact w 17716 13 35419
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17725 127 35323
  · omega
  · omega
  · exact w 17728 37 35419
  · omega
  · omega
  · exact w 17731 43 35419
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17740 457 35023
  · omega
  · omega
  · exact w 17743 67 35419
  · omega
  · omega
  · exact w 17746 1009 34483
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17755 487 35023
  · omega
  · omega
  · exact w 17758 97 35419
  · omega
  · omega
  · exact w 17761 103 35419
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17770 7 35533
  · omega
  · omega
  · exact w 17773 19 35527
  · omega
  · omega
  · exact w 17776 19 35533
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17785 37 35533
  · omega
  · omega
  · exact w 17788 7 35569
  · omega
  · omega
  · exact w 17791 13 35569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17800 7 35593
  · omega
  · omega
  · exact w 17803 37 35569
  · omega
  · omega
  · exact w 17806 19 35593
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17815 37 35593
  · omega
  · omega
  · exact w 17818 67 35569
  · omega
  · omega
  · exact w 17821 109 35533
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17830 67 35593
  · omega
  · omega
  · exact w 17833 97 35569
  · omega
  · omega
  · exact w 17836 79 35593
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17845 97 35593
  · omega
  · omega
  · exact w 17848 127 35569
  · omega
  · omega
  · exact w 17851 109 35593
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17860 127 35593
  · omega
  · omega
  · exact w 17863 307 35419
  · omega
  · omega
  · exact w 17866 163 35569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17875 223 35527
  · omega
  · omega
  · exact w 17878 229 35527
  · omega
  · omega
  · exact w 17881 193 35569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17890 457 35323
  · omega
  · omega
  · exact w 17893 1489 34297
  · omega
  · omega
  · exact w 17896 223 35569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17905 13 35797
  · omega
  · omega
  · exact w 17908 19 35797
  · omega
  · omega
  · exact w 17911 229 35593
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17920 43 35797
  · omega
  · omega
  · exact w 17923 277 35569
  · omega
  · omega
  · exact w 17926 1009 34843
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17935 277 35593
  · omega
  · omega
  · exact w 17938 79 35797
  · omega
  · omega
  · exact w 17941 313 35569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17950 103 35797
  · omega
  · omega
  · exact w 17953 109 35797
  · omega
  · omega
  · exact w 17956 379 35533
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17965 397 35533
  · omega
  · omega
  · exact w 17968 1999 33937
  · omega
  · omega
  · exact w 17971 349 35593
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17980 163 35797
  · omega
  · omega
  · exact w 17983 397 35569
  · omega
  · omega
  · exact w 17986 379 35593
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 17995 193 35797
  · omega
  · omega
  · exact w 17998 2377 33619
  · omega
  · omega
  · exact w 18001 853 35149
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18010 7 36013
  · omega
  · omega
  · exact w 18013 19 36007
  · omega
  · omega
  · exact w 18016 19 36013
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18025 37 36013
  · omega
  · omega
  · exact w 18028 487 35569
  · omega
  · omega
  · exact w 18031 643 35419
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18040 67 36013
  · omega
  · omega
  · exact w 18043 79 36007
  · omega
  · omega
  · exact w 18046 79 36013
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18055 97 36013
  · omega
  · omega
  · exact w 18058 109 36007
  · omega
  · omega
  · exact w 18061 109 36013
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18070 127 36013
  · omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C18072 : ∀ m : ℕ, 18072 ≤ m → m ≤ 18571 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · exact w 18073 349 35797
  · omega
  · omega
  · exact w 18076 1549 34603
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18085 163 36007
  · omega
  · omega
  · exact w 18088 379 35797
  · omega
  · omega
  · exact w 18091 613 35569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18100 13 36187
  · omega
  · omega
  · exact w 18103 19 36187
  · omega
  · omega
  · exact w 18106 643 35569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18115 43 36187
  · omega
  · omega
  · exact w 18118 229 36007
  · omega
  · omega
  · exact w 18121 229 36013
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18130 463 35797
  · omega
  · omega
  · exact w 18133 79 36187
  · omega
  · omega
  · exact w 18136 739 35533
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18145 103 36187
  · omega
  · omega
  · exact w 18148 109 36187
  · omega
  · omega
  · exact w 18151 769 35533
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18160 307 36013
  · omega
  · omega
  · exact w 18163 757 35569
  · omega
  · omega
  · exact w 18166 739 35593
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18175 163 36187
  · omega
  · omega
  · exact w 18178 349 36007
  · omega
  · omega
  · exact w 18181 349 36013
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18190 193 36187
  · omega
  · omega
  · exact w 18193 379 36007
  · omega
  · omega
  · exact w 18196 379 36013
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18205 223 36187
  · omega
  · omega
  · exact w 18208 229 36187
  · omega
  · omega
  · exact w 18211 853 35569
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18220 643 35797
  · omega
  · omega
  · exact w 18223 439 36007
  · omega
  · omega
  · exact w 18226 439 36013
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18235 457 36013
  · omega
  · omega
  · exact w 18238 7 36469
  · omega
  · omega
  · exact w 18241 13 36469
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18250 7 36493
  · omega
  · omega
  · exact w 18253 37 36469
  · omega
  · omega
  · exact w 18256 19 36493
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18265 7 36523
  · omega
  · omega
  · exact w 18268 67 36469
  · omega
  · omega
  · exact w 18271 19 36523
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18280 37 36523
  · omega
  · omega
  · exact w 18283 7 36559
  · omega
  · omega
  · exact w 18286 13 36559
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18295 7 36583
  · omega
  · omega
  · exact w 18298 37 36559
  · omega
  · omega
  · exact w 18301 19 36583
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18310 37 36583
  · omega
  · omega
  · exact w 18313 67 36559
  · omega
  · omega
  · exact w 18316 109 36523
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18325 67 36583
  · omega
  · omega
  · exact w 18328 97 36559
  · omega
  · omega
  · exact w 18331 79 36583
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18340 97 36583
  · omega
  · omega
  · exact w 18343 127 36559
  · omega
  · omega
  · exact w 18346 109 36583
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18355 127 36583
  · omega
  · omega
  · exact w 18358 7 36709
  · omega
  · omega
  · exact w 18361 13 36709
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18370 1213 35527
  · omega
  · omega
  · exact w 18373 37 36709
  · omega
  · omega
  · exact w 18376 43 36709
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18385 277 36493
  · omega
  · omega
  · exact w 18388 67 36709
  · omega
  · omega
  · exact w 18391 223 36559
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18400 13 36787
  · omega
  · omega
  · exact w 18403 19 36787
  · omega
  · omega
  · exact w 18406 103 36709
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18415 43 36787
  · omega
  · omega
  · exact w 18418 127 36709
  · omega
  · omega
  · exact w 18421 349 36493
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18430 277 36583
  · omega
  · omega
  · exact w 18433 79 36787
  · omega
  · omega
  · exact w 18436 163 36709
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18445 103 36787
  · omega
  · omega
  · exact w 18448 109 36787
  · omega
  · omega
  · exact w 18451 193 36709
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18460 397 36523
  · omega
  · omega
  · exact w 18463 7 36919
  · omega
  · omega
  · exact w 18466 13 36919
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18475 7 36943
  · omega
  · omega
  · exact w 18478 37 36919
  · omega
  · omega
  · exact w 18481 19 36943
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18490 37 36943
  · omega
  · omega
  · exact w 18493 67 36919
  · omega
  · omega
  · exact w 18496 499 36493
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18505 67 36943
  · omega
  · omega
  · exact w 18508 97 36919
  · omega
  · omega
  · exact w 18511 79 36943
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18520 97 36943
  · omega
  · omega
  · exact w 18523 127 36919
  · omega
  · omega
  · exact w 18526 109 36943
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18535 13 37057
  · omega
  · omega
  · exact w 18538 19 37057
  · omega
  · omega
  · exact w 18541 163 36919
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18550 43 37057
  · omega
  · omega
  · exact w 18553 397 36709
  · omega
  · omega
  · exact w 18556 193 36919
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18565 1597 35533
  · omega
  · omega
  · exact w 18568 79 37057
  · omega
  · omega
  · exact w 18571 223 36919
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C18572 : ∀ m : ℕ, 18572 ≤ m → m ≤ 19071 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18580 103 37057
  · omega
  · omega
  · exact w 18583 109 37057
  · omega
  · omega
  · exact w 18586 229 36943
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18595 1597 35593
  · omega
  · omega
  · exact w 18598 277 36919
  · omega
  · omega
  · exact w 18601 643 36559
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18610 163 37057
  · omega
  · omega
  · exact w 18613 307 36919
  · omega
  · omega
  · exact w 18616 313 36919
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18625 193 37057
  · omega
  · omega
  · exact w 18628 3319 33937
  · omega
  · omega
  · exact w 18631 739 36523
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18640 7 37273
  · omega
  · omega
  · exact w 18643 229 37057
  · omega
  · omega
  · exact w 18646 19 37273
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18655 37 37273
  · omega
  · omega
  · exact w 18658 7 37309
  · omega
  · omega
  · exact w 18661 13 37309
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18670 67 37273
  · omega
  · omega
  · exact w 18673 37 37309
  · omega
  · omega
  · exact w 18676 43 37309
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18685 13 37357
  · omega
  · omega
  · exact w 18688 19 37357
  · omega
  · omega
  · exact w 18691 109 37273
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18700 43 37357
  · omega
  · omega
  · exact w 18703 97 37309
  · omega
  · omega
  · exact w 18706 103 37309
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18715 487 36943
  · omega
  · omega
  · exact w 18718 79 37357
  · omega
  · omega
  · exact w 18721 499 36943
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18730 103 37357
  · omega
  · omega
  · exact w 18733 109 37357
  · omega
  · omega
  · exact w 18736 163 37309
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18745 907 36583
  · omega
  · omega
  · exact w 18748 7 37489
  · omega
  · omega
  · exact w 18751 13 37489
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18760 13 37507
  · omega
  · omega
  · exact w 18763 19 37507
  · omega
  · omega
  · exact w 18766 43 37489
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18775 43 37507
  · omega
  · omega
  · exact w 18778 67 37489
  · omega
  · omega
  · exact w 18781 643 36919
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18790 13 37567
  · omega
  · omega
  · exact w 18793 19 37567
  · omega
  · omega
  · exact w 18796 103 37489
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18805 43 37567
  · omega
  · omega
  · exact w 18808 109 37507
  · omega
  · omega
  · exact w 18811 313 37309
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18820 853 36787
  · omega
  · omega
  · exact w 18823 79 37567
  · omega
  · omega
  · exact w 18826 163 37489
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18835 103 37567
  · omega
  · omega
  · exact w 18838 109 37567
  · omega
  · omega
  · exact w 18841 193 37489
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18850 193 37507
  · omega
  · omega
  · exact w 18853 349 37357
  · omega
  · omega
  · exact w 18856 223 37489
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18865 163 37567
  · omega
  · omega
  · exact w 18868 229 37507
  · omega
  · omega
  · exact w 18871 823 36919
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18880 193 37567
  · omega
  · omega
  · exact w 18883 277 37489
  · omega
  · omega
  · exact w 18886 463 37309
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18895 223 37567
  · omega
  · omega
  · exact w 18898 229 37567
  · omega
  · omega
  · exact w 18901 313 37489
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18910 313 37507
  · omega
  · omega
  · exact w 18913 769 37057
  · omega
  · omega
  · exact w 18916 2239 35593
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18925 907 36943
  · omega
  · omega
  · exact w 18928 349 37507
  · omega
  · omega
  · exact w 18931 1279 36583
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18940 313 37567
  · omega
  · omega
  · exact w 18943 379 37507
  · omega
  · omega
  · exact w 18946 1423 36469
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18955 853 37057
  · omega
  · omega
  · exact w 18958 349 37567
  · omega
  · omega
  · exact w 18961 613 37309
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18970 883 37057
  · omega
  · omega
  · exact w 18973 379 37567
  · omega
  · omega
  · exact w 18976 463 37489
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 18985 7 37963
  · omega
  · omega
  · exact w 18988 487 37489
  · omega
  · omega
  · exact w 18991 19 37963
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19000 7 37993
  · omega
  · omega
  · exact w 19003 19 37987
  · omega
  · omega
  · exact w 19006 19 37993
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19015 37 37993
  · omega
  · omega
  · exact w 19018 1567 36469
  · omega
  · omega
  · exact w 19021 79 37963
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19030 67 37993
  · omega
  · omega
  · exact w 19033 79 37987
  · omega
  · omega
  · exact w 19036 79 37993
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19045 97 37993
  · omega
  · omega
  · exact w 19048 109 37987
  · omega
  · omega
  · exact w 19051 109 37993
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19060 127 37993
  · omega
  · omega
  · exact w 19063 769 37357
  · omega
  · omega
  · exact w 19066 643 37489
  · omega
  · omega
  · omega
  · omega
  · omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C19072 : ∀ m : ℕ, 19072 ≤ m → m ≤ 19571 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · omega
  · omega
  · exact w 19075 163 37987
  · omega
  · omega
  · exact w 19078 7 38149
  · omega
  · omega
  · exact w 19081 13 38149
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19090 193 37987
  · omega
  · omega
  · exact w 19093 37 38149
  · omega
  · omega
  · exact w 19096 43 38149
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19105 13 38197
  · omega
  · omega
  · exact w 19108 19 38197
  · omega
  · omega
  · exact w 19111 229 37993
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19120 43 38197
  · omega
  · omega
  · exact w 19123 97 38149
  · omega
  · omega
  · exact w 19126 103 38149
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19135 277 37993
  · omega
  · omega
  · exact w 19138 79 38197
  · omega
  · omega
  · exact w 19141 1009 37273
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19150 103 38197
  · omega
  · omega
  · exact w 19153 7 38299
  · omega
  · omega
  · exact w 19156 13 38299
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19165 13 38317
  · omega
  · omega
  · exact w 19168 7 38329
  · omega
  · omega
  · exact w 19171 13 38329
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19180 43 38317
  · omega
  · omega
  · exact w 19183 37 38329
  · omega
  · omega
  · exact w 19186 43 38329
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19195 193 38197
  · omega
  · omega
  · exact w 19198 67 38329
  · omega
  · omega
  · exact w 19201 103 38299
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19210 103 38317
  · omega
  · omega
  · exact w 19213 97 38329
  · omega
  · omega
  · exact w 19216 103 38329
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19225 457 37993
  · omega
  · omega
  · exact w 19228 7 38449
  · omega
  · omega
  · exact w 19231 13 38449
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19240 163 38317
  · omega
  · omega
  · exact w 19243 37 38449
  · omega
  · omega
  · exact w 19246 43 38449
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19255 193 38317
  · omega
  · omega
  · exact w 19258 67 38449
  · omega
  · omega
  · exact w 19261 193 38329
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19270 223 38317
  · omega
  · omega
  · exact w 19273 97 38449
  · omega
  · omega
  · exact w 19276 103 38449
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19285 13 38557
  · omega
  · omega
  · exact w 19288 19 38557
  · omega
  · omega
  · exact w 19291 1093 37489
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19300 43 38557
  · omega
  · omega
  · exact w 19303 277 38329
  · omega
  · omega
  · exact w 19306 163 38449
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19315 313 38317
  · omega
  · omega
  · exact w 19318 79 38557
  · omega
  · omega
  · exact w 19321 193 38449
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19330 103 38557
  · omega
  · omega
  · exact w 19333 109 38557
  · omega
  · omega
  · exact w 19336 223 38449
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19345 2683 36007
  · omega
  · omega
  · exact w 19348 379 38317
  · omega
  · omega
  · exact w 19351 739 37963
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19360 13 38707
  · omega
  · omega
  · exact w 19363 19 38707
  · omega
  · omega
  · exact w 19366 739 37993
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19375 43 38707
  · omega
  · omega
  · exact w 19378 307 38449
  · omega
  · omega
  · exact w 19381 313 38449
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19390 223 38557
  · omega
  · omega
  · exact w 19393 79 38707
  · omega
  · omega
  · exact w 19396 463 38329
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19405 103 38707
  · omega
  · omega
  · exact w 19408 109 38707
  · omega
  · omega
  · exact w 19411 673 38149
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19420 643 38197
  · omega
  · omega
  · exact w 19423 397 38449
  · omega
  · omega
  · exact w 19426 859 37993
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19435 163 38707
  · omega
  · omega
  · exact w 19438 1567 37309
  · omega
  · omega
  · exact w 19441 1609 37273
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19450 193 38707
  · omega
  · omega
  · exact w 19453 349 38557
  · omega
  · omega
  · exact w 19456 463 38449
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19465 13 38917
  · omega
  · omega
  · exact w 19468 19 38917
  · omega
  · omega
  · exact w 19471 613 38329
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19480 43 38917
  · omega
  · omega
  · exact w 19483 769 38197
  · omega
  · omega
  · exact w 19486 643 38329
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19495 673 38317
  · omega
  · omega
  · exact w 19498 79 38917
  · omega
  · omega
  · exact w 19501 673 38329
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19510 103 38917
  · omega
  · omega
  · exact w 19513 7 39019
  · omega
  · omega
  · exact w 19516 13 39019
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19525 7 39043
  · omega
  · omega
  · exact w 19528 37 39019
  · omega
  · omega
  · exact w 19531 19 39043
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19540 37 39043
  · omega
  · omega
  · exact w 19543 67 39019
  · omega
  · omega
  · exact w 19546 643 38449
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19555 7 39103
  · omega
  · omega
  · exact w 19558 97 39019
  · omega
  · omega
  · exact w 19561 19 39103
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19570 37 39103
  · omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C19572 : ∀ m : ℕ, 19572 ≤ m → m ≤ 20000 → m % 3 = 1 → (2 * m) % 5 < 3 → 
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  intro m h1 h2 x0 x1
  interval_cases m
  · omega
  · exact w 19573 127 39019
  · omega
  · omega
  · exact w 19576 109 39043
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19585 13 39157
  · omega
  · omega
  · exact w 19588 19 39157
  · omega
  · omega
  · exact w 19591 79 39103
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19600 43 39157
  · omega
  · omega
  · exact w 19603 499 38707
  · omega
  · omega
  · exact w 19606 109 39103
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19615 127 39103
  · omega
  · omega
  · exact w 19618 7 39229
  · omega
  · omega
  · exact w 19621 13 39229
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19630 103 39157
  · omega
  · omega
  · exact w 19633 37 39229
  · omega
  · omega
  · exact w 19636 43 39229
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19645 1093 38197
  · omega
  · omega
  · exact w 19648 67 39229
  · omega
  · omega
  · exact w 19651 853 38449
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19660 7 39313
  · omega
  · omega
  · exact w 19663 97 39229
  · omega
  · omega
  · exact w 19666 19 39313
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19675 37 39313
  · omega
  · omega
  · exact w 19678 127 39229
  · omega
  · omega
  · exact w 19681 1213 38149
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19690 13 39367
  · omega
  · omega
  · exact w 19693 19 39367
  · omega
  · omega
  · exact w 19696 79 39313
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19705 43 39367
  · omega
  · omega
  · exact w 19708 397 39019
  · omega
  · omega
  · exact w 19711 109 39313
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19720 127 39313
  · omega
  · omega
  · exact w 19723 7 39439
  · omega
  · omega
  · exact w 19726 13 39439
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19735 103 39367
  · omega
  · omega
  · exact w 19738 37 39439
  · omega
  · omega
  · exact w 19741 43 39439
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19750 397 39103
  · omega
  · omega
  · exact w 19753 7 39499
  · omega
  · omega
  · exact w 19756 13 39499
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19765 163 39367
  · omega
  · omega
  · exact w 19768 37 39499
  · omega
  · omega
  · exact w 19771 43 39499
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19780 193 39367
  · omega
  · omega
  · exact w 19783 67 39499
  · omega
  · omega
  · exact w 19786 1423 38149
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19795 223 39367
  · omega
  · omega
  · exact w 19798 97 39499
  · omega
  · omega
  · exact w 19801 103 39499
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19810 307 39313
  · omega
  · omega
  · exact w 19813 7 39619
  · omega
  · omega
  · exact w 19816 13 39619
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19825 1093 38557
  · omega
  · omega
  · exact w 19828 37 39619
  · omega
  · omega
  · exact w 19831 43 39619
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19840 13 39667
  · omega
  · omega
  · exact w 19843 19 39667
  · omega
  · omega
  · exact w 19846 193 39499
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19855 43 39667
  · omega
  · omega
  · exact w 19858 97 39619
  · omega
  · omega
  · exact w 19861 103 39619
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19870 823 38917
  · omega
  · omega
  · exact w 19873 79 39667
  · omega
  · omega
  · exact w 19876 313 39439
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19885 103 39667
  · omega
  · omega
  · exact w 19888 109 39667
  · omega
  · omega
  · exact w 19891 163 39619
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19900 487 39313
  · omega
  · omega
  · exact w 19903 307 39499
  · omega
  · omega
  · exact w 19906 193 39619
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19915 163 39667
  · omega
  · omega
  · exact w 19918 397 39439
  · omega
  · omega
  · exact w 19921 223 39619
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19930 193 39667
  · omega
  · omega
  · exact w 19933 499 39367
  · omega
  · omega
  · exact w 19936 643 39229
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19945 7 39883
  · omega
  · omega
  · exact w 19948 229 39667
  · omega
  · omega
  · exact w 19951 19 39883
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19960 37 39883
  · omega
  · omega
  · exact w 19963 307 39619
  · omega
  · omega
  · exact w 19966 313 39619
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19975 67 39883
  · omega
  · omega
  · exact w 19978 457 39499
  · omega
  · omega
  · exact w 19981 79 39883
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact w 19990 97 39883
  · omega
  · omega
  · exact w 19993 7 39979
  · omega
  · omega
  · exact w 19996 13 39979
  · omega
  · omega
  · omega
  · omega

end OMA.Sol_oeis_a159704_R1_H2_R1_H1

open OMA.Sol_oeis_a159704_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a159704_R1_H2_R1.H1 := by
  intro m h1 h2 x0 x1
  by_cases c5572 : m ≤ 6071
  · exact C5572 m (by omega) c5572 x0 x1
  by_cases c6072 : m ≤ 6571
  · exact C6072 m (by omega) c6072 x0 x1
  by_cases c6572 : m ≤ 7071
  · exact C6572 m (by omega) c6572 x0 x1
  by_cases c7072 : m ≤ 7571
  · exact C7072 m (by omega) c7072 x0 x1
  by_cases c7572 : m ≤ 8071
  · exact C7572 m (by omega) c7572 x0 x1
  by_cases c8072 : m ≤ 8571
  · exact C8072 m (by omega) c8072 x0 x1
  by_cases c8572 : m ≤ 9071
  · exact C8572 m (by omega) c8572 x0 x1
  by_cases c9072 : m ≤ 9571
  · exact C9072 m (by omega) c9072 x0 x1
  by_cases c9572 : m ≤ 10071
  · exact C9572 m (by omega) c9572 x0 x1
  by_cases c10072 : m ≤ 10571
  · exact C10072 m (by omega) c10072 x0 x1
  by_cases c10572 : m ≤ 11071
  · exact C10572 m (by omega) c10572 x0 x1
  by_cases c11072 : m ≤ 11571
  · exact C11072 m (by omega) c11072 x0 x1
  by_cases c11572 : m ≤ 12071
  · exact C11572 m (by omega) c11572 x0 x1
  by_cases c12072 : m ≤ 12571
  · exact C12072 m (by omega) c12072 x0 x1
  by_cases c12572 : m ≤ 13071
  · exact C12572 m (by omega) c12572 x0 x1
  by_cases c13072 : m ≤ 13571
  · exact C13072 m (by omega) c13072 x0 x1
  by_cases c13572 : m ≤ 14071
  · exact C13572 m (by omega) c13572 x0 x1
  by_cases c14072 : m ≤ 14571
  · exact C14072 m (by omega) c14072 x0 x1
  by_cases c14572 : m ≤ 15071
  · exact C14572 m (by omega) c14572 x0 x1
  by_cases c15072 : m ≤ 15571
  · exact C15072 m (by omega) c15072 x0 x1
  by_cases c15572 : m ≤ 16071
  · exact C15572 m (by omega) c15572 x0 x1
  by_cases c16072 : m ≤ 16571
  · exact C16072 m (by omega) c16072 x0 x1
  by_cases c16572 : m ≤ 17071
  · exact C16572 m (by omega) c16572 x0 x1
  by_cases c17072 : m ≤ 17571
  · exact C17072 m (by omega) c17072 x0 x1
  by_cases c17572 : m ≤ 18071
  · exact C17572 m (by omega) c17572 x0 x1
  by_cases c18072 : m ≤ 18571
  · exact C18072 m (by omega) c18072 x0 x1
  by_cases c18572 : m ≤ 19071
  · exact C18572 m (by omega) c18572 x0 x1
  by_cases c19072 : m ≤ 19571
  · exact C19072 m (by omega) c19072 x0 x1
  exact C19572 m (by omega) h2 x0 x1
