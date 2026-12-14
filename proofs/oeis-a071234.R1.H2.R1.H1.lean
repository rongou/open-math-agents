import OMAReductions.R_oeis_a071234_R1_H2_R1
import Mathlib

/-! Each `n ≤ 500` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem wit {n : ℕ} (p : ℕ)
    (h1 : Nat.Prime p := by norm_num)
    (h2 : OMA.S_oeis_a071234.BeginsAndEndsWith p (2 * n + 1) := by
      unfold OMA.S_oeis_a071234.BeginsAndEndsWith OMA.S_oeis_a071234.msbDigits
      decide +kernel) :
    ∃ p : ℕ, Nat.Prime p ∧ OMA.S_oeis_a071234.BeginsAndEndsWith p (2 * n + 1) :=
  ⟨p, h1, h2⟩

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a071234_R1_H2_R1.H1 := by
  intro n h0 h1 hN
  interval_cases n
  · exact wit 7
  · exact wit 919
  · exact wit 11
  · exact wit 13
  · omega
  · exact wit 17
  · exact wit 19
  · exact wit 21121
  · exact wit 23
  · omega
  · exact wit 27127
  · exact wit 29
  · exact wit 31
  · exact wit 33533
  · omega
  · exact wit 37
  · exact wit 39139
  · exact wit 41
  · exact wit 43
  · omega
  · exact wit 47
  · exact wit 49549
  · exact wit 51151
  · exact wit 53
  · omega
  · exact wit 57457
  · exact wit 59
  · exact wit 61
  · exact wit 63463
  · omega
  · exact wit 67
  · exact wit 690269
  · exact wit 71
  · exact wit 73
  · omega
  · exact wit 77377
  · exact wit 79
  · exact wit 81181
  · exact wit 83
  · omega
  · exact wit 87187
  · exact wit 89
  · exact wit 91291
  · exact wit 93493
  · omega
  · exact wit 97
  · exact wit 990599
  · exact wit 101
  · exact wit 103
  · omega
  · exact wit 107
  · exact wit 109
  · exact wit 1114111
  · exact wit 113
  · omega
  · exact wit 1171117
  · exact wit 1191119
  · exact wit 1212121
  · exact wit 12301123
  · omega
  · exact wit 127
  · exact wit 1294129
  · exact wit 131
  · exact wit 1333133
  · omega
  · exact wit 137
  · exact wit 139
  · exact wit 1411141
  · exact wit 1434143
  · omega
  · exact wit 1475147
  · exact wit 149
  · exact wit 151
  · exact wit 1534153
  · omega
  · exact wit 157
  · exact wit 1591159
  · exact wit 1611161
  · exact wit 163
  · omega
  · exact wit 167
  · exact wit 1693169
  · exact wit 1712171
  · exact wit 173
  · omega
  · exact wit 1771177
  · exact wit 179
  · exact wit 181
  · exact wit 1832183
  · omega
  · exact wit 1876187
  · exact wit 1891189
  · exact wit 191
  · exact wit 193
  · omega
  · exact wit 197
  · exact wit 199
  · exact wit 2011201
  · exact wit 2033203
  · omega
  · exact wit 2072207
  · exact wit 2096209
  · exact wit 211
  · exact wit 2132213
  · omega
  · exact wit 2179217
  · exact wit 21904219
  · exact wit 2214221
  · exact wit 223
  · omega
  · exact wit 227
  · exact wit 229
  · exact wit 2314231
  · exact wit 233
  · omega
  · exact wit 2375237
  · exact wit 239
  · exact wit 241
  · exact wit 2435243
  · omega
  · exact wit 2475247
  · exact wit 2495249
  · exact wit 251
  · exact wit 25308253
  · omega
  · exact wit 257
  · exact wit 2592259
  · exact wit 2617261
  · exact wit 263
  · omega
  · exact wit 2674267
  · exact wit 269
  · exact wit 271
  · exact wit 2732273
  · omega
  · exact wit 277
  · exact wit 2795279
  · exact wit 281
  · exact wit 283
  · omega
  · exact wit 2871287
  · exact wit 2892289
  · exact wit 2911291
  · exact wit 293
  · omega
  · exact wit 2974297
  · exact wit 2991299
  · exact wit 3015301
  · exact wit 30301303
  · omega
  · exact wit 307
  · exact wit 3094309
  · exact wit 311
  · exact wit 313
  · omega
  · exact wit 317
  · exact wit 3193319
  · exact wit 3217321
  · exact wit 32323
  · omega
  · exact wit 3272327
  · exact wit 32903329
  · exact wit 331
  · exact wit 3331333
  · omega
  · exact wit 337
  · exact wit 33908339
  · exact wit 3417341
  · exact wit 3439343
  · omega
  · exact wit 347
  · exact wit 349
  · exact wit 3512351
  · exact wit 353
  · omega
  · exact wit 3572357
  · exact wit 359
  · exact wit 3613361
  · exact wit 3635363
  · omega
  · exact wit 367
  · exact wit 36904369
  · exact wit 3711371
  · exact wit 373
  · omega
  · exact wit 3771377
  · exact wit 379
  · exact wit 3812381
  · exact wit 383
  · omega
  · exact wit 3872387
  · exact wit 389
  · exact wit 3913391
  · exact wit 3931393
  · omega
  · exact wit 397
  · exact wit 3991399
  · exact wit 401
  · exact wit 4032403
  · omega
  · exact wit 4077407
  · exact wit 409
  · exact wit 41108411
  · exact wit 4133413
  · omega
  · exact wit 4172417
  · exact wit 419
  · exact wit 421
  · exact wit 4234423
  · omega
  · exact wit 4273427
  · exact wit 4297429
  · exact wit 431
  · exact wit 433
  · omega
  · exact wit 4379437
  · exact wit 439
  · exact wit 4415441
  · exact wit 443
  · omega
  · exact wit 4475447
  · exact wit 449
  · exact wit 4512451
  · exact wit 4532453
  · omega
  · exact wit 457
  · exact wit 4591459
  · exact wit 461
  · exact wit 463
  · omega
  · exact wit 467
  · exact wit 4692469
  · exact wit 4711471
  · exact wit 4733473
  · omega
  · exact wit 4774477
  · exact wit 479
  · exact wit 4812481
  · exact wit 4832483
  · omega
  · exact wit 487
  · exact wit 4891489
  · exact wit 491
  · exact wit 4932493
  · omega
  · exact wit 4976497
  · exact wit 499
  · exact wit 5014501
  · exact wit 503
  · omega
  · exact wit 5077507
  · exact wit 509
  · exact wit 5112511
  · exact wit 5132513
  · omega
  · exact wit 5175517
  · exact wit 5192519
  · exact wit 521
  · exact wit 523
  · omega
  · exact wit 5277527
  · exact wit 5295529
  · exact wit 5318531
  · exact wit 5333533
  · omega
  · exact wit 5372537
  · exact wit 5391539
  · exact wit 541
  · exact wit 5435543
  · omega
  · exact wit 547
  · exact wit 5494549
  · exact wit 5513551
  · exact wit 5533553
  · omega
  · exact wit 557
  · exact wit 5593559
  · exact wit 56114561
  · exact wit 563
  · omega
  · exact wit 56704567
  · exact wit 569
  · exact wit 571
  · exact wit 5731573
  · omega
  · exact wit 577
  · exact wit 5795579
  · exact wit 5816581
  · exact wit 5832583
  · omega
  · exact wit 587
  · exact wit 58902589
  · exact wit 5914591
  · exact wit 593
  · omega
  · exact wit 5975597
  · exact wit 599
  · exact wit 601
  · exact wit 6031603
  · omega
  · exact wit 607
  · exact wit 6092609
  · exact wit 6119611
  · exact wit 613
  · omega
  · exact wit 617
  · exact wit 619
  · exact wit 6212621
  · exact wit 6231623
  · omega
  · exact wit 6272627
  · exact wit 62903629
  · exact wit 631
  · exact wit 6337633
  · omega
  · exact wit 6373637
  · exact wit 6395639
  · exact wit 641
  · exact wit 643
  · omega
  · exact wit 647
  · exact wit 64905649
  · exact wit 6518651
  · exact wit 653
  · omega
  · exact wit 6571657
  · exact wit 659
  · exact wit 661
  · exact wit 6631663
  · omega
  · exact wit 6675667
  · exact wit 6692669
  · exact wit 6711671
  · exact wit 673
  · omega
  · exact wit 677
  · exact wit 6792679
  · exact wit 6811681
  · exact wit 683
  · omega
  · exact wit 6874687
  · exact wit 6897689
  · exact wit 691
  · exact wit 6932693
  · omega
  · exact wit 6975697
  · exact wit 69902699
  · exact wit 701
  · exact wit 7033703
  · omega
  · exact wit 7073707
  · exact wit 709
  · exact wit 7112711
  · exact wit 71304713
  · omega
  · exact wit 7177717
  · exact wit 719
  · exact wit 7212721
  · exact wit 7234723
  · omega
  · exact wit 727
  · exact wit 7292729
  · exact wit 7314731
  · exact wit 733
  · omega
  · exact wit 73703737
  · exact wit 739
  · exact wit 7414741
  · exact wit 743
  · omega
  · exact wit 74747
  · exact wit 7491749
  · exact wit 751
  · exact wit 7531753
  · omega
  · exact wit 757
  · exact wit 7592759
  · exact wit 761
  · exact wit 76303763
  · omega
  · exact wit 7674767
  · exact wit 769
  · exact wit 7718771
  · exact wit 773
  · omega
  · exact wit 7772777
  · exact wit 77904779
  · exact wit 7813781
  · exact wit 7831783
  · omega
  · exact wit 787
  · exact wit 7892789
  · exact wit 79101791
  · exact wit 79309793
  · omega
  · exact wit 797
  · exact wit 79902799
  · exact wit 8012801
  · exact wit 8039803
  · omega
  · exact wit 8071807
  · exact wit 809
  · exact wit 811
  · exact wit 8134813
  · omega
  · exact wit 8179817
  · exact wit 8191819
  · exact wit 821
  · exact wit 823
  · omega
  · exact wit 827
  · exact wit 829
  · exact wit 8315831
  · exact wit 83303833
  · omega
  · exact wit 8374837
  · exact wit 839
  · exact wit 8413841
  · exact wit 8432843
  · omega
  · exact wit 8472847
  · exact wit 8492849
  · exact wit 85107851
  · exact wit 853
  · omega
  · exact wit 857
  · exact wit 859
  · exact wit 8612861
  · exact wit 863
  · omega
  · exact wit 8674867
  · exact wit 8694869
  · exact wit 87106871
  · exact wit 8731873
  · omega
  · exact wit 877
  · exact wit 87905879
  · exact wit 881
  · exact wit 883
  · omega
  · exact wit 887
  · exact wit 8892889
  · exact wit 8917891
  · exact wit 8937893
  · omega
  · exact wit 89704897
  · exact wit 8994899
  · exact wit 9016901
  · exact wit 9031903
  · omega
  · exact wit 907
  · exact wit 9091909
  · exact wit 911
  · exact wit 9135913
  · omega
  · exact wit 9173917
  · exact wit 919
  · exact wit 92108921
  · exact wit 9233923
  · omega
  · exact wit 9272927
  · exact wit 929
  · exact wit 93106931
  · exact wit 9334933
  · omega
  · exact wit 937
  · exact wit 9397939
  · exact wit 941
  · exact wit 9436943
  · omega
  · exact wit 947
  · exact wit 94949
  · exact wit 9517951
  · exact wit 953
  · omega
  · exact wit 9572957
  · exact wit 95959
  · exact wit 9612961
  · exact wit 9632963
  · omega
  · exact wit 967
  · exact wit 96901969
  · exact wit 971
  · exact wit 9733973
  · omega
  · exact wit 977
  · exact wit 9795979
  · exact wit 9811981
  · exact wit 983
  · omega
  · exact wit 98704987
  · exact wit 9896989
  · exact wit 991
  · exact wit 9938993
  · omega
  · exact wit 997
  · exact wit 99901999
  · exact wit 100111001
