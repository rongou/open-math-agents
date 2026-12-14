import OMAReductions.R_oeis_a245621_R1

/-! Exact positive-cone certificate for the bounded cubic exclusion in A245621.
Derek Orr introduced the greedy sequence and Jacklarmer identified the cubic
collision. For each cone we check the sign of all ten shifted cubic coefficients,
the denominator bound, or a mediant subdivision. The final specialization uses
the reduction's transformed numerator and denominator. -/

namespace BoundedCube

def kk0 : ℕ := 1838617588682926868144499
def kk1 : ℕ := 502449845512192757695844
def kk2 : ℕ := 151914410422432
def kk3 : ℕ := 1713021722944147409
def kk4 : ℕ := 468127524369477676
def kk5 : ℕ := 140613939211080193028651
def kk6 : ℕ := 10636378938884358772036
def kk7 : ℕ := 38426398435619493610057
def kk8 : ℕ := 2906665849139340765103
def kk9 : ℕ := 104378756698463623
def kk10 : ℕ := 117812139614918399754276587
def kk11 : ℕ := 32195216511215955986144073
def kk12 : ℕ := 28524196929643350
def kk13 : ℕ := 203640827516956614425
def kk14 : ℕ := 55650127006108556744
def kk15 : ℕ := 2341013005583528992183
def kk16 : ℕ := 639742396808063663718
def kk17 : ℕ := 50481951448503116754
def kk18 : ℕ := 13795499870434769767
def kk19 : ℕ := 115973522026235472886132088
def kk20 : ℕ := 31692766665703763228448229
def kk21 : ℕ := 804321483122841893
def kk22 : ℕ := 219801663719917163
def kk23 : ℕ := 30708570464867091
def kk24 : ℕ := 12253045303862350
def kk25 : ℕ := 1272326916550242803304
def kk26 : ℕ := 1068686089033286188879
def kk27 : ℕ := 8391911717229637
def kk28 : ℕ := 3348461777954439
def kk29 : ℕ := 347696261907086110231
def kk30 : ℕ := 292046134900977553487
def kk31 : ℕ := 587222080485909071903238436
def kk32 : ℕ := 160473632710567587173024521
def kk33 : ℕ := 469409940870990672148961849
def kk34 : ℕ := 128278416199351631186880448
def kk35 : ℕ := 351597801256072272394685262
def kk36 : ℕ := 233785661641153872640408675
def kk37 : ℕ := 114134904437552546017987589
def kk38 : ℕ := 112296286848869619149843090
def kk39 : ℕ := 110457669260186692281698591
def kk40 : ℕ := 108619051671503765413554092
def kk41 : ℕ := 106780434082820838545409593
def kk42 : ℕ := 104941816494137911677265094
def kk43 : ℕ := 103103198905454984809120595
def kk44 : ℕ := 101264581316772057940976096
def kk45 : ℕ := 96083199688135675200736375
def kk46 : ℕ := 63887983176919719214592302
def kk47 : ℕ := 31190316820191570470752385
def kk48 : ℕ := 30687866974679377713056541
def kk49 : ℕ := 30185417129167184955360697
def kk50 : ℕ := 29682967283654992197664853
def kk51 : ℕ := 29180517438142799439969009
def kk52 : ℕ := 28678067592630606682273165
def kk53 : ℕ := 28175617747118413924577321
def kk54 : ℕ := 27673167901606221166881477
def kk55 : ℕ := 99425963728089131072831597
def kk56 : ℕ := 27170718056094028409185633
def kk57 : ℕ := 97587346139406204204687098
def kk58 : ℕ := 26668268210581835651489789
def kk59 : ℕ := 95748728550723277336542599
def kk60 : ℕ := 26165818365069642893793945
def kk61 : ℕ := 93910110962040350468398100
def kk62 : ℕ := 25663368519557450136098101
def kk63 : ℕ := 92071493373357423600253601
def kk64 : ℕ := 25160918674045257378402257
def kk65 : ℕ := 90232875784674496732109102
def kk66 : ℕ := 24658468828533064620706413
def kk67 : ℕ := 88394258195991569863964603
def kk68 : ℕ := 24156018983020871863010569
def kk69 : ℕ := 86555640607308642995820104
def kk70 : ℕ := 23653569137508679105314725
def kk71 : ℕ := 84717023018625716127675605
def kk72 : ℕ := 23151119291996486347618881
def kk73 : ℕ := 82878405429942789259531106
def kk74 : ℕ := 22648669446484293589923037
def kk75 : ℕ := 81039787841259862391386607
def kk76 : ℕ := 22146219600972100832227193
def kk77 : ℕ := 79201170252576935523242108
def kk78 : ℕ := 21643769755459908074531349
def kk79 : ℕ := 77362552663894008655097609
def kk80 : ℕ := 21141319909947715316835505
def kk81 : ℕ := 75523935075211081786953110
def kk82 : ℕ := 20638870064435522559139661
def kk83 : ℕ := 73685317486528154918808611
def kk84 : ℕ := 20136420218923329801443817
def kk85 : ℕ := 71846699897845228050664112
def kk86 : ℕ := 19633970373411137043747973
def kk87 : ℕ := 70008082309162301182519613
def kk88 : ℕ := 19131520527898944286052129
def kk89 : ℕ := 68169464720479374314375114
def kk90 : ℕ := 18629070682386751528356285
def kk91 : ℕ := 66330847131796447446230615
def kk92 : ℕ := 18126620836874558770660441
def kk93 : ℕ := 64492229543113520578086116
def kk94 : ℕ := 17624170991362366012964597
def kk95 : ℕ := 62653611954430593709941617
def kk96 : ℕ := 17121721145850173255268753
def kk97 : ℕ := 60814994365747666841797118
def kk98 : ℕ := 16619271300337980497572909
def kk99 : ℕ := 58976376777064739973652619
def kk100 : ℕ := 16116821454825787739877065
def kk101 : ℕ := 57137759188381813105508120
def kk102 : ℕ := 15614371609313594982181221
def kk103 : ℕ := 55299141599698886237363621
def kk104 : ℕ := 15111921763801402224485377
def kk105 : ℕ := 53460524011015959369219122
def kk106 : ℕ := 14609471918289209466789533
def kk107 : ℕ := 51621906422333032501074623
def kk108 : ℕ := 14107022072777016709093689
def kk109 : ℕ := 49783288833650105632930124
def kk110 : ℕ := 13604572227264823951397845
def kk111 : ℕ := 47944671244967178764785625
def kk112 : ℕ := 13102122381752631193702001
def kk113 : ℕ := 46106053656284251896641126
def kk114 : ℕ := 12599672536240438436006157
def kk115 : ℕ := 44267436067601325028496627
def kk116 : ℕ := 12097222690728245678310313
def kk117 : ℕ := 42428818478918398160352128
def kk118 : ℕ := 11594772845216052920614469
def kk119 : ℕ := 40590200890235471292207629
def kk120 : ℕ := 11092322999703860162918625
def kk121 : ℕ := 38751583301552544424063130
def kk122 : ℕ := 10589873154191667405222781
def kk123 : ℕ := 36912965712869617555918631
def kk124 : ℕ := 10087423308679474647526937
def kk125 : ℕ := 35074348124186690687774132
def kk126 : ℕ := 33235730535503763819629633
def kk127 : ℕ := 31397112946820836951485134
def kk128 : ℕ := 29558495358137910083340635
def kk129 : ℕ := 27719877769454983215196136
def kk130 : ℕ := 25881260180772056347051637
def kk131 : ℕ := 24042642592089129478907138
def kk132 : ℕ := 22204025003406202610762639
def kk133 : ℕ := 20365407414723275742618140
def kk134 : ℕ := 18526789826040348874473641
def kk135 : ℕ := 16688172237357422006329142
def kk136 : ℕ := 14849554648674495138184643
def kk137 : ℕ := 13010937059991568270040144
def kk138 : ℕ := 11172319471308641401895645
def kk139 : ℕ := 73670186233596532
def kk140 : ℕ := 20132285212413713
def kk141 : ℕ := 1135547892627525903001244
def kk142 : ℕ := 1276161831838606096029895
def kk143 : ℕ := 1416775771049686289058546
def kk144 : ℕ := 1557389710260766482087197
def kk145 : ℕ := 1698003649471846675115848
def kk146 : ℕ := 9584973463167281889831093
def kk147 : ℕ := 9082523617655089132135249
def kk148 : ℕ := 8580073772142896374439405
def kk149 : ℕ := 8077623926630703616743561
def kk150 : ℕ := 7575174081118510859047717
def kk151 : ℕ := 7072724235606318101351873
def kk152 : ℕ := 6570274390094125343656029
def kk153 : ℕ := 6067824544581932585960185
def kk154 : ℕ := 5565374699069739828264341
def kk155 : ℕ := 5062924853557547070568497
def kk156 : ℕ := 4560475008045354312872653
def kk157 : ℕ := 4058025162533161555176809
def kk158 : ℕ := 3555575317020968797480965
def kk159 : ℕ := 3053125471508776039785121
def kk160 : ℕ := 9333701882625714533751146
def kk161 : ℕ := 2550675625996583282089277
def kk162 : ℕ := 7495084293942787665606647
def kk163 : ℕ := 2048225780484390524393433
def kk164 : ℕ := 5656466705259860797462148
def kk165 : ℕ := 1545775934972197766697589
def kk166 : ℕ := 3817849116576933929317649
def kk167 : ℕ := 1043326089460005009001745
def kk168 : ℕ := 1979231527894007061173150
def kk169 : ℕ := 6202479857142391
def kk170 : ℕ := 1694988161320759
def kk171 : ℕ := 151250318149964551800687
def kk172 : ℕ := 291864257361044744829338
def kk173 : ℕ := 432478196572124937857989
def kk174 : ℕ := 118185861155997821595274
def kk175 : ℕ := 573092135783205130886640
def kk176 : ℕ := 156612259591617315205331
def kk177 : ℕ := 713706074994285323915291
def kk178 : ℕ := 195038658027236808815388
def kk179 : ℕ := 854320014205365516943942
def kk180 : ℕ := 233465056462856302425445
def kk181 : ℕ := 994933953416445709972593
def kk182 : ℕ := 271891454898475796035502
def kk183 : ℕ := 310317853334095289645559
def kk184 : ℕ := 348744251769714783255616
def kk185 : ℕ := 387170650205334276865673
def kk186 : ℕ := 425597048640953770475730
def kk187 : ℕ := 464023447076573264085787
def kk188 : ℕ := 540876243947812251305901
def kk189 : ℕ := 129977560272195834256615
def kk190 : ℕ := 119341181333311475484579
def kk191 : ℕ := 108704802394427116712543
def kk192 : ℕ := 6050565446719959
def kk193 : ℕ := 1653473616633680
def kk194 : ℕ := 41333064284758834375160
def kk195 : ℕ := 79759462720378327985217
def kk196 : ℕ := 35519732586480152844954
def kk197 : ℕ := 32613066737340812079851
def kk198 : ℕ := 29706400888201471314748
def kk199 : ℕ := 98068423455542757940507
def kk200 : ℕ := 26799735039062130549645
def kk201 : ℕ := 87432044516658399168471
def kk202 : ℕ := 23893069189922789784542
def kk203 : ℕ := 76795665577774040396435
def kk204 : ℕ := 20986403340783449019439
def kk205 : ℕ := 66159286638889681624399
def kk206 : ℕ := 18079737491644108254336
def kk207 : ℕ := 55522907700005322852363
def kk208 : ℕ := 15173071642504767489233
def kk209 : ℕ := 44886528761120964080327
def kk210 : ℕ := 12266405793365426724130
def kk211 : ℕ := 34250149822236605308291
def kk212 : ℕ := 23613770883352246536255
def kk213 : ℕ := 12977391944467887764219
def kk214 : ℕ := 125903440245111
def kk215 : ℕ := 3613339922133771795487
def kk216 : ℕ := 5954352927717300787670
def kk217 : ℕ := 1627181055523213437667
def kk218 : ℕ := 8295365933300829779853
def kk219 : ℕ := 2266923452331277101385
def kk220 : ℕ := 9359739944226085959027
def kk221 : ℕ := 6453074095086745193924
def kk222 : ℕ := 3546408245947404428821
def kk223 : ℕ := 102676924619950380917
def kk224 : ℕ := 153158876068453497671
def kk225 : ℕ := 987438658715149773949
def kk226 : ℕ := 865045261516329574454
def kk227 : ℕ := 236396007894868996743
def kk228 : ℕ := 661404433999372960029
def kk229 : ℕ := 180745880888760439999
def kk230 : ℕ := 457763606482416345604
def kk231 : ℕ := 125095753882651883255
def kk232 : ℕ := 254122778965459731179
def kk233 : ℕ := 52194973171447264163
def kk234 : ℕ := 14263627394804247443
def kk235 : ℕ := 28059127265239017210
def kk236 : ℕ := 41854627135673786977
def kk237 : ℕ := 69445626876543326511
def kk238 : ℕ := 48768929725558969345
def kk239 : ℕ := 13327372346065292091
def kk240 : ℕ := 47055908002614821936
def kk241 : ℕ := 12859244821695814415
def kk242 : ℕ := 45342886279670674527
def kk243 : ℕ := 12391117297326336739
def kk244 : ℕ := 43629864556726527118
def kk245 : ℕ := 11922989772956859063
def kk246 : ℕ := 41916842833782379709
def kk247 : ℕ := 11454862248587381387
def kk248 : ℕ := 40203821110838232300
def kk249 : ℕ := 10986734724217903711
def kk250 : ℕ := 38490799387894084891
def kk251 : ℕ := 10518607199848426035
def kk252 : ℕ := 36777777664949937482
def kk253 : ℕ := 10050479675478948359
def kk254 : ℕ := 35064755942005790073
def kk255 : ℕ := 33351734219061642664
def kk256 : ℕ := 31638712496117495255
def kk257 : ℕ := 29925690773173347846
def kk258 : ℕ := 28212669050229200437
def kk259 : ℕ := 26499647327285053028
def kk260 : ℕ := 24786625604340905619
def kk261 : ℕ := 23073603881396758210
def kk262 : ℕ := 21360582158452610801
def kk263 : ℕ := 19647560435508463392
def kk264 : ℕ := 17934538712564315983
def kk265 : ℕ := 16221516989620168574
def kk266 : ℕ := 14508495266676021165
def kk267 : ℕ := 12795473543731873756
def kk268 : ℕ := 11082451820787726347
def kk269 : ℕ := 9582352151109470683
def kk270 : ℕ := 9114224626739993007
def kk271 : ℕ := 8646097102370515331
def kk272 : ℕ := 8177969578001037655
def kk273 : ℕ := 7709842053631559979
def kk274 : ℕ := 7241714529262082303
def kk275 : ℕ := 6773587004892604627
def kk276 : ℕ := 6305459480523126951
def kk277 : ℕ := 5837331956153649275
def kk278 : ℕ := 5369204431784171599
def kk279 : ℕ := 4901076907414693923
def kk280 : ℕ := 4432949383045216247
def kk281 : ℕ := 3964821858675738571
def kk282 : ℕ := 3496694334306260895
def kk283 : ℕ := 3028566809936783219
def kk284 : ℕ := 9369430097843578938
def kk285 : ℕ := 2560439285567305543
def kk286 : ℕ := 7656408374899431529
def kk287 : ℕ := 2092311761197827867
def kk288 : ℕ := 5943386651955284120
def kk289 : ℕ := 1624184236828350191
def kk290 : ℕ := 4230364929011136711
def kk291 : ℕ := 1156056712458872515
def kk292 : ℕ := 2517343206066989302
def kk293 : ℕ := 908700239821305516
def kk294 : ℕ := 248325860649560513
def kk295 : ℕ := 687929188089394839
def kk296 : ℕ := 699942726424378270
def kk297 : ℕ := 191277466790273813
def kk298 : ℕ := 595563969725914647
def kk299 : ℕ := 162753269860630463
def kk300 : ℕ := 491185213027451024
def kk301 : ℕ := 134229072930987113
def kk302 : ℕ := 386806456328987401
def kk303 : ℕ := 105704876001343763
def kk304 : ℕ := 282427699630523778
def kk305 : ℕ := 178048942932060155
def kk306 : ℕ := 18455525161004741
def kk307 : ℕ := 77180679071700413
def kk308 : ℕ := 48656482142057063
def kk309 : ℕ := 42961615768729441
def kk310 : ℕ := 11740373495184076
def kk311 : ℕ := 5043449939275198
def kk312 : ℕ := 5898651036297527
def kk313 : ℕ := 1611959071946601
def kk314 : ℕ := 5746736625875095
def kk315 : ℕ := 1570444527259522
def kk316 : ℕ := 5594822215452663
def kk317 : ℕ := 1528929982572443
def kk318 : ℕ := 5442907805030231
def kk319 : ℕ := 1487415437885364
def kk320 : ℕ := 5290993394607799
def kk321 : ℕ := 1445900893198285
def kk322 : ℕ := 5139078984185367
def kk323 : ℕ := 1404386348511206
def kk324 : ℕ := 4987164573762935
def kk325 : ℕ := 1362871803824127
def kk326 : ℕ := 4835250163340503
def kk327 : ℕ := 1321357259137048
def kk328 : ℕ := 4683335752918071
def kk329 : ℕ := 1279842714449969
def kk330 : ℕ := 4531421342495639
def kk331 : ℕ := 1238328169762890
def kk332 : ℕ := 4379506932073207
def kk333 : ℕ := 1196813625075811
def kk334 : ℕ := 4227592521650775
def kk335 : ℕ := 1155299080388732
def kk336 : ℕ := 4075678111228343
def kk337 : ℕ := 1113784535701653
def kk338 : ℕ := 3923763700805911
def kk339 : ℕ := 1072269991014574
def kk340 : ℕ := 3771849290383479
def kk341 : ℕ := 1030755446327495
def kk342 : ℕ := 3619934879961047
def kk343 : ℕ := 3468020469538615
def kk344 : ℕ := 3316106059116183
def kk345 : ℕ := 3164191648693751
def kk346 : ℕ := 3012277238271319
def kk347 : ℕ := 2860362827848887
def kk348 : ℕ := 2708448417426455
def kk349 : ℕ := 2556534007004023
def kk350 : ℕ := 2404619596581591
def kk351 : ℕ := 2252705186159159
def kk352 : ℕ := 2100790775736727
def kk353 : ℕ := 1948876365314295
def kk354 : ℕ := 1796961954891863
def kk355 : ℕ := 1645047544469431
def kk356 : ℕ := 1493133134046999
def kk357 : ℕ := 1341218723624567
def kk358 : ℕ := 1189304313202135
def kk359 : ℕ := 1037389902779703
def kk360 : ℕ := 989240901640416
def kk361 : ℕ := 947726356953337
def kk362 : ℕ := 906211812266258
def kk363 : ℕ := 864697267579179
def kk364 : ℕ := 823182722892100
def kk365 : ℕ := 781668178205021
def kk366 : ℕ := 740153633517942
def kk367 : ℕ := 698639088830863
def kk368 : ℕ := 657124544143784
def kk369 : ℕ := 615609999456705
def kk370 : ℕ := 574095454769626
def kk371 : ℕ := 532580910082547
def kk372 : ℕ := 491066365395468
def kk373 : ℕ := 449551820708389
def kk374 : ℕ := 408037276021310
def kk375 : ℕ := 366522731334231
def kk376 : ℕ := 325008186647152
def kk377 : ℕ := 283493641960073
def kk378 : ℕ := 885475492357271
def kk379 : ℕ := 241979097272994
def kk380 : ℕ := 733561081934839
def kk381 : ℕ := 200464552585915
def kk382 : ℕ := 581646671512407
def kk383 : ℕ := 158950007898836
def kk384 : ℕ := 429732261089975
def kk385 : ℕ := 117435463211757
def kk386 : ℕ := 277817850667543
def kk387 : ℕ := 705034220100827471657515023
def kk388 : ℕ := 192668849221783543159168594


private def Bound : ℕ := 2 * 10^26

private def Cone (a b c d : ℕ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → b*m+d*n ≤ Bound →
    Nat.Coprime (a*m+c*n) (b*m+d*n) →
    (a*m+c*n)^3+8*(a*m+c*n)+2 ≠ 49*(b*m+d*n)^3

private theorem outside {a b c d : ℕ} (h : Bound < b+d) : Cone a b c d := by
  intro m n hm hn hv
  have hb := Nat.mul_le_mul_left b (show 1 ≤ m by omega)
  have hd := Nat.mul_le_mul_left d (show 1 ≤ n by omega)
  simp only [Nat.mul_one] at hb hd
  omega

private theorem splitCone {a b c d : ℕ}
    (he : (a+c)^3+8*(a+c)+2 ≠ 49*(b+d)^3)
    (hl : Cone a b (a+c) (b+d)) (hr : Cone (a+c) (b+d) c d) : Cone a b c d := by
  intro m n hm hn hv hc
  rcases lt_trichotomy m n with h | h | h
  · obtain ⟨k,rfl⟩ : ∃ k, n=m+k := ⟨n-m,by omega⟩
    have hx : a*m+c*(m+k) = (a+c)*m+c*k := by ring
    have hy : b*m+d*(m+k) = (b+d)*m+d*k := by ring
    rw [hx,hy] at hc ⊢
    exact hr m k hm (by omega) (hy ▸ hv) hc
  · subst n
    have hu : m ∣ a*m+c*m := ⟨a+c,by ring⟩
    have hw : m ∣ b*m+d*m := ⟨b+d,by ring⟩
    have hd := Nat.dvd_gcd hu hw
    rw [show Nat.gcd (a*m+c*m) (b*m+d*m) = 1 from hc] at hd
    have hm1 := Nat.dvd_one.mp hd
    subst m
    simpa only [Nat.mul_one] using he
  · obtain ⟨k,rfl⟩ : ∃ k, m=n+k := ⟨m-n,by omega⟩
    have hx : a*(n+k)+c*n = a*k+(a+c)*n := by ring
    have hy : b*(n+k)+d*n = b*k+(b+d)*n := by ring
    rw [hx,hy] at hc ⊢
    exact hl k n (by omega) hn (hy ▸ hv) hc

private structure Cubic where
  c00 : ℤ
  c10 : ℤ
  c01 : ℤ
  c20 : ℤ
  c11 : ℤ
  c02 : ℤ
  c30 : ℤ
  c21 : ℤ
  c12 : ℤ
  c03 : ℤ

private def polynomial (s a b c d : ℤ) : Cubic :=
  let u := a+c
  let v := b+d
  ⟨s*(u^3-49*v^3+8*u+2),
   s*(3*a*u^2-147*b*v^2+8*a), s*(3*c*u^2-147*d*v^2+8*c),
   s*(3*a^2*u-147*b^2*v), s*(6*a*c*u-294*b*d*v), s*(3*c^2*u-147*d^2*v),
   s*(a^3-49*b^3), s*(3*a^2*c-147*b^2*d), s*(3*a*c^2-147*b*d^2), s*(c^3-49*d^3)⟩

private def positive (p : Cubic) : Prop := 0<p.c00 ∧ 0≤p.c10 ∧ 0≤p.c01 ∧ 0≤p.c20 ∧
  0≤p.c11 ∧ 0≤p.c02 ∧ 0≤p.c30 ∧ 0≤p.c21 ∧ 0≤p.c12 ∧ 0≤p.c03

private instance (p : Cubic) : Decidable (positive p) := by unfold positive; infer_instance

private def evaluate (p : Cubic) (x y : ℤ) : ℤ :=
  p.c00 + p.c10*x + p.c01*y + p.c20*x^2 + p.c11*x*y + p.c02*y^2 +
    p.c30*x^3 + p.c21*x^2*y+p.c12*x*y^2+p.c03*y^3

private theorem eval_pos {p : Cubic} (h : positive p) {x y : ℤ}
    (hx : 0≤x) (hy : 0≤y) : 0 < evaluate p x y := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  unfold evaluate
  positivity

private theorem signCone (s : ℤ) {a b c d : ℕ} (h : positive (polynomial s a b c d)) :
    Cone a b c d := by
  intro m n hm hn _ _ he
  obtain ⟨x,rfl⟩ : ∃ x, m=x+1 := ⟨m-1,by omega⟩
  obtain ⟨y,rfl⟩ : ∃ y, n=y+1 := ⟨n-1,by omega⟩
  have hh := eval_pos h (Int.natCast_nonneg x) (Int.natCast_nonneg y)
  have hx : (a:ℤ)*(x+1)+c*(y+1) = ↑(a*(x+1)+c*(y+1)) := by push_cast; rfl
  have hy : (b:ℤ)*(x+1)+d*(y+1) = ↑(b*(x+1)+d*(y+1)) := by push_cast; rfl
  have hz : (↑(a*((x:ℕ)+1)+c*(y+1)):ℤ)^3 + 8*↑(a*(x+1)+c*(y+1))+2 =
      49*(↑(b*(x+1)+d*(y+1)):ℤ)^3 := by exact_mod_cast he
  have hid : evaluate (polynomial s a b c d) x y =
      s*(((a:ℤ)*(x+1)+c*(y+1))^3 -49*(((b:ℤ)*(x+1)+d*(y+1))^3)+
        8*((a:ℤ)*(x+1)+c*(y+1))+2) := by unfold evaluate polynomial; dsimp; ring
  rw [hid,hx,hy] at hh
  have hz' : (↑(a*(x+1)+c*(y+1)):ℤ)^3 -49*(↑(b*(x+1)+d*(y+1)):ℤ)^3 +
      8*↑(a*(x+1)+c*(y+1))+2 = 0 := by omega
  rw [hz',mul_zero] at hh
  exact (lt_irrefl _ hh)

private theorem cone000 : Cone 0 1 1 1 :=
  signCone (-1) (by decide)

private theorem cone001 : Cone 1 1 2 1 :=
  signCone (-1) (by decide)

private theorem cone002 : Cone 2 1 3 1 :=
  signCone (-1) (by decide)

private theorem cone003 : Cone 3 1 7 2 :=
  signCone (-1) (by decide)

private theorem cone004 : Cone 7 2 18 5 :=
  signCone (-1) (by decide)

private theorem cone005 : Cone 18 5 29 8 :=
  signCone (-1) (by decide)

private theorem cone006 : Cone 29 8 40 11 :=
  signCone (-1) (by decide)

private theorem cone007 : Cone 40 11 51 14 :=
  signCone (-1) (by decide)

private theorem cone008 : Cone 51 14 62 17 :=
  signCone (-1) (by decide)

private theorem cone009 : Cone 62 17 73 20 :=
  signCone (-1) (by decide)

private theorem cone010 : Cone 73 20 84 23 :=
  signCone (-1) (by decide)

private theorem cone011 : Cone 84 23 95 26 :=
  signCone (-1) (by decide)

private theorem cone012 : Cone 95 26 106 29 :=
  signCone (-1) (by decide)

private theorem cone013 : Cone 106 29 117 32 :=
  signCone (-1) (by decide)

private theorem cone014 : Cone 117 32 128 35 :=
  signCone (-1) (by decide)

private theorem cone015 : Cone 128 35 139 38 :=
  signCone (-1) (by decide)

private theorem cone016 : Cone 139 38 150 41 :=
  signCone (-1) (by decide)

private theorem cone017 : Cone 150 41 161 44 :=
  signCone (-1) (by decide)

private theorem cone018 : Cone 161 44 494 135 :=
  signCone (-1) (by decide)

private theorem cone019 : Cone 494 135 827 226 :=
  signCone (-1) (by decide)

private theorem cone020 : Cone 827 226 1987 543 :=
  signCone (-1) (by decide)

private theorem cone021 : Cone 1987 543 3147 860 :=
  signCone (-1) (by decide)

private theorem cone022 : Cone 3147 860 4307 1177 :=
  signCone (-1) (by decide)

private theorem cone023 : Cone 4307 1177 5467 1494 :=
  signCone (-1) (by decide)

private theorem cone024 : Cone 5467 1494 6627 1811 :=
  signCone (-1) (by decide)

private theorem cone025 : Cone 6627 1811 7787 2128 :=
  signCone (-1) (by decide)

private theorem cone026 : Cone 7787 2128 8947 2445 :=
  signCone (-1) (by decide)

private theorem cone027 : Cone 8947 2445 10107 2762 :=
  signCone (-1) (by decide)

private theorem cone028 : Cone 10107 2762 11267 3079 :=
  signCone (-1) (by decide)

private theorem cone029 : Cone 11267 3079 12427 3396 :=
  signCone (-1) (by decide)

private theorem cone030 : Cone 12427 3396 13587 3713 :=
  signCone (-1) (by decide)

private theorem cone031 : Cone 13587 3713 14747 4030 :=
  signCone (-1) (by decide)

private theorem cone032 : Cone 14747 4030 15907 4347 :=
  signCone (-1) (by decide)

private theorem cone033 : Cone 15907 4347 17067 4664 :=
  signCone (-1) (by decide)

private theorem cone034 : Cone 17067 4664 18227 4981 :=
  signCone (-1) (by decide)

private theorem cone035 : Cone 18227 4981 19387 5298 :=
  signCone (-1) (by decide)

private theorem cone036 : Cone 19387 5298 20547 5615 :=
  signCone (-1) (by decide)

private theorem cone037 : Cone 20547 5615 21707 5932 :=
  signCone (-1) (by decide)

private theorem cone038 : Cone 21707 5932 22867 6249 :=
  signCone (-1) (by decide)

private theorem cone039 : Cone 22867 6249 24027 6566 :=
  signCone (-1) (by decide)

private theorem cone040 : Cone 24027 6566 25187 6883 :=
  signCone (-1) (by decide)

private theorem cone041 : Cone 25187 6883 26347 7200 :=
  signCone (-1) (by decide)

private theorem cone042 : Cone 26347 7200 27507 7517 :=
  signCone (-1) (by decide)

private theorem cone043 : Cone 27507 7517 28667 7834 :=
  signCone (-1) (by decide)

private theorem cone044 : Cone 28667 7834 29827 8151 :=
  signCone (-1) (by decide)

private theorem cone045 : Cone 29827 8151 30987 8468 :=
  signCone (-1) (by decide)

private theorem cone046 : Cone 30987 8468 32147 8785 :=
  signCone (-1) (by decide)

private theorem cone047 : Cone 32147 8785 33307 9102 :=
  signCone (-1) (by decide)

private theorem cone048 : Cone 33307 9102 34467 9419 :=
  signCone (-1) (by decide)

private theorem cone049 : Cone 34467 9419 35627 9736 :=
  signCone (-1) (by decide)

private theorem cone050 : Cone 35627 9736 36787 10053 :=
  signCone (-1) (by decide)

private theorem cone051 : Cone 36787 10053 37947 10370 :=
  signCone (-1) (by decide)

private theorem cone052 : Cone 37947 10370 39107 10687 :=
  signCone (-1) (by decide)

private theorem cone053 : Cone 39107 10687 40267 11004 :=
  signCone (-1) (by decide)

private theorem cone054 : Cone 40267 11004 121961 33329 :=
  signCone (-1) (by decide)

private theorem cone055 : Cone 121961 33329 447577 122312 :=
  signCone (-1) (by decide)

private theorem cone056 : Cone 447577 122312 1220770 333607 :=
  signCone (-1) (by decide)

private theorem cone057 : Cone 1220770 333607 1993963 544902 :=
  signCone (-1) (by decide)

private theorem cone058 : Cone 1993963 544902 2767156 756197 :=
  signCone (-1) (by decide)

private theorem cone059 : Cone 2767156 756197 3540349 967492 :=
  signCone (-1) (by decide)

private theorem cone060 : Cone 3540349 967492 4313542 1178787 :=
  signCone (-1) (by decide)

private theorem cone061 : Cone 4313542 1178787 5086735 1390082 :=
  signCone (-1) (by decide)

private theorem cone062 : Cone 5086735 1390082 26206868 7161705 :=
  signCone (-1) (by decide)

private theorem cone063 : Cone 26206868 7161705 73533869 20095033 :=
  signCone (-1) (by decide)

private theorem cone064 : Cone 73533869 20095033 120860870 33028361 :=
  signCone (-1) (by decide)

private theorem cone065 : Cone 120860870 33028361 289048741 78990050 :=
  signCone (-1) (by decide)

private theorem cone066 : Cone 289048741 78990050 457236612 124951739 :=
  signCone (-1) (by decide)

private theorem cone067 : Cone 457236612 124951739 625424483 170913428 :=
  signCone (-1) (by decide)

private theorem cone068 : Cone 625424483 170913428 793612354 216875117 :=
  signCone (-1) (by decide)

private theorem cone069 : Cone 793612354 216875117 961800225 262836806 :=
  signCone (-1) (by decide)

private theorem cone070 : Cone 961800225 262836806 1129988096 308798495 :=
  signCone (-1) (by decide)

private theorem cone071 : Cone 1129988096 308798495 1298175967 354760184 :=
  signCone (-1) (by decide)

private theorem cone072 : Cone 1298175967 354760184 1466363838 400721873 :=
  signCone (-1) (by decide)

private theorem cone073 : Cone 1466363838 400721873 1634551709 446683562 :=
  signCone (-1) (by decide)

private theorem cone074 : Cone 1634551709 446683562 1802739580 492645251 :=
  signCone (-1) (by decide)

private theorem cone075 : Cone 1802739580 492645251 1970927451 538606940 :=
  signCone (-1) (by decide)

private theorem cone076 : Cone 1970927451 538606940 2139115322 584568629 :=
  signCone (-1) (by decide)

private theorem cone077 : Cone 2139115322 584568629 2307303193 630530318 :=
  signCone (-1) (by decide)

private theorem cone078 : Cone 2307303193 630530318 2475491064 676492007 :=
  signCone (-1) (by decide)

private theorem cone079 : Cone 2475491064 676492007 2643678935 722453696 :=
  signCone (-1) (by decide)

private theorem cone080 : Cone 2643678935 722453696 2811866806 768415385 :=
  signCone (-1) (by decide)

private theorem cone081 : Cone 2811866806 768415385 2980054677 814377074 :=
  signCone (-1) (by decide)

private theorem cone082 : Cone 2980054677 814377074 3148242548 860338763 :=
  signCone (-1) (by decide)

private theorem cone083 : Cone 3148242548 860338763 3316430419 906300452 :=
  signCone (-1) (by decide)

private theorem cone084 : Cone 3316430419 906300452 3484618290 952262141 :=
  signCone (-1) (by decide)

private theorem cone085 : Cone 3484618290 952262141 3652806161 998223830 :=
  signCone (-1) (by decide)

private theorem cone086 : Cone 3652806161 998223830 3820994032 1044185519 :=
  signCone (-1) (by decide)

private theorem cone087 : Cone 3820994032 1044185519 3989181903 1090147208 :=
  signCone (-1) (by decide)

private theorem cone088 : Cone 3989181903 1090147208 4157369774 1136108897 :=
  signCone (-1) (by decide)

private theorem cone089 : Cone 4157369774 1136108897 4325557645 1182070586 :=
  signCone (-1) (by decide)

private theorem cone090 : Cone 4325557645 1182070586 4493745516 1228032275 :=
  signCone (-1) (by decide)

private theorem cone091 : Cone 4493745516 1228032275 4661933387 1273993964 :=
  signCone (-1) (by decide)

private theorem cone092 : Cone 4661933387 1273993964 4830121258 1319955653 :=
  signCone (-1) (by decide)

private theorem cone093 : Cone 4830121258 1319955653 4998309129 1365917342 :=
  signCone (-1) (by decide)

private theorem cone094 : Cone 4998309129 1365917342 5166497000 1411879031 :=
  signCone (-1) (by decide)

private theorem cone095 : Cone 5166497000 1411879031 5334684871 1457840720 :=
  signCone (-1) (by decide)

private theorem cone096 : Cone 5334684871 1457840720 5502872742 1503802409 :=
  signCone (-1) (by decide)

private theorem cone097 : Cone 5502872742 1503802409 5671060613 1549764098 :=
  signCone (-1) (by decide)

private theorem cone098 : Cone 5671060613 1549764098 5839248484 1595725787 :=
  signCone (-1) (by decide)

private theorem cone099 : Cone 5839248484 1595725787 6007436355 1641687476 :=
  signCone (-1) (by decide)

private theorem cone100 : Cone 6007436355 1641687476 6175624226 1687649165 :=
  signCone (-1) (by decide)

private theorem cone101 : Cone 6175624226 1687649165 6343812097 1733610854 :=
  signCone (-1) (by decide)

private theorem cone102 : Cone 6343812097 1733610854 6511999968 1779572543 :=
  signCone (-1) (by decide)

private theorem cone103 : Cone 6511999968 1779572543 6680187839 1825534232 :=
  signCone (-1) (by decide)

private theorem cone104 : Cone 6680187839 1825534232 6848375710 1871495921 :=
  signCone (-1) (by decide)

private theorem cone105 : Cone 6848375710 1871495921 7016563581 1917457610 :=
  signCone (-1) (by decide)

private theorem cone106 : Cone 7016563581 1917457610 7184751452 1963419299 :=
  signCone (-1) (by decide)

private theorem cone107 : Cone 7184751452 1963419299 7352939323 2009380988 :=
  signCone (-1) (by decide)

private theorem cone108 : Cone 7352939323 2009380988 7521127194 2055342677 :=
  signCone (-1) (by decide)

private theorem cone109 : Cone 7521127194 2055342677 7689315065 2101304366 :=
  signCone (-1) (by decide)

private theorem cone110 : Cone 7689315065 2101304366 7857502936 2147266055 :=
  signCone (-1) (by decide)

private theorem cone111 : Cone 7857502936 2147266055 8025690807 2193227744 :=
  signCone (-1) (by decide)

private theorem cone112 : Cone 8025690807 2193227744 8193878678 2239189433 :=
  signCone (-1) (by decide)

private theorem cone113 : Cone 8193878678 2239189433 8362066549 2285151122 :=
  signCone (-1) (by decide)

private theorem cone114 : Cone 8362066549 2285151122 8530254420 2331112811 :=
  signCone (-1) (by decide)

private theorem cone115 : Cone 8530254420 2331112811 8698442291 2377074500 :=
  signCone (-1) (by decide)

private theorem cone116 : Cone 8698442291 2377074500 8866630162 2423036189 :=
  signCone (-1) (by decide)

private theorem cone117 : Cone 8866630162 2423036189 9034818033 2468997878 :=
  signCone (-1) (by decide)

private theorem cone118 : Cone 9034818033 2468997878 9203005904 2514959567 :=
  signCone (-1) (by decide)

private theorem cone119 : Cone 9203005904 2514959567 9371193775 2560921256 :=
  signCone (-1) (by decide)

private theorem cone120 : Cone 9371193775 2560921256 9539381646 2606882945 :=
  signCone (-1) (by decide)

private theorem cone121 : Cone 9539381646 2606882945 9707569517 2652844634 :=
  signCone (-1) (by decide)

private theorem cone122 : Cone 9707569517 2652844634 9875757388 2698806323 :=
  signCone (-1) (by decide)

private theorem cone123 : Cone 9875757388 2698806323 10043945259 2744768012 :=
  signCone (-1) (by decide)

private theorem cone124 : Cone 10043945259 2744768012 10212133130 2790729701 :=
  signCone (-1) (by decide)

private theorem cone125 : Cone 10212133130 2790729701 10380321001 2836691390 :=
  signCone (-1) (by decide)

private theorem cone126 : Cone 10380321001 2836691390 10548508872 2882653079 :=
  signCone (-1) (by decide)

private theorem cone127 : Cone 10548508872 2882653079 10716696743 2928614768 :=
  signCone (-1) (by decide)

private theorem cone128 : Cone 10716696743 2928614768 10884884614 2974576457 :=
  signCone (-1) (by decide)

private theorem cone129 : Cone 10884884614 2974576457 11053072485 3020538146 :=
  signCone (-1) (by decide)

private theorem cone130 : Cone 11053072485 3020538146 11221260356 3066499835 :=
  signCone (-1) (by decide)

private theorem cone131 : Cone 11221260356 3066499835 11389448227 3112461524 :=
  signCone (-1) (by decide)

private theorem cone132 : Cone 11389448227 3112461524 11557636098 3158423213 :=
  signCone (-1) (by decide)

private theorem cone133 : Cone 11557636098 3158423213 11725823969 3204384902 :=
  signCone (-1) (by decide)

private theorem cone134 : Cone 11725823969 3204384902 11894011840 3250346591 :=
  signCone (-1) (by decide)

private theorem cone135 : Cone 11894011840 3250346591 12062199711 3296308280 :=
  signCone (-1) (by decide)

private theorem cone136 : Cone 12062199711 3296308280 12230387582 3342269969 :=
  signCone (-1) (by decide)

private theorem cone137 : Cone 12230387582 3342269969 12398575453 3388231658 :=
  signCone (-1) (by decide)

private theorem cone138 : Cone 12398575453 3388231658 12566763324 3434193347 :=
  signCone (-1) (by decide)

private theorem cone139 : Cone 12566763324 3434193347 12734951195 3480155036 :=
  signCone (-1) (by decide)

private theorem cone140 : Cone 12734951195 3480155036 12903139066 3526116725 :=
  signCone (-1) (by decide)

private theorem cone141 : Cone 12903139066 3526116725 13071326937 3572078414 :=
  signCone (-1) (by decide)

private theorem cone142 : Cone 13071326937 3572078414 13239514808 3618040103 :=
  signCone (-1) (by decide)

private theorem cone143 : Cone 13239514808 3618040103 13407702679 3664001792 :=
  signCone (-1) (by decide)

private theorem cone144 : Cone 13407702679 3664001792 13575890550 3709963481 :=
  signCone (-1) (by decide)

private theorem cone145 : Cone 13575890550 3709963481 68047640621 18595779094 :=
  signCone (-1) (by decide)

private theorem cone146 : Cone 68047640621 18595779094 326662312555 89268931989 :=
  signCone (-1) (by decide)

private theorem cone147 : Cone 326662312555 89268931989 585276984489 159942084884 :=
  signCone (-1) (by decide)

private theorem cone148 : Cone 585276984489 159942084884 843891656423 230615237779 :=
  signCone (-1) (by decide)

private theorem cone149 : Cone 843891656423 230615237779 1946397984780 531903628453 :=
  signCone (-1) (by decide)

private theorem cone150 : Cone 1946397984780 531903628453 3048904313137 833192019127 :=
  signCone (-1) (by decide)

private theorem cone151 : Cone 3048904313137 833192019127 4151410641494 1134480409801 :=
  signCone (-1) (by decide)

private theorem cone152 : Cone 4151410641494 1134480409801 26010970177321 7108170849480 :=
  signCone (-1) (by decide)

private theorem cone153 : Cone 26010970177321 7108170849480 kk2 41514544687079 :=
  signCone (-1) (by decide)

private theorem cone154 : Cone kk2 41514544687079 kk169 kk170 :=
  signCone (-1) (by decide)

private theorem cone155 : Cone kk169 kk170 kk306 kk311 :=
  signCone (-1) (by decide)

private theorem cone156 : Cone kk306 kk311 kk23 kk27 :=
  signCone (-1) (by decide)

private theorem cone157 : Cone kk23 kk27 kk9 kk12 :=
  signCone (-1) (by decide)

private theorem cone158 : Cone kk9 kk12 kk293 kk294 :=
  signCone (-1) (by decide)

private theorem cone159 : Cone kk293 kk294 kk3 kk4 :=
  signCone (-1) (by decide)

private theorem cone160 : Cone kk3 kk4 kk233 kk234 :=
  signCone (-1) (by decide)

private theorem cone161 : Cone kk233 kk234 kk223 kk235 :=
  signCone (-1) (by decide)

private theorem cone162 : Cone kk223 kk235 kk224 kk236 :=
  signCone (-1) (by decide)

private theorem cone163 : Cone kk224 kk236 kk13 kk14 :=
  signCone (-1) (by decide)

private theorem cone164 : Cone kk13 kk14 kk25 kk29 :=
  signCone (-1) (by decide)

private theorem cone165 : Cone kk25 kk29 kk215 kk225 :=
  signCone (-1) (by decide)

private theorem cone166 : Cone kk215 kk225 kk216 kk217 :=
  signCone (-1) (by decide)

private theorem cone167 : Cone kk216 kk217 kk218 kk219 :=
  signCone (-1) (by decide)

private theorem cone168 : Cone kk218 kk219 kk6 kk8 :=
  signCone (-1) (by decide)

private theorem cone169 : Cone kk6 kk8 kk171 kk194 :=
  signCone (-1) (by decide)

private theorem cone170 : Cone kk171 kk194 kk172 kk195 :=
  signCone (-1) (by decide)

private theorem cone171 : Cone kk172 kk195 kk173 kk174 :=
  signCone (-1) (by decide)

private theorem cone172 : Cone kk173 kk174 kk175 kk176 :=
  signCone (-1) (by decide)

private theorem cone173 : Cone kk175 kk176 kk177 kk178 :=
  signCone (-1) (by decide)

private theorem cone174 : Cone kk177 kk178 kk179 kk180 :=
  signCone (-1) (by decide)

private theorem cone175 : Cone kk179 kk180 kk181 kk182 :=
  signCone (-1) (by decide)

private theorem cone176 : Cone kk181 kk182 kk141 kk183 :=
  signCone (-1) (by decide)

private theorem cone177 : Cone kk141 kk183 kk142 kk184 :=
  signCone (-1) (by decide)

private theorem cone178 : Cone kk142 kk184 kk143 kk185 :=
  signCone (-1) (by decide)

private theorem cone179 : Cone kk143 kk185 kk144 kk186 :=
  signCone (-1) (by decide)

private theorem cone180 : Cone kk144 kk186 kk145 kk187 :=
  signCone (-1) (by decide)

private theorem cone181 : Cone kk145 kk187 kk0 kk1 :=
  signCone (-1) (by decide)

private theorem cone182 : Cone kk0 kk1 kk10 kk11 :=
  signCone (-1) (by decide)

private theorem cone183 : Cone kk10 kk11 kk387 kk388 :=
  outside (by decide)

private theorem cone184 : Cone kk387 kk388 kk31 kk32 :=
  outside (by decide)

private theorem cone185 : Cone kk10 kk11 kk31 kk32 :=
  splitCone (by decide) cone183 cone184

private theorem cone186 : Cone kk31 kk32 kk33 kk34 :=
  outside (by decide)

private theorem cone187 : Cone kk10 kk11 kk33 kk34 :=
  splitCone (by decide) cone185 cone186

private theorem cone188 : Cone kk33 kk34 kk35 kk45 :=
  outside (by decide)

private theorem cone189 : Cone kk10 kk11 kk35 kk45 :=
  splitCone (by decide) cone187 cone188

private theorem cone190 : Cone kk35 kk45 kk36 kk46 :=
  signCone 1 (by decide)

private theorem cone191 : Cone kk10 kk11 kk36 kk46 :=
  splitCone (by decide) cone189 cone190

private theorem cone192 : Cone kk36 kk46 kk19 kk20 :=
  signCone 1 (by decide)

private theorem cone193 : Cone kk10 kk11 kk19 kk20 :=
  splitCone (by decide) cone191 cone192

private theorem cone194 : Cone kk0 kk1 kk19 kk20 :=
  splitCone (by decide) cone182 cone193

private theorem cone195 : Cone kk19 kk20 kk37 kk47 :=
  signCone 1 (by decide)

private theorem cone196 : Cone kk0 kk1 kk37 kk47 :=
  splitCone (by decide) cone194 cone195

private theorem cone197 : Cone kk37 kk47 kk38 kk48 :=
  signCone 1 (by decide)

private theorem cone198 : Cone kk0 kk1 kk38 kk48 :=
  splitCone (by decide) cone196 cone197

private theorem cone199 : Cone kk38 kk48 kk39 kk49 :=
  signCone 1 (by decide)

private theorem cone200 : Cone kk0 kk1 kk39 kk49 :=
  splitCone (by decide) cone198 cone199

private theorem cone201 : Cone kk39 kk49 kk40 kk50 :=
  signCone 1 (by decide)

private theorem cone202 : Cone kk0 kk1 kk40 kk50 :=
  splitCone (by decide) cone200 cone201

private theorem cone203 : Cone kk40 kk50 kk41 kk51 :=
  signCone 1 (by decide)

private theorem cone204 : Cone kk0 kk1 kk41 kk51 :=
  splitCone (by decide) cone202 cone203

private theorem cone205 : Cone kk41 kk51 kk42 kk52 :=
  signCone 1 (by decide)

private theorem cone206 : Cone kk0 kk1 kk42 kk52 :=
  splitCone (by decide) cone204 cone205

private theorem cone207 : Cone kk42 kk52 kk43 kk53 :=
  signCone 1 (by decide)

private theorem cone208 : Cone kk0 kk1 kk43 kk53 :=
  splitCone (by decide) cone206 cone207

private theorem cone209 : Cone kk43 kk53 kk44 kk54 :=
  signCone 1 (by decide)

private theorem cone210 : Cone kk0 kk1 kk44 kk54 :=
  splitCone (by decide) cone208 cone209

private theorem cone211 : Cone kk44 kk54 kk55 kk56 :=
  signCone 1 (by decide)

private theorem cone212 : Cone kk0 kk1 kk55 kk56 :=
  splitCone (by decide) cone210 cone211

private theorem cone213 : Cone kk55 kk56 kk57 kk58 :=
  signCone 1 (by decide)

private theorem cone214 : Cone kk0 kk1 kk57 kk58 :=
  splitCone (by decide) cone212 cone213

private theorem cone215 : Cone kk57 kk58 kk59 kk60 :=
  signCone 1 (by decide)

private theorem cone216 : Cone kk0 kk1 kk59 kk60 :=
  splitCone (by decide) cone214 cone215

private theorem cone217 : Cone kk59 kk60 kk61 kk62 :=
  signCone 1 (by decide)

private theorem cone218 : Cone kk0 kk1 kk61 kk62 :=
  splitCone (by decide) cone216 cone217

private theorem cone219 : Cone kk61 kk62 kk63 kk64 :=
  signCone 1 (by decide)

private theorem cone220 : Cone kk0 kk1 kk63 kk64 :=
  splitCone (by decide) cone218 cone219

private theorem cone221 : Cone kk63 kk64 kk65 kk66 :=
  signCone 1 (by decide)

private theorem cone222 : Cone kk0 kk1 kk65 kk66 :=
  splitCone (by decide) cone220 cone221

private theorem cone223 : Cone kk65 kk66 kk67 kk68 :=
  signCone 1 (by decide)

private theorem cone224 : Cone kk0 kk1 kk67 kk68 :=
  splitCone (by decide) cone222 cone223

private theorem cone225 : Cone kk67 kk68 kk69 kk70 :=
  signCone 1 (by decide)

private theorem cone226 : Cone kk0 kk1 kk69 kk70 :=
  splitCone (by decide) cone224 cone225

private theorem cone227 : Cone kk69 kk70 kk71 kk72 :=
  signCone 1 (by decide)

private theorem cone228 : Cone kk0 kk1 kk71 kk72 :=
  splitCone (by decide) cone226 cone227

private theorem cone229 : Cone kk71 kk72 kk73 kk74 :=
  signCone 1 (by decide)

private theorem cone230 : Cone kk0 kk1 kk73 kk74 :=
  splitCone (by decide) cone228 cone229

private theorem cone231 : Cone kk73 kk74 kk75 kk76 :=
  signCone 1 (by decide)

private theorem cone232 : Cone kk0 kk1 kk75 kk76 :=
  splitCone (by decide) cone230 cone231

private theorem cone233 : Cone kk75 kk76 kk77 kk78 :=
  signCone 1 (by decide)

private theorem cone234 : Cone kk0 kk1 kk77 kk78 :=
  splitCone (by decide) cone232 cone233

private theorem cone235 : Cone kk77 kk78 kk79 kk80 :=
  signCone 1 (by decide)

private theorem cone236 : Cone kk0 kk1 kk79 kk80 :=
  splitCone (by decide) cone234 cone235

private theorem cone237 : Cone kk79 kk80 kk81 kk82 :=
  signCone 1 (by decide)

private theorem cone238 : Cone kk0 kk1 kk81 kk82 :=
  splitCone (by decide) cone236 cone237

private theorem cone239 : Cone kk81 kk82 kk83 kk84 :=
  signCone 1 (by decide)

private theorem cone240 : Cone kk0 kk1 kk83 kk84 :=
  splitCone (by decide) cone238 cone239

private theorem cone241 : Cone kk83 kk84 kk85 kk86 :=
  signCone 1 (by decide)

private theorem cone242 : Cone kk0 kk1 kk85 kk86 :=
  splitCone (by decide) cone240 cone241

private theorem cone243 : Cone kk85 kk86 kk87 kk88 :=
  signCone 1 (by decide)

private theorem cone244 : Cone kk0 kk1 kk87 kk88 :=
  splitCone (by decide) cone242 cone243

private theorem cone245 : Cone kk87 kk88 kk89 kk90 :=
  signCone 1 (by decide)

private theorem cone246 : Cone kk0 kk1 kk89 kk90 :=
  splitCone (by decide) cone244 cone245

private theorem cone247 : Cone kk89 kk90 kk91 kk92 :=
  signCone 1 (by decide)

private theorem cone248 : Cone kk0 kk1 kk91 kk92 :=
  splitCone (by decide) cone246 cone247

private theorem cone249 : Cone kk91 kk92 kk93 kk94 :=
  signCone 1 (by decide)

private theorem cone250 : Cone kk0 kk1 kk93 kk94 :=
  splitCone (by decide) cone248 cone249

private theorem cone251 : Cone kk93 kk94 kk95 kk96 :=
  signCone 1 (by decide)

private theorem cone252 : Cone kk0 kk1 kk95 kk96 :=
  splitCone (by decide) cone250 cone251

private theorem cone253 : Cone kk95 kk96 kk97 kk98 :=
  signCone 1 (by decide)

private theorem cone254 : Cone kk0 kk1 kk97 kk98 :=
  splitCone (by decide) cone252 cone253

private theorem cone255 : Cone kk97 kk98 kk99 kk100 :=
  signCone 1 (by decide)

private theorem cone256 : Cone kk0 kk1 kk99 kk100 :=
  splitCone (by decide) cone254 cone255

private theorem cone257 : Cone kk99 kk100 kk101 kk102 :=
  signCone 1 (by decide)

private theorem cone258 : Cone kk0 kk1 kk101 kk102 :=
  splitCone (by decide) cone256 cone257

private theorem cone259 : Cone kk101 kk102 kk103 kk104 :=
  signCone 1 (by decide)

private theorem cone260 : Cone kk0 kk1 kk103 kk104 :=
  splitCone (by decide) cone258 cone259

private theorem cone261 : Cone kk103 kk104 kk105 kk106 :=
  signCone 1 (by decide)

private theorem cone262 : Cone kk0 kk1 kk105 kk106 :=
  splitCone (by decide) cone260 cone261

private theorem cone263 : Cone kk105 kk106 kk107 kk108 :=
  signCone 1 (by decide)

private theorem cone264 : Cone kk0 kk1 kk107 kk108 :=
  splitCone (by decide) cone262 cone263

private theorem cone265 : Cone kk107 kk108 kk109 kk110 :=
  signCone 1 (by decide)

private theorem cone266 : Cone kk0 kk1 kk109 kk110 :=
  splitCone (by decide) cone264 cone265

private theorem cone267 : Cone kk109 kk110 kk111 kk112 :=
  signCone 1 (by decide)

private theorem cone268 : Cone kk0 kk1 kk111 kk112 :=
  splitCone (by decide) cone266 cone267

private theorem cone269 : Cone kk111 kk112 kk113 kk114 :=
  signCone 1 (by decide)

private theorem cone270 : Cone kk0 kk1 kk113 kk114 :=
  splitCone (by decide) cone268 cone269

private theorem cone271 : Cone kk113 kk114 kk115 kk116 :=
  signCone 1 (by decide)

private theorem cone272 : Cone kk0 kk1 kk115 kk116 :=
  splitCone (by decide) cone270 cone271

private theorem cone273 : Cone kk115 kk116 kk117 kk118 :=
  signCone 1 (by decide)

private theorem cone274 : Cone kk0 kk1 kk117 kk118 :=
  splitCone (by decide) cone272 cone273

private theorem cone275 : Cone kk117 kk118 kk119 kk120 :=
  signCone 1 (by decide)

private theorem cone276 : Cone kk0 kk1 kk119 kk120 :=
  splitCone (by decide) cone274 cone275

private theorem cone277 : Cone kk119 kk120 kk121 kk122 :=
  signCone 1 (by decide)

private theorem cone278 : Cone kk0 kk1 kk121 kk122 :=
  splitCone (by decide) cone276 cone277

private theorem cone279 : Cone kk121 kk122 kk123 kk124 :=
  signCone 1 (by decide)

private theorem cone280 : Cone kk0 kk1 kk123 kk124 :=
  splitCone (by decide) cone278 cone279

private theorem cone281 : Cone kk123 kk124 kk125 kk146 :=
  signCone 1 (by decide)

private theorem cone282 : Cone kk0 kk1 kk125 kk146 :=
  splitCone (by decide) cone280 cone281

private theorem cone283 : Cone kk125 kk146 kk126 kk147 :=
  signCone 1 (by decide)

private theorem cone284 : Cone kk0 kk1 kk126 kk147 :=
  splitCone (by decide) cone282 cone283

private theorem cone285 : Cone kk126 kk147 kk127 kk148 :=
  signCone 1 (by decide)

private theorem cone286 : Cone kk0 kk1 kk127 kk148 :=
  splitCone (by decide) cone284 cone285

private theorem cone287 : Cone kk127 kk148 kk128 kk149 :=
  signCone 1 (by decide)

private theorem cone288 : Cone kk0 kk1 kk128 kk149 :=
  splitCone (by decide) cone286 cone287

private theorem cone289 : Cone kk128 kk149 kk129 kk150 :=
  signCone 1 (by decide)

private theorem cone290 : Cone kk0 kk1 kk129 kk150 :=
  splitCone (by decide) cone288 cone289

private theorem cone291 : Cone kk129 kk150 kk130 kk151 :=
  signCone 1 (by decide)

private theorem cone292 : Cone kk0 kk1 kk130 kk151 :=
  splitCone (by decide) cone290 cone291

private theorem cone293 : Cone kk130 kk151 kk131 kk152 :=
  signCone 1 (by decide)

private theorem cone294 : Cone kk0 kk1 kk131 kk152 :=
  splitCone (by decide) cone292 cone293

private theorem cone295 : Cone kk131 kk152 kk132 kk153 :=
  signCone 1 (by decide)

private theorem cone296 : Cone kk0 kk1 kk132 kk153 :=
  splitCone (by decide) cone294 cone295

private theorem cone297 : Cone kk132 kk153 kk133 kk154 :=
  signCone 1 (by decide)

private theorem cone298 : Cone kk0 kk1 kk133 kk154 :=
  splitCone (by decide) cone296 cone297

private theorem cone299 : Cone kk133 kk154 kk134 kk155 :=
  signCone 1 (by decide)

private theorem cone300 : Cone kk0 kk1 kk134 kk155 :=
  splitCone (by decide) cone298 cone299

private theorem cone301 : Cone kk134 kk155 kk135 kk156 :=
  signCone 1 (by decide)

private theorem cone302 : Cone kk0 kk1 kk135 kk156 :=
  splitCone (by decide) cone300 cone301

private theorem cone303 : Cone kk135 kk156 kk136 kk157 :=
  signCone 1 (by decide)

private theorem cone304 : Cone kk0 kk1 kk136 kk157 :=
  splitCone (by decide) cone302 cone303

private theorem cone305 : Cone kk136 kk157 kk137 kk158 :=
  signCone 1 (by decide)

private theorem cone306 : Cone kk0 kk1 kk137 kk158 :=
  splitCone (by decide) cone304 cone305

private theorem cone307 : Cone kk137 kk158 kk138 kk159 :=
  signCone 1 (by decide)

private theorem cone308 : Cone kk0 kk1 kk138 kk159 :=
  splitCone (by decide) cone306 cone307

private theorem cone309 : Cone kk138 kk159 kk160 kk161 :=
  signCone 1 (by decide)

private theorem cone310 : Cone kk0 kk1 kk160 kk161 :=
  splitCone (by decide) cone308 cone309

private theorem cone311 : Cone kk160 kk161 kk162 kk163 :=
  signCone 1 (by decide)

private theorem cone312 : Cone kk0 kk1 kk162 kk163 :=
  splitCone (by decide) cone310 cone311

private theorem cone313 : Cone kk162 kk163 kk164 kk165 :=
  signCone 1 (by decide)

private theorem cone314 : Cone kk0 kk1 kk164 kk165 :=
  splitCone (by decide) cone312 cone313

private theorem cone315 : Cone kk164 kk165 kk166 kk167 :=
  signCone 1 (by decide)

private theorem cone316 : Cone kk0 kk1 kk166 kk167 :=
  splitCone (by decide) cone314 cone315

private theorem cone317 : Cone kk166 kk167 kk168 kk188 :=
  signCone 1 (by decide)

private theorem cone318 : Cone kk0 kk1 kk168 kk188 :=
  splitCone (by decide) cone316 cone317

private theorem cone319 : Cone kk168 kk188 kk5 kk7 :=
  signCone 1 (by decide)

private theorem cone320 : Cone kk0 kk1 kk5 kk7 :=
  splitCone (by decide) cone318 cone319

private theorem cone321 : Cone kk145 kk187 kk5 kk7 :=
  splitCone (by decide) cone181 cone320

private theorem cone322 : Cone kk144 kk186 kk5 kk7 :=
  splitCone (by decide) cone180 cone321

private theorem cone323 : Cone kk143 kk185 kk5 kk7 :=
  splitCone (by decide) cone179 cone322

private theorem cone324 : Cone kk142 kk184 kk5 kk7 :=
  splitCone (by decide) cone178 cone323

private theorem cone325 : Cone kk141 kk183 kk5 kk7 :=
  splitCone (by decide) cone177 cone324

private theorem cone326 : Cone kk181 kk182 kk5 kk7 :=
  splitCone (by decide) cone176 cone325

private theorem cone327 : Cone kk179 kk180 kk5 kk7 :=
  splitCone (by decide) cone175 cone326

private theorem cone328 : Cone kk177 kk178 kk5 kk7 :=
  splitCone (by decide) cone174 cone327

private theorem cone329 : Cone kk175 kk176 kk5 kk7 :=
  splitCone (by decide) cone173 cone328

private theorem cone330 : Cone kk173 kk174 kk5 kk7 :=
  splitCone (by decide) cone172 cone329

private theorem cone331 : Cone kk172 kk195 kk5 kk7 :=
  splitCone (by decide) cone171 cone330

private theorem cone332 : Cone kk171 kk194 kk5 kk7 :=
  splitCone (by decide) cone170 cone331

private theorem cone333 : Cone kk6 kk8 kk5 kk7 :=
  splitCone (by decide) cone169 cone332

private theorem cone334 : Cone kk5 kk7 kk189 kk196 :=
  signCone 1 (by decide)

private theorem cone335 : Cone kk6 kk8 kk189 kk196 :=
  splitCone (by decide) cone333 cone334

private theorem cone336 : Cone kk189 kk196 kk190 kk197 :=
  signCone 1 (by decide)

private theorem cone337 : Cone kk6 kk8 kk190 kk197 :=
  splitCone (by decide) cone335 cone336

private theorem cone338 : Cone kk190 kk197 kk191 kk198 :=
  signCone 1 (by decide)

private theorem cone339 : Cone kk6 kk8 kk191 kk198 :=
  splitCone (by decide) cone337 cone338

private theorem cone340 : Cone kk191 kk198 kk199 kk200 :=
  signCone 1 (by decide)

private theorem cone341 : Cone kk6 kk8 kk199 kk200 :=
  splitCone (by decide) cone339 cone340

private theorem cone342 : Cone kk199 kk200 kk201 kk202 :=
  signCone 1 (by decide)

private theorem cone343 : Cone kk6 kk8 kk201 kk202 :=
  splitCone (by decide) cone341 cone342

private theorem cone344 : Cone kk201 kk202 kk203 kk204 :=
  signCone 1 (by decide)

private theorem cone345 : Cone kk6 kk8 kk203 kk204 :=
  splitCone (by decide) cone343 cone344

private theorem cone346 : Cone kk203 kk204 kk205 kk206 :=
  signCone 1 (by decide)

private theorem cone347 : Cone kk6 kk8 kk205 kk206 :=
  splitCone (by decide) cone345 cone346

private theorem cone348 : Cone kk205 kk206 kk207 kk208 :=
  signCone 1 (by decide)

private theorem cone349 : Cone kk6 kk8 kk207 kk208 :=
  splitCone (by decide) cone347 cone348

private theorem cone350 : Cone kk207 kk208 kk209 kk210 :=
  signCone 1 (by decide)

private theorem cone351 : Cone kk6 kk8 kk209 kk210 :=
  splitCone (by decide) cone349 cone350

private theorem cone352 : Cone kk209 kk210 kk211 kk220 :=
  signCone 1 (by decide)

private theorem cone353 : Cone kk6 kk8 kk211 kk220 :=
  splitCone (by decide) cone351 cone352

private theorem cone354 : Cone kk211 kk220 kk212 kk221 :=
  signCone 1 (by decide)

private theorem cone355 : Cone kk6 kk8 kk212 kk221 :=
  splitCone (by decide) cone353 cone354

private theorem cone356 : Cone kk212 kk221 kk213 kk222 :=
  signCone 1 (by decide)

private theorem cone357 : Cone kk6 kk8 kk213 kk222 :=
  splitCone (by decide) cone355 cone356

private theorem cone358 : Cone kk213 kk222 kk15 kk16 :=
  signCone 1 (by decide)

private theorem cone359 : Cone kk6 kk8 kk15 kk16 :=
  splitCone (by decide) cone357 cone358

private theorem cone360 : Cone kk218 kk219 kk15 kk16 :=
  splitCone (by decide) cone168 cone359

private theorem cone361 : Cone kk216 kk217 kk15 kk16 :=
  splitCone (by decide) cone167 cone360

private theorem cone362 : Cone kk215 kk225 kk15 kk16 :=
  splitCone (by decide) cone166 cone361

private theorem cone363 : Cone kk25 kk29 kk15 kk16 :=
  splitCone (by decide) cone165 cone362

private theorem cone364 : Cone kk15 kk16 kk26 kk30 :=
  signCone 1 (by decide)

private theorem cone365 : Cone kk25 kk29 kk26 kk30 :=
  splitCone (by decide) cone363 cone364

private theorem cone366 : Cone kk13 kk14 kk26 kk30 :=
  splitCone (by decide) cone164 cone365

private theorem cone367 : Cone kk26 kk30 kk226 kk227 :=
  signCone 1 (by decide)

private theorem cone368 : Cone kk13 kk14 kk226 kk227 :=
  splitCone (by decide) cone366 cone367

private theorem cone369 : Cone kk226 kk227 kk228 kk229 :=
  signCone 1 (by decide)

private theorem cone370 : Cone kk13 kk14 kk228 kk229 :=
  splitCone (by decide) cone368 cone369

private theorem cone371 : Cone kk228 kk229 kk230 kk231 :=
  signCone 1 (by decide)

private theorem cone372 : Cone kk13 kk14 kk230 kk231 :=
  splitCone (by decide) cone370 cone371

private theorem cone373 : Cone kk230 kk231 kk232 kk237 :=
  signCone 1 (by decide)

private theorem cone374 : Cone kk13 kk14 kk232 kk237 :=
  splitCone (by decide) cone372 cone373

private theorem cone375 : Cone kk232 kk237 kk17 kk18 :=
  signCone 1 (by decide)

private theorem cone376 : Cone kk13 kk14 kk17 kk18 :=
  splitCone (by decide) cone374 cone375

private theorem cone377 : Cone kk224 kk236 kk17 kk18 :=
  splitCone (by decide) cone163 cone376

private theorem cone378 : Cone kk223 kk235 kk17 kk18 :=
  splitCone (by decide) cone162 cone377

private theorem cone379 : Cone kk233 kk234 kk17 kk18 :=
  splitCone (by decide) cone161 cone378

private theorem cone380 : Cone kk3 kk4 kk17 kk18 :=
  splitCone (by decide) cone160 cone379

private theorem cone381 : Cone kk17 kk18 kk238 kk239 :=
  signCone 1 (by decide)

private theorem cone382 : Cone kk3 kk4 kk238 kk239 :=
  splitCone (by decide) cone380 cone381

private theorem cone383 : Cone kk238 kk239 kk240 kk241 :=
  signCone 1 (by decide)

private theorem cone384 : Cone kk3 kk4 kk240 kk241 :=
  splitCone (by decide) cone382 cone383

private theorem cone385 : Cone kk240 kk241 kk242 kk243 :=
  signCone 1 (by decide)

private theorem cone386 : Cone kk3 kk4 kk242 kk243 :=
  splitCone (by decide) cone384 cone385

private theorem cone387 : Cone kk242 kk243 kk244 kk245 :=
  signCone 1 (by decide)

private theorem cone388 : Cone kk3 kk4 kk244 kk245 :=
  splitCone (by decide) cone386 cone387

private theorem cone389 : Cone kk244 kk245 kk246 kk247 :=
  signCone 1 (by decide)

private theorem cone390 : Cone kk3 kk4 kk246 kk247 :=
  splitCone (by decide) cone388 cone389

private theorem cone391 : Cone kk246 kk247 kk248 kk249 :=
  signCone 1 (by decide)

private theorem cone392 : Cone kk3 kk4 kk248 kk249 :=
  splitCone (by decide) cone390 cone391

private theorem cone393 : Cone kk248 kk249 kk250 kk251 :=
  signCone 1 (by decide)

private theorem cone394 : Cone kk3 kk4 kk250 kk251 :=
  splitCone (by decide) cone392 cone393

private theorem cone395 : Cone kk250 kk251 kk252 kk253 :=
  signCone 1 (by decide)

private theorem cone396 : Cone kk3 kk4 kk252 kk253 :=
  splitCone (by decide) cone394 cone395

private theorem cone397 : Cone kk252 kk253 kk254 kk269 :=
  signCone 1 (by decide)

private theorem cone398 : Cone kk3 kk4 kk254 kk269 :=
  splitCone (by decide) cone396 cone397

private theorem cone399 : Cone kk254 kk269 kk255 kk270 :=
  signCone 1 (by decide)

private theorem cone400 : Cone kk3 kk4 kk255 kk270 :=
  splitCone (by decide) cone398 cone399

private theorem cone401 : Cone kk255 kk270 kk256 kk271 :=
  signCone 1 (by decide)

private theorem cone402 : Cone kk3 kk4 kk256 kk271 :=
  splitCone (by decide) cone400 cone401

private theorem cone403 : Cone kk256 kk271 kk257 kk272 :=
  signCone 1 (by decide)

private theorem cone404 : Cone kk3 kk4 kk257 kk272 :=
  splitCone (by decide) cone402 cone403

private theorem cone405 : Cone kk257 kk272 kk258 kk273 :=
  signCone 1 (by decide)

private theorem cone406 : Cone kk3 kk4 kk258 kk273 :=
  splitCone (by decide) cone404 cone405

private theorem cone407 : Cone kk258 kk273 kk259 kk274 :=
  signCone 1 (by decide)

private theorem cone408 : Cone kk3 kk4 kk259 kk274 :=
  splitCone (by decide) cone406 cone407

private theorem cone409 : Cone kk259 kk274 kk260 kk275 :=
  signCone 1 (by decide)

private theorem cone410 : Cone kk3 kk4 kk260 kk275 :=
  splitCone (by decide) cone408 cone409

private theorem cone411 : Cone kk260 kk275 kk261 kk276 :=
  signCone 1 (by decide)

private theorem cone412 : Cone kk3 kk4 kk261 kk276 :=
  splitCone (by decide) cone410 cone411

private theorem cone413 : Cone kk261 kk276 kk262 kk277 :=
  signCone 1 (by decide)

private theorem cone414 : Cone kk3 kk4 kk262 kk277 :=
  splitCone (by decide) cone412 cone413

private theorem cone415 : Cone kk262 kk277 kk263 kk278 :=
  signCone 1 (by decide)

private theorem cone416 : Cone kk3 kk4 kk263 kk278 :=
  splitCone (by decide) cone414 cone415

private theorem cone417 : Cone kk263 kk278 kk264 kk279 :=
  signCone 1 (by decide)

private theorem cone418 : Cone kk3 kk4 kk264 kk279 :=
  splitCone (by decide) cone416 cone417

private theorem cone419 : Cone kk264 kk279 kk265 kk280 :=
  signCone 1 (by decide)

private theorem cone420 : Cone kk3 kk4 kk265 kk280 :=
  splitCone (by decide) cone418 cone419

private theorem cone421 : Cone kk265 kk280 kk266 kk281 :=
  signCone 1 (by decide)

private theorem cone422 : Cone kk3 kk4 kk266 kk281 :=
  splitCone (by decide) cone420 cone421

private theorem cone423 : Cone kk266 kk281 kk267 kk282 :=
  signCone 1 (by decide)

private theorem cone424 : Cone kk3 kk4 kk267 kk282 :=
  splitCone (by decide) cone422 cone423

private theorem cone425 : Cone kk267 kk282 kk268 kk283 :=
  signCone 1 (by decide)

private theorem cone426 : Cone kk3 kk4 kk268 kk283 :=
  splitCone (by decide) cone424 cone425

private theorem cone427 : Cone kk268 kk283 kk284 kk285 :=
  signCone 1 (by decide)

private theorem cone428 : Cone kk3 kk4 kk284 kk285 :=
  splitCone (by decide) cone426 cone427

private theorem cone429 : Cone kk284 kk285 kk286 kk287 :=
  signCone 1 (by decide)

private theorem cone430 : Cone kk3 kk4 kk286 kk287 :=
  splitCone (by decide) cone428 cone429

private theorem cone431 : Cone kk286 kk287 kk288 kk289 :=
  signCone 1 (by decide)

private theorem cone432 : Cone kk3 kk4 kk288 kk289 :=
  splitCone (by decide) cone430 cone431

private theorem cone433 : Cone kk288 kk289 kk290 kk291 :=
  signCone 1 (by decide)

private theorem cone434 : Cone kk3 kk4 kk290 kk291 :=
  splitCone (by decide) cone432 cone433

private theorem cone435 : Cone kk290 kk291 kk292 kk295 :=
  signCone 1 (by decide)

private theorem cone436 : Cone kk3 kk4 kk292 kk295 :=
  splitCone (by decide) cone434 cone435

private theorem cone437 : Cone kk292 kk295 kk21 kk22 :=
  signCone 1 (by decide)

private theorem cone438 : Cone kk3 kk4 kk21 kk22 :=
  splitCone (by decide) cone436 cone437

private theorem cone439 : Cone kk293 kk294 kk21 kk22 :=
  splitCone (by decide) cone159 cone438

private theorem cone440 : Cone kk9 kk12 kk21 kk22 :=
  splitCone (by decide) cone158 cone439

private theorem cone441 : Cone kk21 kk22 kk296 kk297 :=
  signCone 1 (by decide)

private theorem cone442 : Cone kk9 kk12 kk296 kk297 :=
  splitCone (by decide) cone440 cone441

private theorem cone443 : Cone kk296 kk297 kk298 kk299 :=
  signCone 1 (by decide)

private theorem cone444 : Cone kk9 kk12 kk298 kk299 :=
  splitCone (by decide) cone442 cone443

private theorem cone445 : Cone kk298 kk299 kk300 kk301 :=
  signCone 1 (by decide)

private theorem cone446 : Cone kk9 kk12 kk300 kk301 :=
  splitCone (by decide) cone444 cone445

private theorem cone447 : Cone kk300 kk301 kk302 kk303 :=
  signCone 1 (by decide)

private theorem cone448 : Cone kk9 kk12 kk302 kk303 :=
  splitCone (by decide) cone446 cone447

private theorem cone449 : Cone kk302 kk303 kk304 kk307 :=
  signCone 1 (by decide)

private theorem cone450 : Cone kk9 kk12 kk304 kk307 :=
  splitCone (by decide) cone448 cone449

private theorem cone451 : Cone kk304 kk307 kk305 kk308 :=
  signCone 1 (by decide)

private theorem cone452 : Cone kk9 kk12 kk305 kk308 :=
  splitCone (by decide) cone450 cone451

private theorem cone453 : Cone kk305 kk308 kk139 kk140 :=
  signCone 1 (by decide)

private theorem cone454 : Cone kk9 kk12 kk139 kk140 :=
  splitCone (by decide) cone452 cone453

private theorem cone455 : Cone kk23 kk27 kk139 kk140 :=
  splitCone (by decide) cone157 cone454

private theorem cone456 : Cone kk139 kk140 kk309 kk310 :=
  signCone 1 (by decide)

private theorem cone457 : Cone kk23 kk27 kk309 kk310 :=
  splitCone (by decide) cone455 cone456

private theorem cone458 : Cone kk309 kk310 kk24 kk28 :=
  signCone 1 (by decide)

private theorem cone459 : Cone kk23 kk27 kk24 kk28 :=
  splitCone (by decide) cone457 cone458

private theorem cone460 : Cone kk306 kk311 kk24 kk28 :=
  splitCone (by decide) cone156 cone459

private theorem cone461 : Cone kk169 kk170 kk24 kk28 :=
  splitCone (by decide) cone155 cone460

private theorem cone462 : Cone kk24 kk28 kk192 kk193 :=
  signCone 1 (by decide)

private theorem cone463 : Cone kk169 kk170 kk192 kk193 :=
  splitCone (by decide) cone461 cone462

private theorem cone464 : Cone kk2 41514544687079 kk192 kk193 :=
  splitCone (by decide) cone154 cone463

private theorem cone465 : Cone kk192 kk193 kk312 kk313 :=
  signCone 1 (by decide)

private theorem cone466 : Cone kk2 41514544687079 kk312 kk313 :=
  splitCone (by decide) cone464 cone465

private theorem cone467 : Cone kk312 kk313 kk314 kk315 :=
  signCone 1 (by decide)

private theorem cone468 : Cone kk2 41514544687079 kk314 kk315 :=
  splitCone (by decide) cone466 cone467

private theorem cone469 : Cone kk314 kk315 kk316 kk317 :=
  signCone 1 (by decide)

private theorem cone470 : Cone kk2 41514544687079 kk316 kk317 :=
  splitCone (by decide) cone468 cone469

private theorem cone471 : Cone kk316 kk317 kk318 kk319 :=
  signCone 1 (by decide)

private theorem cone472 : Cone kk2 41514544687079 kk318 kk319 :=
  splitCone (by decide) cone470 cone471

private theorem cone473 : Cone kk318 kk319 kk320 kk321 :=
  signCone 1 (by decide)

private theorem cone474 : Cone kk2 41514544687079 kk320 kk321 :=
  splitCone (by decide) cone472 cone473

private theorem cone475 : Cone kk320 kk321 kk322 kk323 :=
  signCone 1 (by decide)

private theorem cone476 : Cone kk2 41514544687079 kk322 kk323 :=
  splitCone (by decide) cone474 cone475

private theorem cone477 : Cone kk322 kk323 kk324 kk325 :=
  signCone 1 (by decide)

private theorem cone478 : Cone kk2 41514544687079 kk324 kk325 :=
  splitCone (by decide) cone476 cone477

private theorem cone479 : Cone kk324 kk325 kk326 kk327 :=
  signCone 1 (by decide)

private theorem cone480 : Cone kk2 41514544687079 kk326 kk327 :=
  splitCone (by decide) cone478 cone479

private theorem cone481 : Cone kk326 kk327 kk328 kk329 :=
  signCone 1 (by decide)

private theorem cone482 : Cone kk2 41514544687079 kk328 kk329 :=
  splitCone (by decide) cone480 cone481

private theorem cone483 : Cone kk328 kk329 kk330 kk331 :=
  signCone 1 (by decide)

private theorem cone484 : Cone kk2 41514544687079 kk330 kk331 :=
  splitCone (by decide) cone482 cone483

private theorem cone485 : Cone kk330 kk331 kk332 kk333 :=
  signCone 1 (by decide)

private theorem cone486 : Cone kk2 41514544687079 kk332 kk333 :=
  splitCone (by decide) cone484 cone485

private theorem cone487 : Cone kk332 kk333 kk334 kk335 :=
  signCone 1 (by decide)

private theorem cone488 : Cone kk2 41514544687079 kk334 kk335 :=
  splitCone (by decide) cone486 cone487

private theorem cone489 : Cone kk334 kk335 kk336 kk337 :=
  signCone 1 (by decide)

private theorem cone490 : Cone kk2 41514544687079 kk336 kk337 :=
  splitCone (by decide) cone488 cone489

private theorem cone491 : Cone kk336 kk337 kk338 kk339 :=
  signCone 1 (by decide)

private theorem cone492 : Cone kk2 41514544687079 kk338 kk339 :=
  splitCone (by decide) cone490 cone491

private theorem cone493 : Cone kk338 kk339 kk340 kk341 :=
  signCone 1 (by decide)

private theorem cone494 : Cone kk2 41514544687079 kk340 kk341 :=
  splitCone (by decide) cone492 cone493

private theorem cone495 : Cone kk340 kk341 kk342 kk360 :=
  signCone 1 (by decide)

private theorem cone496 : Cone kk2 41514544687079 kk342 kk360 :=
  splitCone (by decide) cone494 cone495

private theorem cone497 : Cone kk342 kk360 kk343 kk361 :=
  signCone 1 (by decide)

private theorem cone498 : Cone kk2 41514544687079 kk343 kk361 :=
  splitCone (by decide) cone496 cone497

private theorem cone499 : Cone kk343 kk361 kk344 kk362 :=
  signCone 1 (by decide)

private theorem cone500 : Cone kk2 41514544687079 kk344 kk362 :=
  splitCone (by decide) cone498 cone499

private theorem cone501 : Cone kk344 kk362 kk345 kk363 :=
  signCone 1 (by decide)

private theorem cone502 : Cone kk2 41514544687079 kk345 kk363 :=
  splitCone (by decide) cone500 cone501

private theorem cone503 : Cone kk345 kk363 kk346 kk364 :=
  signCone 1 (by decide)

private theorem cone504 : Cone kk2 41514544687079 kk346 kk364 :=
  splitCone (by decide) cone502 cone503

private theorem cone505 : Cone kk346 kk364 kk347 kk365 :=
  signCone 1 (by decide)

private theorem cone506 : Cone kk2 41514544687079 kk347 kk365 :=
  splitCone (by decide) cone504 cone505

private theorem cone507 : Cone kk347 kk365 kk348 kk366 :=
  signCone 1 (by decide)

private theorem cone508 : Cone kk2 41514544687079 kk348 kk366 :=
  splitCone (by decide) cone506 cone507

private theorem cone509 : Cone kk348 kk366 kk349 kk367 :=
  signCone 1 (by decide)

private theorem cone510 : Cone kk2 41514544687079 kk349 kk367 :=
  splitCone (by decide) cone508 cone509

private theorem cone511 : Cone kk349 kk367 kk350 kk368 :=
  signCone 1 (by decide)

private theorem cone512 : Cone kk2 41514544687079 kk350 kk368 :=
  splitCone (by decide) cone510 cone511

private theorem cone513 : Cone kk350 kk368 kk351 kk369 :=
  signCone 1 (by decide)

private theorem cone514 : Cone kk2 41514544687079 kk351 kk369 :=
  splitCone (by decide) cone512 cone513

private theorem cone515 : Cone kk351 kk369 kk352 kk370 :=
  signCone 1 (by decide)

private theorem cone516 : Cone kk2 41514544687079 kk352 kk370 :=
  splitCone (by decide) cone514 cone515

private theorem cone517 : Cone kk352 kk370 kk353 kk371 :=
  signCone 1 (by decide)

private theorem cone518 : Cone kk2 41514544687079 kk353 kk371 :=
  splitCone (by decide) cone516 cone517

private theorem cone519 : Cone kk353 kk371 kk354 kk372 :=
  signCone 1 (by decide)

private theorem cone520 : Cone kk2 41514544687079 kk354 kk372 :=
  splitCone (by decide) cone518 cone519

private theorem cone521 : Cone kk354 kk372 kk355 kk373 :=
  signCone 1 (by decide)

private theorem cone522 : Cone kk2 41514544687079 kk355 kk373 :=
  splitCone (by decide) cone520 cone521

private theorem cone523 : Cone kk355 kk373 kk356 kk374 :=
  signCone 1 (by decide)

private theorem cone524 : Cone kk2 41514544687079 kk356 kk374 :=
  splitCone (by decide) cone522 cone523

private theorem cone525 : Cone kk356 kk374 kk357 kk375 :=
  signCone 1 (by decide)

private theorem cone526 : Cone kk2 41514544687079 kk357 kk375 :=
  splitCone (by decide) cone524 cone525

private theorem cone527 : Cone kk357 kk375 kk358 kk376 :=
  signCone 1 (by decide)

private theorem cone528 : Cone kk2 41514544687079 kk358 kk376 :=
  splitCone (by decide) cone526 cone527

private theorem cone529 : Cone kk358 kk376 kk359 kk377 :=
  signCone 1 (by decide)

private theorem cone530 : Cone kk2 41514544687079 kk359 kk377 :=
  splitCone (by decide) cone528 cone529

private theorem cone531 : Cone kk359 kk377 kk378 kk379 :=
  signCone 1 (by decide)

private theorem cone532 : Cone kk2 41514544687079 kk378 kk379 :=
  splitCone (by decide) cone530 cone531

private theorem cone533 : Cone kk378 kk379 kk380 kk381 :=
  signCone 1 (by decide)

private theorem cone534 : Cone kk2 41514544687079 kk380 kk381 :=
  splitCone (by decide) cone532 cone533

private theorem cone535 : Cone kk380 kk381 kk382 kk383 :=
  signCone 1 (by decide)

private theorem cone536 : Cone kk2 41514544687079 kk382 kk383 :=
  splitCone (by decide) cone534 cone535

private theorem cone537 : Cone kk382 kk383 kk384 kk385 :=
  signCone 1 (by decide)

private theorem cone538 : Cone kk2 41514544687079 kk384 kk385 :=
  splitCone (by decide) cone536 cone537

private theorem cone539 : Cone kk384 kk385 kk386 75920918524678 :=
  signCone 1 (by decide)

private theorem cone540 : Cone kk2 41514544687079 kk386 75920918524678 :=
  splitCone (by decide) cone538 cone539

private theorem cone541 : Cone kk386 75920918524678 kk214 34406373837599 :=
  signCone 1 (by decide)

private theorem cone542 : Cone kk2 41514544687079 kk214 34406373837599 :=
  splitCone (by decide) cone540 cone541

private theorem cone543 : Cone 26010970177321 7108170849480 kk214 34406373837599 :=
  splitCone (by decide) cone153 cone542

private theorem cone544 : Cone kk214 34406373837599 99892470067790 27298202988119 :=
  signCone 1 (by decide)

private theorem cone545 : Cone 26010970177321 7108170849480 99892470067790 27298202988119 :=
  splitCone (by decide) cone543 cone544

private theorem cone546 : Cone 99892470067790 27298202988119 73881499890469 20190032138639 :=
  signCone 1 (by decide)

private theorem cone547 : Cone 26010970177321 7108170849480 73881499890469 20190032138639 :=
  splitCone (by decide) cone545 cone546

private theorem cone548 : Cone 73881499890469 20190032138639 47870529713148 13081861289159 :=
  signCone 1 (by decide)

private theorem cone549 : Cone 26010970177321 7108170849480 47870529713148 13081861289159 :=
  splitCone (by decide) cone547 cone548

private theorem cone550 : Cone 47870529713148 13081861289159 21859559535827 5973690439679 :=
  signCone 1 (by decide)

private theorem cone551 : Cone 26010970177321 7108170849480 21859559535827 5973690439679 :=
  splitCone (by decide) cone549 cone550

private theorem cone552 : Cone 4151410641494 1134480409801 21859559535827 5973690439679 :=
  splitCone (by decide) cone152 cone551

private theorem cone553 : Cone 21859559535827 5973690439679 17708148894333 4839210029878 :=
  signCone 1 (by decide)

private theorem cone554 : Cone 4151410641494 1134480409801 17708148894333 4839210029878 :=
  splitCone (by decide) cone552 cone553

private theorem cone555 : Cone 17708148894333 4839210029878 13556738252839 3704729620077 :=
  signCone 1 (by decide)

private theorem cone556 : Cone 4151410641494 1134480409801 13556738252839 3704729620077 :=
  splitCone (by decide) cone554 cone555

private theorem cone557 : Cone 13556738252839 3704729620077 9405327611345 2570249210276 :=
  signCone 1 (by decide)

private theorem cone558 : Cone 4151410641494 1134480409801 9405327611345 2570249210276 :=
  splitCone (by decide) cone556 cone557

private theorem cone559 : Cone 9405327611345 2570249210276 5253916969851 1435768800475 :=
  signCone 1 (by decide)

private theorem cone560 : Cone 4151410641494 1134480409801 5253916969851 1435768800475 :=
  splitCone (by decide) cone558 cone559

private theorem cone561 : Cone 5253916969851 1435768800475 1102506328357 301288390674 :=
  signCone 1 (by decide)

private theorem cone562 : Cone 4151410641494 1134480409801 1102506328357 301288390674 :=
  splitCone (by decide) cone560 cone561

private theorem cone563 : Cone 3048904313137 833192019127 1102506328357 301288390674 :=
  splitCone (by decide) cone151 cone562

private theorem cone564 : Cone 1946397984780 531903628453 1102506328357 301288390674 :=
  splitCone (by decide) cone150 cone563

private theorem cone565 : Cone 843891656423 230615237779 1102506328357 301288390674 :=
  splitCone (by decide) cone149 cone564

private theorem cone566 : Cone 1102506328357 301288390674 258614671934 70673152895 :=
  signCone 1 (by decide)

private theorem cone567 : Cone 843891656423 230615237779 258614671934 70673152895 :=
  splitCone (by decide) cone565 cone566

private theorem cone568 : Cone 585276984489 159942084884 258614671934 70673152895 :=
  splitCone (by decide) cone148 cone567

private theorem cone569 : Cone 326662312555 89268931989 258614671934 70673152895 :=
  splitCone (by decide) cone147 cone568

private theorem cone570 : Cone 68047640621 18595779094 258614671934 70673152895 :=
  splitCone (by decide) cone146 cone569

private theorem cone571 : Cone 258614671934 70673152895 190567031313 52077373801 :=
  signCone 1 (by decide)

private theorem cone572 : Cone 68047640621 18595779094 190567031313 52077373801 :=
  splitCone (by decide) cone570 cone571

private theorem cone573 : Cone 190567031313 52077373801 122519390692 33481594707 :=
  signCone 1 (by decide)

private theorem cone574 : Cone 68047640621 18595779094 122519390692 33481594707 :=
  splitCone (by decide) cone572 cone573

private theorem cone575 : Cone 122519390692 33481594707 54471750071 14885815613 :=
  signCone 1 (by decide)

private theorem cone576 : Cone 68047640621 18595779094 54471750071 14885815613 :=
  splitCone (by decide) cone574 cone575

private theorem cone577 : Cone 13575890550 3709963481 54471750071 14885815613 :=
  splitCone (by decide) cone145 cone576

private theorem cone578 : Cone 54471750071 14885815613 40895859521 11175852132 :=
  signCone 1 (by decide)

private theorem cone579 : Cone 13575890550 3709963481 40895859521 11175852132 :=
  splitCone (by decide) cone577 cone578

private theorem cone580 : Cone 40895859521 11175852132 27319968971 7465888651 :=
  signCone 1 (by decide)

private theorem cone581 : Cone 13575890550 3709963481 27319968971 7465888651 :=
  splitCone (by decide) cone579 cone580

private theorem cone582 : Cone 27319968971 7465888651 13744078421 3755925170 :=
  signCone 1 (by decide)

private theorem cone583 : Cone 13575890550 3709963481 13744078421 3755925170 :=
  splitCone (by decide) cone581 cone582

private theorem cone584 : Cone 13744078421 3755925170 168187871 45961689 :=
  signCone 1 (by decide)

private theorem cone585 : Cone 13575890550 3709963481 168187871 45961689 :=
  splitCone (by decide) cone583 cone584

private theorem cone586 : Cone 13407702679 3664001792 168187871 45961689 :=
  splitCone (by decide) cone144 cone585

private theorem cone587 : Cone 13239514808 3618040103 168187871 45961689 :=
  splitCone (by decide) cone143 cone586

private theorem cone588 : Cone 13071326937 3572078414 168187871 45961689 :=
  splitCone (by decide) cone142 cone587

private theorem cone589 : Cone 12903139066 3526116725 168187871 45961689 :=
  splitCone (by decide) cone141 cone588

private theorem cone590 : Cone 12734951195 3480155036 168187871 45961689 :=
  splitCone (by decide) cone140 cone589

private theorem cone591 : Cone 12566763324 3434193347 168187871 45961689 :=
  splitCone (by decide) cone139 cone590

private theorem cone592 : Cone 12398575453 3388231658 168187871 45961689 :=
  splitCone (by decide) cone138 cone591

private theorem cone593 : Cone 12230387582 3342269969 168187871 45961689 :=
  splitCone (by decide) cone137 cone592

private theorem cone594 : Cone 12062199711 3296308280 168187871 45961689 :=
  splitCone (by decide) cone136 cone593

private theorem cone595 : Cone 11894011840 3250346591 168187871 45961689 :=
  splitCone (by decide) cone135 cone594

private theorem cone596 : Cone 11725823969 3204384902 168187871 45961689 :=
  splitCone (by decide) cone134 cone595

private theorem cone597 : Cone 11557636098 3158423213 168187871 45961689 :=
  splitCone (by decide) cone133 cone596

private theorem cone598 : Cone 11389448227 3112461524 168187871 45961689 :=
  splitCone (by decide) cone132 cone597

private theorem cone599 : Cone 11221260356 3066499835 168187871 45961689 :=
  splitCone (by decide) cone131 cone598

private theorem cone600 : Cone 11053072485 3020538146 168187871 45961689 :=
  splitCone (by decide) cone130 cone599

private theorem cone601 : Cone 10884884614 2974576457 168187871 45961689 :=
  splitCone (by decide) cone129 cone600

private theorem cone602 : Cone 10716696743 2928614768 168187871 45961689 :=
  splitCone (by decide) cone128 cone601

private theorem cone603 : Cone 10548508872 2882653079 168187871 45961689 :=
  splitCone (by decide) cone127 cone602

private theorem cone604 : Cone 10380321001 2836691390 168187871 45961689 :=
  splitCone (by decide) cone126 cone603

private theorem cone605 : Cone 10212133130 2790729701 168187871 45961689 :=
  splitCone (by decide) cone125 cone604

private theorem cone606 : Cone 10043945259 2744768012 168187871 45961689 :=
  splitCone (by decide) cone124 cone605

private theorem cone607 : Cone 9875757388 2698806323 168187871 45961689 :=
  splitCone (by decide) cone123 cone606

private theorem cone608 : Cone 9707569517 2652844634 168187871 45961689 :=
  splitCone (by decide) cone122 cone607

private theorem cone609 : Cone 9539381646 2606882945 168187871 45961689 :=
  splitCone (by decide) cone121 cone608

private theorem cone610 : Cone 9371193775 2560921256 168187871 45961689 :=
  splitCone (by decide) cone120 cone609

private theorem cone611 : Cone 9203005904 2514959567 168187871 45961689 :=
  splitCone (by decide) cone119 cone610

private theorem cone612 : Cone 9034818033 2468997878 168187871 45961689 :=
  splitCone (by decide) cone118 cone611

private theorem cone613 : Cone 8866630162 2423036189 168187871 45961689 :=
  splitCone (by decide) cone117 cone612

private theorem cone614 : Cone 8698442291 2377074500 168187871 45961689 :=
  splitCone (by decide) cone116 cone613

private theorem cone615 : Cone 8530254420 2331112811 168187871 45961689 :=
  splitCone (by decide) cone115 cone614

private theorem cone616 : Cone 8362066549 2285151122 168187871 45961689 :=
  splitCone (by decide) cone114 cone615

private theorem cone617 : Cone 8193878678 2239189433 168187871 45961689 :=
  splitCone (by decide) cone113 cone616

private theorem cone618 : Cone 8025690807 2193227744 168187871 45961689 :=
  splitCone (by decide) cone112 cone617

private theorem cone619 : Cone 7857502936 2147266055 168187871 45961689 :=
  splitCone (by decide) cone111 cone618

private theorem cone620 : Cone 7689315065 2101304366 168187871 45961689 :=
  splitCone (by decide) cone110 cone619

private theorem cone621 : Cone 7521127194 2055342677 168187871 45961689 :=
  splitCone (by decide) cone109 cone620

private theorem cone622 : Cone 7352939323 2009380988 168187871 45961689 :=
  splitCone (by decide) cone108 cone621

private theorem cone623 : Cone 7184751452 1963419299 168187871 45961689 :=
  splitCone (by decide) cone107 cone622

private theorem cone624 : Cone 7016563581 1917457610 168187871 45961689 :=
  splitCone (by decide) cone106 cone623

private theorem cone625 : Cone 6848375710 1871495921 168187871 45961689 :=
  splitCone (by decide) cone105 cone624

private theorem cone626 : Cone 6680187839 1825534232 168187871 45961689 :=
  splitCone (by decide) cone104 cone625

private theorem cone627 : Cone 6511999968 1779572543 168187871 45961689 :=
  splitCone (by decide) cone103 cone626

private theorem cone628 : Cone 6343812097 1733610854 168187871 45961689 :=
  splitCone (by decide) cone102 cone627

private theorem cone629 : Cone 6175624226 1687649165 168187871 45961689 :=
  splitCone (by decide) cone101 cone628

private theorem cone630 : Cone 6007436355 1641687476 168187871 45961689 :=
  splitCone (by decide) cone100 cone629

private theorem cone631 : Cone 5839248484 1595725787 168187871 45961689 :=
  splitCone (by decide) cone099 cone630

private theorem cone632 : Cone 5671060613 1549764098 168187871 45961689 :=
  splitCone (by decide) cone098 cone631

private theorem cone633 : Cone 5502872742 1503802409 168187871 45961689 :=
  splitCone (by decide) cone097 cone632

private theorem cone634 : Cone 5334684871 1457840720 168187871 45961689 :=
  splitCone (by decide) cone096 cone633

private theorem cone635 : Cone 5166497000 1411879031 168187871 45961689 :=
  splitCone (by decide) cone095 cone634

private theorem cone636 : Cone 4998309129 1365917342 168187871 45961689 :=
  splitCone (by decide) cone094 cone635

private theorem cone637 : Cone 4830121258 1319955653 168187871 45961689 :=
  splitCone (by decide) cone093 cone636

private theorem cone638 : Cone 4661933387 1273993964 168187871 45961689 :=
  splitCone (by decide) cone092 cone637

private theorem cone639 : Cone 4493745516 1228032275 168187871 45961689 :=
  splitCone (by decide) cone091 cone638

private theorem cone640 : Cone 4325557645 1182070586 168187871 45961689 :=
  splitCone (by decide) cone090 cone639

private theorem cone641 : Cone 4157369774 1136108897 168187871 45961689 :=
  splitCone (by decide) cone089 cone640

private theorem cone642 : Cone 3989181903 1090147208 168187871 45961689 :=
  splitCone (by decide) cone088 cone641

private theorem cone643 : Cone 3820994032 1044185519 168187871 45961689 :=
  splitCone (by decide) cone087 cone642

private theorem cone644 : Cone 3652806161 998223830 168187871 45961689 :=
  splitCone (by decide) cone086 cone643

private theorem cone645 : Cone 3484618290 952262141 168187871 45961689 :=
  splitCone (by decide) cone085 cone644

private theorem cone646 : Cone 3316430419 906300452 168187871 45961689 :=
  splitCone (by decide) cone084 cone645

private theorem cone647 : Cone 3148242548 860338763 168187871 45961689 :=
  splitCone (by decide) cone083 cone646

private theorem cone648 : Cone 2980054677 814377074 168187871 45961689 :=
  splitCone (by decide) cone082 cone647

private theorem cone649 : Cone 2811866806 768415385 168187871 45961689 :=
  splitCone (by decide) cone081 cone648

private theorem cone650 : Cone 2643678935 722453696 168187871 45961689 :=
  splitCone (by decide) cone080 cone649

private theorem cone651 : Cone 2475491064 676492007 168187871 45961689 :=
  splitCone (by decide) cone079 cone650

private theorem cone652 : Cone 2307303193 630530318 168187871 45961689 :=
  splitCone (by decide) cone078 cone651

private theorem cone653 : Cone 2139115322 584568629 168187871 45961689 :=
  splitCone (by decide) cone077 cone652

private theorem cone654 : Cone 1970927451 538606940 168187871 45961689 :=
  splitCone (by decide) cone076 cone653

private theorem cone655 : Cone 1802739580 492645251 168187871 45961689 :=
  splitCone (by decide) cone075 cone654

private theorem cone656 : Cone 1634551709 446683562 168187871 45961689 :=
  splitCone (by decide) cone074 cone655

private theorem cone657 : Cone 1466363838 400721873 168187871 45961689 :=
  splitCone (by decide) cone073 cone656

private theorem cone658 : Cone 1298175967 354760184 168187871 45961689 :=
  splitCone (by decide) cone072 cone657

private theorem cone659 : Cone 1129988096 308798495 168187871 45961689 :=
  splitCone (by decide) cone071 cone658

private theorem cone660 : Cone 961800225 262836806 168187871 45961689 :=
  splitCone (by decide) cone070 cone659

private theorem cone661 : Cone 793612354 216875117 168187871 45961689 :=
  splitCone (by decide) cone069 cone660

private theorem cone662 : Cone 625424483 170913428 168187871 45961689 :=
  splitCone (by decide) cone068 cone661

private theorem cone663 : Cone 457236612 124951739 168187871 45961689 :=
  splitCone (by decide) cone067 cone662

private theorem cone664 : Cone 289048741 78990050 168187871 45961689 :=
  splitCone (by decide) cone066 cone663

private theorem cone665 : Cone 120860870 33028361 168187871 45961689 :=
  splitCone (by decide) cone065 cone664

private theorem cone666 : Cone 168187871 45961689 47327001 12933328 :=
  signCone 1 (by decide)

private theorem cone667 : Cone 120860870 33028361 47327001 12933328 :=
  splitCone (by decide) cone665 cone666

private theorem cone668 : Cone 73533869 20095033 47327001 12933328 :=
  splitCone (by decide) cone064 cone667

private theorem cone669 : Cone 26206868 7161705 47327001 12933328 :=
  splitCone (by decide) cone063 cone668

private theorem cone670 : Cone 47327001 12933328 21120133 5771623 :=
  signCone 1 (by decide)

private theorem cone671 : Cone 26206868 7161705 21120133 5771623 :=
  splitCone (by decide) cone669 cone670

private theorem cone672 : Cone 5086735 1390082 21120133 5771623 :=
  splitCone (by decide) cone062 cone671

private theorem cone673 : Cone 21120133 5771623 16033398 4381541 :=
  signCone 1 (by decide)

private theorem cone674 : Cone 5086735 1390082 16033398 4381541 :=
  splitCone (by decide) cone672 cone673

private theorem cone675 : Cone 16033398 4381541 10946663 2991459 :=
  signCone 1 (by decide)

private theorem cone676 : Cone 5086735 1390082 10946663 2991459 :=
  splitCone (by decide) cone674 cone675

private theorem cone677 : Cone 10946663 2991459 5859928 1601377 :=
  signCone 1 (by decide)

private theorem cone678 : Cone 5086735 1390082 5859928 1601377 :=
  splitCone (by decide) cone676 cone677

private theorem cone679 : Cone 5859928 1601377 773193 211295 :=
  signCone 1 (by decide)

private theorem cone680 : Cone 5086735 1390082 773193 211295 :=
  splitCone (by decide) cone678 cone679

private theorem cone681 : Cone 4313542 1178787 773193 211295 :=
  splitCone (by decide) cone061 cone680

private theorem cone682 : Cone 3540349 967492 773193 211295 :=
  splitCone (by decide) cone060 cone681

private theorem cone683 : Cone 2767156 756197 773193 211295 :=
  splitCone (by decide) cone059 cone682

private theorem cone684 : Cone 1993963 544902 773193 211295 :=
  splitCone (by decide) cone058 cone683

private theorem cone685 : Cone 1220770 333607 773193 211295 :=
  splitCone (by decide) cone057 cone684

private theorem cone686 : Cone 447577 122312 773193 211295 :=
  splitCone (by decide) cone056 cone685

private theorem cone687 : Cone 773193 211295 325616 88983 :=
  signCone 1 (by decide)

private theorem cone688 : Cone 447577 122312 325616 88983 :=
  splitCone (by decide) cone686 cone687

private theorem cone689 : Cone 121961 33329 325616 88983 :=
  splitCone (by decide) cone055 cone688

private theorem cone690 : Cone 325616 88983 203655 55654 :=
  signCone 1 (by decide)

private theorem cone691 : Cone 121961 33329 203655 55654 :=
  splitCone (by decide) cone689 cone690

private theorem cone692 : Cone 203655 55654 81694 22325 :=
  signCone 1 (by decide)

private theorem cone693 : Cone 121961 33329 81694 22325 :=
  splitCone (by decide) cone691 cone692

private theorem cone694 : Cone 40267 11004 81694 22325 :=
  splitCone (by decide) cone054 cone693

private theorem cone695 : Cone 81694 22325 41427 11321 :=
  signCone 1 (by decide)

private theorem cone696 : Cone 40267 11004 41427 11321 :=
  splitCone (by decide) cone694 cone695

private theorem cone697 : Cone 41427 11321 1160 317 :=
  signCone 1 (by decide)

private theorem cone698 : Cone 40267 11004 1160 317 :=
  splitCone (by decide) cone696 cone697

private theorem cone699 : Cone 39107 10687 1160 317 :=
  splitCone (by decide) cone053 cone698

private theorem cone700 : Cone 37947 10370 1160 317 :=
  splitCone (by decide) cone052 cone699

private theorem cone701 : Cone 36787 10053 1160 317 :=
  splitCone (by decide) cone051 cone700

private theorem cone702 : Cone 35627 9736 1160 317 :=
  splitCone (by decide) cone050 cone701

private theorem cone703 : Cone 34467 9419 1160 317 :=
  splitCone (by decide) cone049 cone702

private theorem cone704 : Cone 33307 9102 1160 317 :=
  splitCone (by decide) cone048 cone703

private theorem cone705 : Cone 32147 8785 1160 317 :=
  splitCone (by decide) cone047 cone704

private theorem cone706 : Cone 30987 8468 1160 317 :=
  splitCone (by decide) cone046 cone705

private theorem cone707 : Cone 29827 8151 1160 317 :=
  splitCone (by decide) cone045 cone706

private theorem cone708 : Cone 28667 7834 1160 317 :=
  splitCone (by decide) cone044 cone707

private theorem cone709 : Cone 27507 7517 1160 317 :=
  splitCone (by decide) cone043 cone708

private theorem cone710 : Cone 26347 7200 1160 317 :=
  splitCone (by decide) cone042 cone709

private theorem cone711 : Cone 25187 6883 1160 317 :=
  splitCone (by decide) cone041 cone710

private theorem cone712 : Cone 24027 6566 1160 317 :=
  splitCone (by decide) cone040 cone711

private theorem cone713 : Cone 22867 6249 1160 317 :=
  splitCone (by decide) cone039 cone712

private theorem cone714 : Cone 21707 5932 1160 317 :=
  splitCone (by decide) cone038 cone713

private theorem cone715 : Cone 20547 5615 1160 317 :=
  splitCone (by decide) cone037 cone714

private theorem cone716 : Cone 19387 5298 1160 317 :=
  splitCone (by decide) cone036 cone715

private theorem cone717 : Cone 18227 4981 1160 317 :=
  splitCone (by decide) cone035 cone716

private theorem cone718 : Cone 17067 4664 1160 317 :=
  splitCone (by decide) cone034 cone717

private theorem cone719 : Cone 15907 4347 1160 317 :=
  splitCone (by decide) cone033 cone718

private theorem cone720 : Cone 14747 4030 1160 317 :=
  splitCone (by decide) cone032 cone719

private theorem cone721 : Cone 13587 3713 1160 317 :=
  splitCone (by decide) cone031 cone720

private theorem cone722 : Cone 12427 3396 1160 317 :=
  splitCone (by decide) cone030 cone721

private theorem cone723 : Cone 11267 3079 1160 317 :=
  splitCone (by decide) cone029 cone722

private theorem cone724 : Cone 10107 2762 1160 317 :=
  splitCone (by decide) cone028 cone723

private theorem cone725 : Cone 8947 2445 1160 317 :=
  splitCone (by decide) cone027 cone724

private theorem cone726 : Cone 7787 2128 1160 317 :=
  splitCone (by decide) cone026 cone725

private theorem cone727 : Cone 6627 1811 1160 317 :=
  splitCone (by decide) cone025 cone726

private theorem cone728 : Cone 5467 1494 1160 317 :=
  splitCone (by decide) cone024 cone727

private theorem cone729 : Cone 4307 1177 1160 317 :=
  splitCone (by decide) cone023 cone728

private theorem cone730 : Cone 3147 860 1160 317 :=
  splitCone (by decide) cone022 cone729

private theorem cone731 : Cone 1987 543 1160 317 :=
  splitCone (by decide) cone021 cone730

private theorem cone732 : Cone 827 226 1160 317 :=
  splitCone (by decide) cone020 cone731

private theorem cone733 : Cone 1160 317 333 91 :=
  signCone 1 (by decide)

private theorem cone734 : Cone 827 226 333 91 :=
  splitCone (by decide) cone732 cone733

private theorem cone735 : Cone 494 135 333 91 :=
  splitCone (by decide) cone019 cone734

private theorem cone736 : Cone 161 44 333 91 :=
  splitCone (by decide) cone018 cone735

private theorem cone737 : Cone 333 91 172 47 :=
  signCone 1 (by decide)

private theorem cone738 : Cone 161 44 172 47 :=
  splitCone (by decide) cone736 cone737

private theorem cone739 : Cone 172 47 11 3 :=
  signCone 1 (by decide)

private theorem cone740 : Cone 161 44 11 3 :=
  splitCone (by decide) cone738 cone739

private theorem cone741 : Cone 150 41 11 3 :=
  splitCone (by decide) cone017 cone740

private theorem cone742 : Cone 139 38 11 3 :=
  splitCone (by decide) cone016 cone741

private theorem cone743 : Cone 128 35 11 3 :=
  splitCone (by decide) cone015 cone742

private theorem cone744 : Cone 117 32 11 3 :=
  splitCone (by decide) cone014 cone743

private theorem cone745 : Cone 106 29 11 3 :=
  splitCone (by decide) cone013 cone744

private theorem cone746 : Cone 95 26 11 3 :=
  splitCone (by decide) cone012 cone745

private theorem cone747 : Cone 84 23 11 3 :=
  splitCone (by decide) cone011 cone746

private theorem cone748 : Cone 73 20 11 3 :=
  splitCone (by decide) cone010 cone747

private theorem cone749 : Cone 62 17 11 3 :=
  splitCone (by decide) cone009 cone748

private theorem cone750 : Cone 51 14 11 3 :=
  splitCone (by decide) cone008 cone749

private theorem cone751 : Cone 40 11 11 3 :=
  splitCone (by decide) cone007 cone750

private theorem cone752 : Cone 29 8 11 3 :=
  splitCone (by decide) cone006 cone751

private theorem cone753 : Cone 18 5 11 3 :=
  splitCone (by decide) cone005 cone752

private theorem cone754 : Cone 7 2 11 3 :=
  splitCone (by decide) cone004 cone753

private theorem cone755 : Cone 11 3 4 1 :=
  signCone 1 (by decide)

private theorem cone756 : Cone 7 2 4 1 :=
  splitCone (by decide) cone754 cone755

private theorem cone757 : Cone 3 1 4 1 :=
  splitCone (by decide) cone003 cone756

private theorem cone758 : Cone 4 1 1 0 :=
  signCone 1 (by decide)

private theorem cone759 : Cone 3 1 1 0 :=
  splitCone (by decide) cone757 cone758

private theorem cone760 : Cone 2 1 1 0 :=
  splitCone (by decide) cone002 cone759

private theorem cone761 : Cone 1 1 1 0 :=
  splitCone (by decide) cone001 cone760

private theorem cone762 : Cone 0 1 1 0 :=
  splitCone (by decide) cone000 cone761

theorem boundedCoprime (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (hb : v ≤ 2*10^26)
    (hc : Nat.Coprime u v) : u^3+8*u+2 ≠ 49*v^3 := by
  simpa only [Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero] using
    cone762 v u hv hu (by simpa only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, Bound] using hb)
      (by simpa only [Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero] using hc)

end BoundedCube

theorem OMA.solution : OMA.R_oeis_a245621_R1.H1 := by
  intro u v hu _ hv hb hc
  exact BoundedCube.boundedCoprime u v (by omega) hv hb hc
