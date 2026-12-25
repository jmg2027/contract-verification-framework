/-
  Track1ExactCert3.lean — Exact 2√3 - 1 Certificate Partition #3
  (70 independent kernel `rfl` chunks, 242 TM2 stage evals; 0 axioms on Lean 4.16.0 & 4.33.1)
-/
import Track1ExactLowerBound
import Track1RandomLowerBound
import Track1RandomPareto

namespace Track1ExactCert3
open Track1RandomPareto
open Track1RandomLowerBound
open Track1ExactLowerBound

private def cert_0 : ExactCertTree :=
  (.sp 1 (.sp 0 (.lf 324 324 376 0 0 0 (-1318740) (95344) (-697960) (-705956)) (.sp 0 (.lf 320 320 384 0 0 0 (-1268117) (54660) (-537432) (-619181)) (.lf 317 180 0 57 470 0 (-959268) (66180) (-130334) (-772548)))) (.sp 0 (.lf 331 331 362 0 0 0 (-1511500) (125410) (-676937) (-663881)) (.sp 0 (.lf 336 223 0 63 402 0 (-1190063) (130334) (-130334) (-971266)) (.lf 309 219 0 112 384 0 (-1067045) (184320) (-184320) (-770781)))))
private theorem ok_0 : verifyExactTree ⟨153600,153600,1075200,153600,153600,153600,153600,153600⟩ cert_0 = true := rfl

private def cert_1 : ExactCertTree :=
  (.sp 3 (.sp 0 (.sp 0 (.lf 277 191 0 149 407 0 (-784319) (130334) (-130334) (-769664)) (.lf 255 184 0 186 399 0 (-743744) (130334) (-130334) (-662292))) (.sp 1 (.lf 224 156 0 221 423 0 (-532546) (120166) (-184320) (-516263)) (.lf 227 185 0 244 368 0 (-688689) (130334) (-130334) (-564434)))) (.sp 0 (.sp 3 (.sp 1 (.lf 282 178 0 126 438 0 (-719519) (64398) (-103730) (-705152)) (.lf 279 213 0 167 365 0 (-844711) (112404) (-40487) (-709059))) (.sp 1 (.sp 0 (.lf 306 185 0 85 448 0 (-824478) (64398) (-103730) (-777143)) (.lf 280 184 0 137 423 0 (-748786) (91002) (-130334) (-714466))) (.sp 2 (.lf 171 198 0 80 0 575 (-848258) (100847) (-100847) (-686596)) (.lf 277 218 0 176 353 0 (-858406) (105512) (-31054) (-746812))))) (.sp 3 (.sp 1 (.lf 236 168 0 208 412 0 (-609065) (77700) (-130334) (-527612)) (.lf 238 199 0 235 352 0 (-705003) (126193) (-66478) (-522408))) (.sp 1 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true)))))
private theorem ok_1 : verifyExactTree ⟨460800,153600,1075200,153600,153600,153600,153600,153600⟩ cert_1 = true := rfl

private def cert_2 : ExactCertTree :=
  (.sp 0 (.sp 0 (.sp 2 (.lf 309 309 406 0 0 0 (-1328986) (165658) (-563598) (-549350)) (.sp 0 (.lf 299 299 426 0 0 0 (-1190784) (130334) (-603089) (-467384)) (.lf 296 296 432 0 0 0 (-1010201) (130334) (-471875) (-437681)))) (.sp 2 (.sp 3 (.lf 300 300 424 0 0 0 (-925056) (130334) (-411702) (-511039)) (.sp 1 (.lf 304 304 416 0 0 0 (-938029) (91002) (-382104) (-514278)) (.lf 312 312 400 0 0 0 (-1054138) (162496) (-394276) (-568378)))) (.lf 291 291 442 0 0 0 (-901064) (230383) (-306893) (-396837)))) (.sp 2 (.sp 3 (.sp 0 (.lf 292 292 440 0 0 0 (-749860) (130334) (-242139) (-425017)) (.lf 282 282 460 0 0 0 (-619472) (205582) (-131882) (-363760))) (.sp 0 (.lf 316 190 138 0 380 0 (-730747) (154621) (-13765) (-561573)) (.lf 197 182 0 300 345 0 (-525275) (130334) (-25066) (-417506)))) (.sp 3 (.lf 273 273 478 0 0 0 (-562317) (206202) (-75597) (-285502)) (.sp 0 (.lf 286 286 452 0 0 0 (-683694) (222494) (-166190) (-365950)) (.lf 276 276 472 0 0 0 (-398693) (184320) (-63379) (-246735))))))
private theorem ok_2 : verifyExactTree ⟨307200,307200,1075200,153600,460800,153600,153600,153600⟩ cert_2 = true := rfl

private def cert_3 : ExactCertTree :=
  (.sp 3 (.sp 0 (.sp 2 (.lf 341 341 342 0 0 0 (-1354340) (0) (-536625) (-817715)) (.lf 329 329 366 0 0 0 (-1231733) (0) (-527885) (-703847))) (.sp 0 (.lf 147 330 0 547 0 0 (-1230904) (41358) (-497642) (-676145)) (.lf 132 322 0 570 0 0 (-1082846) (62024) (-476430) (-555710)))) (.sp 0 (.sp 2 (.lf 346 347 331 0 0 0 (-1528164) (1938) (-603040) (-825129)) (.lf 335 335 354 0 0 0 (-1353360) (44319) (-558380) (-686054))) (.sp 0 (.sp 2 (.lf 160 336 0 528 0 0 (-1319853) (41358) (-551081) (-704402)) (.sp 2 (.lf 335 335 354 0 0 0 (-1258874) (64398) (-448995) (-728325)) (.lf 328 328 368 0 0 0 (-1118777) (95344) (-446116) (-686429)))) (.sp 2 (.lf 144 328 0 552 0 0 (-1168378) (40651) (-478693) (-650454)) (.sp 1 (.lf 326 326 372 0 0 0 (-1029168) (25140) (-341105) (-628750)) (.tm2 0 1 0 0 false true))))))
private theorem ok_3 : verifyExactTree ⟨153600,153600,998400,76800,153600,153600,384000,76800⟩ cert_3 = true := rfl

private def cert_4 : ExactCertTree :=
  (.sp 0 (.sp 2 (.lf 353 353 318 0 0 0 (-1564508) (0) (-631821) (-932688)) (.lf 340 340 344 0 0 0 (-1622025) (130334) (-719998) (-821048))) (.sp 2 (.lf 352 353 319 0 0 0 (-1548814) (66775) (-599669) (-872543)) (.lf 339 339 346 0 0 0 (-1418844) (152185) (-514559) (-752426))))
private theorem ok_4 : verifyExactTree ⟨76800,76800,1152000,76800,153600,153600,384000,76800⟩ cert_4 = true := rfl

private def cert_5 : ExactCertTree :=
  (.sp 2 (.sp 3 (.lf 166 339 0 519 0 0 (-1424063) (105512) (-624177) (-767593)) (.sp 1 (.lf 174 343 0 507 0 0 (-1333809) (46046) (-556883) (-808107)) (.lf 103 230 0 691 0 0 (-1309012) (493921) (-815091) (0)))) (.sp 2 (.sp 3 (.lf 338 338 348 0 0 0 (-1269878) (149194) (-535663) (-786377)) (.sp 0 (.lf 345 344 335 0 0 0 (-1382531) (85802) (-468744) (-809841)) (.sp 1 (.lf 342 341 341 0 0 0 (-1279954) (75991) (-425304) (-791255)) (.lf 332 231 461 0 0 0 (-1261308) (597737) (-732188) (-4881))))) (.sp 3 (.lf 331 331 362 0 0 0 (-1277084) (117032) (-476750) (-718780)) (.sp 0 (.lf 337 337 350 0 0 0 (-1319408) (95208) (-438093) (-770710)) (.sp 1 (.lf 334 334 356 0 0 0 (-1251054) (97366) (-427465) (-725552)) (.lf 323 234 467 0 0 0 (-1187550) (549529) (-679714) (-35792)))))))
private theorem ok_5 : verifyExactTree ⟨192000,38400,1152000,76800,153600,153600,384000,76800⟩ cert_5 = true := rfl

private def cert_6 : ExactCertTree :=
  (.sp 3 (.sp 0 (.lf 210 221 0 32 0 561 (-1061420) (105964) (-97076) (-911028)) (.sp 3 (.lf 326 230 0 90 378 0 (-1042350) (85802) (-41270) (-883544)) (.sp 1 (.lf 334 224 0 69 397 0 (-1008753) (90347) (-53690) (-898799)) (.lf 329 243 0 96 356 0 (-1065893) (89991) (-41823) (-926716))))) (.sp 2 (.tm2 0 1 0 0 false true) (.sp 1 (.sp 0 (.sp 3 (.lf 336 336 352 0 0 0 (-1158847) (75946) (-361870) (-712573)) (.lf 357 0 0 0 667 0 (-866690) (705281) (-189639) (-2001))) (.lf 190 168 0 0 0 666 (-978354) (170739) (-46118) (-770081))) (.lf 361 0 0 0 663 0 (-871593) (816502) (-171365) (-20311)))))
private theorem ok_6 : verifyExactTree ⟨268800,38400,1152000,76800,153600,153600,384000,76800⟩ cert_6 = true := rfl

private def cert_7 : ExactCertTree :=
  (.sp 0 (.sp 1 (.sp 3 (.sp 0 (.lf 352 351 321 0 0 0 (-1447871) (0) (-531871) (-916000)) (.lf 350 349 325 0 0 0 (-1379532) (21312) (-468652) (-853528))) (.sp 0 (.lf 347 226 451 0 0 0 (-1358093) (584734) (-773359) (0)) (.tm2 1 0 0 0 false true))) (.sp 0 (.lf 348 225 451 0 0 0 (-1421582) (587587) (-833995) (0)) (.lf 115 227 0 682 0 0 (-1346241) (562086) (-819444) (-1462)))) (.sp 2 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true)))
private theorem ok_7 : verifyExactTree ⟨153600,153600,998400,76800,76800,76800,537600,76800⟩ cert_7 = true := rfl

private def cert_8 : ExactCertTree :=
  (.sp 0 (.sp 0 (.lf 351 224 449 0 0 0 (-1531584) (608706) (-922877) (0)) (.sp 2 (.lf 355 223 446 0 0 0 (-1514012) (706868) (-964909) (-1193)) (.lf 346 226 452 0 0 0 (-1454951) (610259) (-831369) (1154)))) (.sp 0 (.sp 1 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true)) (.tm2 0 1 0 0 false true)))
private theorem ok_8 : verifyExactTree ⟨153600,153600,1152000,76800,76800,76800,537600,76800⟩ cert_8 = true := rfl

private def cert_9 : ExactCertTree :=
  (.sp 0 (.sp 3 (.lf 342 342 340 0 0 0 (-1521152) (33182) (-585144) (-785828)) (.tm2 1 0 0 0 false true)) (.tm2 1 0 0 0 false true))
private theorem ok_9 : verifyExactTree ⟨76800,76800,998400,76800,230400,76800,537600,76800⟩ cert_9 = true := rfl

private def cert_10 : ExactCertTree :=
  (.sp 2 (.sp 0 (.tm2 1 1 0 0 false true) (.tm2 0 1 0 0 false true)) (.sp 3 (.sp 0 (.tm2 1 0 0 0 false true) (.tm2 0 1 0 0 false true)) (.tm2 1 0 0 0 false true)))
private theorem ok_10 : verifyExactTree ⟨230400,76800,998400,76800,230400,76800,537600,76800⟩ cert_10 = true := rfl

private def cert_11 : ExactCertTree :=
  (.sp 0 (.lf 335 230 459 0 0 0 (-1485609) (622346) (-889572) (-8183)) (.sp 2 (.sp 3 (.lf 336 229 459 0 0 0 (-1407683) (588779) (-795725) (649)) (.lf 340 228 456 0 0 0 (-1334662) (613528) (-738890) (5651))) (.tm2 1 0 0 0 false true)))
private theorem ok_11 : verifyExactTree ⟨76800,76800,1152000,76800,230400,76800,537600,76800⟩ cert_11 = true := rfl

private def cert_12 : ExactCertTree :=
  (.sp 2 (.sp 0 (.sp 3 (.lf 335 230 459 0 0 0 (-1272636) (583372) (-685832) (-8745)) (.tm2 1 0 0 0 false true)) (.sp 3 (.tm2 0 1 0 0 false true) (.tm2 1 0 0 0 false true))) (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)))
private theorem ok_12 : verifyExactTree ⟨192000,38400,1152000,76800,230400,76800,537600,76800⟩ cert_12 = true := rfl

private def cert_13 : ExactCertTree :=
  (.sp 1 (.sp 0 (.tm2 1 1 0 0 false true) (.tm2 0 1 0 0 false true)) (.sp 3 (.sp 1 (.tm2 1 2 0 0 false true) (.lf 365 0 0 0 659 0 (-935284) (805626) (-170491) (8644))) (.tm2 0 1 0 0 false true)))
private theorem ok_13 : verifyExactTree ⟨268800,38400,1152000,76800,230400,76800,537600,76800⟩ cert_13 = true := rfl

private def cert_14 : ExactCertTree :=
  (.sp 0 (.sp 2 (.sp 0 (.sp 1 (.lf 321 321 382 0 0 0 (-1383681) (91002) (-624093) (-639277)) (.lf 327 327 370 0 0 0 (-1485519) (117032) (-635965) (-656081))) (.sp 2 (.lf 325 325 374 0 0 0 (-1277730) (150549) (-522966) (-615584)) (.lf 319 319 386 0 0 0 (-1244461) (127216) (-497309) (-585407)))) (.sp 0 (.lf 157 334 0 533 0 0 (-1295239) (157716) (-306418) (-743392)) (.lf 144 328 0 552 0 0 (-1092831) (196447) (-195619) (-715501)))) (.sp 2 (.sp 1 (.sp 3 (.lf 311 311 402 0 0 0 (-973868) (64398) (-334947) (-531050)) (.sp 0 (.lf 319 319 386 0 0 0 (-1083150) (85040) (-366770) (-562014)) (.lf 316 316 392 0 0 0 (-924162) (139269) (-306699) (-538180)))) (.sp 0 (.sp 3 (.lf 320 320 384 0 0 0 (-1154733) (117032) (-423643) (-616568)) (.sp 2 (.tm2 1 0 0 0 false true) (.lf 323 323 378 0 0 0 (-1086271) (159498) (-404858) (-631026)))) (.sp 1 (.lf 319 319 386 0 0 0 (-1014648) (104017) (-337315) (-576113)) (.lf 352 100 0 0 572 0 (-898271) (422740) (-51670) (-492882))))) (.sp 1 (.lf 301 301 422 0 0 0 (-908519) (151990) (-289794) (-443458)) (.sp 2 (.sp 3 (.lf 308 308 408 0 0 0 (-988186) (130334) (-353633) (-533908)) (.lf 285 168 571 0 0 0 (-817385) (690665) (-124405) (-12339))) (.lf 279 186 559 0 0 0 (-730777) (579438) (-129357) (-12339))))))
private theorem ok_14 : verifyExactTree ⟨153600,153600,1075200,153600,460800,153600,384000,76800⟩ cert_14 = true := rfl

private def cert_15 : ExactCertTree :=
  (.sp 2 (.sp 1 (.tm2 1 0 0 0 false true) (.sp 2 (.lf 324 233 467 0 0 0 (-1460334) (541036) (-842516) (6562)) (.lf 317 236 471 0 0 0 (-1372265) (450638) (-820971) (-1747)))) (.sp 1 (.sp 3 (.sp 0 (.lf 171 341 0 512 0 0 (-1266115) (118384) (-333049) (-819275)) (.lf 317 317 390 0 0 0 (-1195989) (81696) (-535347) (-552979))) (.sp 2 (.lf 105 230 0 689 0 0 (-1052874) (584661) (-430429) (425)) (.lf 50 167 0 807 0 0 (-861371) (810089) (-101) (26216)))) (.sp 2 (.lf 42 141 0 841 0 0 (-994572) (1002576) (-26418) (26216)) (.lf 42 157 0 825 0 0 (-768075) (768075) (0) (0)))))
private theorem ok_15 : verifyExactTree ⟨38400,38400,1075200,153600,460800,153600,537600,76800⟩ cert_15 = true := rfl

private def cert_16 : ExactCertTree :=
  (.sp 2 (.sp 1 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.sp 2 (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 1 1 0 0 false true)) (.lf 40 172 0 812 0 0 (-771915) (739778) (447) (41965))))
private theorem ok_16 : verifyExactTree ⟨115200,38400,1075200,153600,460800,153600,537600,76800⟩ cert_16 = true := rfl

private def cert_17 : ExactCertTree :=
  (.sp 2 (.sp 1 (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.tm2 1 0 0 0 false true)) (.sp 1 (.sp 2 (.lf 303 240 481 0 0 0 (-885656) (394299) (-500965) (3820)) (.lf 283 176 565 0 0 0 (-697457) (621982) (-119114) (16273))) (.lf 31 166 0 827 0 0 (-796463) (825221) (-58060) (45272))))
private theorem ok_17 : verifyExactTree ⟨192000,38400,1075200,153600,460800,153600,537600,76800⟩ cert_17 = true := rfl

private def cert_18 : ExactCertTree :=
  (.sp 2 (.sp 1 (.tm2 1 0 0 0 false true) (.sp 2 (.tm2 1 0 0 0 false true) (.lf 308 239 477 0 0 0 (-869468) (410293) (-475408) (7040)))) (.tm2 1 0 0 0 false true))
private theorem ok_18 : verifyExactTree ⟨268800,38400,998400,76800,460800,153600,537600,76800⟩ cert_18 = true := rfl

private def cert_19 : ExactCertTree :=
  (.sp 2 (.sp 1 (.sp 2 (.tm2 1 0 0 0 false true) (.lf 339 0 0 0 685 0 (-850420) (632310) (-237810) (5176))) (.tm2 2 0 1 0 false true)) (.lf 284 173 567 0 0 0 (-753324) (672625) (-154936) (48432)))
private theorem ok_19 : verifyExactTree ⟨268800,38400,1152000,76800,460800,153600,537600,76800⟩ cert_19 = true := rfl

private def cert_20 : ExactCertTree :=
  (.sp 3 (.sp 0 (.sp 3 (.lf 161 161 0 0 0 702 (-849036) (54374) (-134123) (-660926)) (.tm2 0 1 0 0 false true)) (.tm2 0 1 0 0 false true)) (.sp 2 (.tm2 0 1 0 0 false true) (.sp 0 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true))))
private theorem ok_20 : verifyExactTree ⟨384000,76800,998400,76800,153600,153600,460800,153600⟩ cert_20 = true := rfl

private def cert_21 : ExactCertTree :=
  (.sp 0 (.sp 1 (.sp 0 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true)) (.sp 0 (.sp 2 (.lf 80 236 0 708 0 0 (-1120973) (509333) (-763256) (9203)) (.lf 354 0 0 0 670 0 (-778046) (737626) (-136434) (-12339))) (.tm2 0 0 0 1 false true))) (.tm2 0 0 0 1 false true))
private theorem ok_21 : verifyExactTree ⟨384000,76800,1152000,76800,153600,153600,384000,76800⟩ cert_21 = true := rfl

private def cert_22 : ExactCertTree :=
  (.sp 0 (.sp 3 (.tm2 0 1 0 1 false true) (.tm2 0 0 0 1 false true)) (.tm2 0 0 0 1 false true))
private theorem ok_22 : verifyExactTree ⟨384000,76800,1152000,76800,153600,153600,537600,76800⟩ cert_22 = true := rfl

private def cert_23 : ExactCertTree :=
  (.sp 1 (.sp 3 (.tm2 0 1 0 0 false true) (.tm2 0 0 0 1 false true)) (.sp 2 (.tm2 0 0 0 1 false true) (.sp 3 (.tm2 0 0 1 0 false true) (.tm2 0 0 1 0 false true))))
private theorem ok_23 : verifyExactTree ⟨537600,76800,1075200,153600,153600,153600,460800,153600⟩ cert_23 = true := rfl

private def cert_24 : ExactCertTree :=
  (.sp 0 (.sp 1 (.sp 3 (.sp 3 (.lf 304 304 416 0 0 0 (-748496) (108646) (-232724) (-487276)) (.lf 324 182 91 0 427 0 (-729056) (171561) (-17761) (-546409))) (.sp 3 (.sp 2 (.lf 90 0 0 0 0 934 (-675690) (534136) (-138282) (-1955)) (.lf 300 241 483 0 0 0 (-707584) (373726) (-351209) (7327))) (.tm2 0 0 0 1 false true))) (.sp 2 (.sp 3 (.lf 334 0 0 0 690 0 (-662279) (655191) (-109383) (-26418)) (.tm2 0 0 1 0 false true)) (.sp 3 (.lf 327 0 0 0 697 0 (-587085) (582585) (-32005) (-41516)) (.lf 333 0 0 0 691 0 (-730523) (573552) (-161525) (6716))))) (.sp 3 (.lf 308 0 0 0 716 0 (-494360) (537758) (-56293) (59390)) (.tm2 0 0 1 0 false true)))
private theorem ok_24 : verifyExactTree ⟨460800,153600,1075200,153600,384000,76800,460800,153600⟩ cert_24 = true := rfl

private def cert_25 : ExactCertTree :=
  (.sp 0 (.sp 1 (.sp 3 (.lf 292 292 440 0 0 0 (-630734) (131686) (-176193) (-375894)) (.lf 300 0 80 0 644 0 (-601704) (554002) (-60408) (23455))) (.sp 3 (.lf 277 192 555 0 0 0 (-621151) (596065) (-72788) (-43377)) (.lf 312 0 70 0 642 0 (-685797) (636973) (-64283) (28289)))) (.tm2 0 0 1 0 false true))
private theorem ok_25 : verifyExactTree ⟨460800,153600,1075200,153600,537600,76800,460800,153600⟩ cert_25 = true := rfl

private def cert_26 : ExactCertTree :=
  (.sp 1 (.sp 0 (.tm2 1 0 0 0 false true) (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true))) (.sp 1 (.sp 0 (.lf 256 256 512 0 0 0 (-1057673) (724076) (-983046) (646209)) (.tm2 0 1 0 0 false true)) (.sp 0 (.lf 256 256 512 0 0 0 (-1111911) (711373) (-1044046) (690915)) (.tm2 1 0 0 0 false true))))
private theorem ok_26 : verifyExactTree ⟨76800,76800,998400,76800,76800,76800,768000,153600⟩ cert_26 = true := rfl

private def cert_27 : ExactCertTree :=
  (.sp 3 (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.sp 1 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)))
private theorem ok_27 : verifyExactTree ⟨38400,38400,998400,76800,230400,76800,768000,153600⟩ cert_27 = true := rfl

private def cert_28 : ExactCertTree :=
  (.sp 3 (.sp 1 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.sp 1 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)))
private theorem ok_28 : verifyExactTree ⟨115200,38400,998400,76800,230400,76800,768000,153600⟩ cert_28 = true := rfl

private def cert_29 : ExactCertTree :=
  (.sp 3 (.sp 0 (.sp 2 (.lf 256 256 512 0 0 0 (-958761) (928800) (-958761) (928800)) (.tm2 1 0 0 0 false true)) (.sp 2 (.lf 256 256 512 0 0 0 (-923424) (833615) (-914304) (857532)) (.tm2 0 1 0 0 false true))) (.tm2 0 0 0 1 false true))
private theorem ok_29 : verifyExactTree ⟨76800,76800,998400,76800,153600,153600,1075200,153600⟩ cert_29 = true := rfl

private def cert_30 : ExactCertTree :=
  (.sp 3 (.tm2 0 1 0 0 false true) (.sp 2 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true)))
private theorem ok_30 : verifyExactTree ⟨230400,76800,998400,76800,76800,76800,768000,153600⟩ cert_30 = true := rfl

private def cert_31 : ExactCertTree :=
  (.sp 0 (.sp 3 (.tm2 1 0 0 0 false true) (.sp 1 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true))) (.sp 2 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true)))
private theorem ok_31 : verifyExactTree ⟨230400,76800,998400,76800,230400,76800,768000,153600⟩ cert_31 = true := rfl

private def cert_32 : ExactCertTree :=
  (.sp 2 (.tm2 0 0 0 1 false true) (.sp 1 (.sp 0 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.tm2 0 0 0 1 false true)))
private theorem ok_32 : verifyExactTree ⟨230400,76800,998400,76800,153600,153600,998400,76800⟩ cert_32 = true := rfl

private def cert_33 : ExactCertTree :=
  (.sp 2 (.tm2 1 0 0 0 false true) (.sp 3 (.tm2 0 1 0 0 false true) (.tm2 1 0 0 0 false true)))
private theorem ok_33 : verifyExactTree ⟨230400,76800,998400,76800,153600,153600,1152000,76800⟩ cert_33 = true := rfl

private def cert_34 : ExactCertTree :=
  (.sp 0 (.sp 0 (.lf 256 256 512 0 0 0 (-1182609) (812342) (-1106352) (671770)) (.sp 2 (.lf 0 256 0 768 0 0 (-1145818) (717489) (-1047561) (671653)) (.sp 3 (.tm2 1 0 0 0 false true) (.lf 256 256 512 0 0 0 (-1008000) (806400) (-1008000) (806400))))) (.sp 1 (.sp 3 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true)) (.sp 3 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true))))
private theorem ok_34 : verifyExactTree ⟨153600,153600,1152000,76800,76800,76800,768000,153600⟩ cert_34 = true := rfl

private def cert_35 : ExactCertTree :=
  (.sp 3 (.sp 1 (.tm2 0 1 0 0 false true) (.lf 256 256 512 0 0 0 (-1003900) (957581) (-979726) (884268))) (.lf 256 256 512 0 0 0 (-1007435) (1070400) (-1007435) (1070400)))
private theorem ok_35 : verifyExactTree ⟨153600,153600,1152000,76800,76800,76800,1075200,153600⟩ cert_35 = true := rfl

private def cert_36 : ExactCertTree :=
  (.sp 0 (.sp 3 (.tm2 1 0 0 0 false true) (.lf 256 256 512 0 0 0 (-1148713) (746704) (-997225) (647559))) (.sp 1 (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.sp 3 (.tm2 1 0 0 0 false true) (.lf 256 256 512 0 0 0 (-1045547) (778974) (-944418) (644268)))))
private theorem ok_36 : verifyExactTree ⟨76800,76800,1152000,76800,230400,76800,768000,153600⟩ cert_36 = true := rfl

private def cert_37 : ExactCertTree :=
  (.sp 0 (.sp 2 (.sp 1 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.tm2 1 0 0 0 false true)) (.sp 3 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true)))
private theorem ok_37 : verifyExactTree ⟨230400,76800,1152000,76800,230400,76800,691200,76800⟩ cert_37 = true := rfl

private def cert_38 : ExactCertTree :=
  (.sp 1 (.tm2 0 0 0 1 false true) (.tm2 0 0 1 0 false true))
private theorem ok_38 : verifyExactTree ⟨230400,76800,1152000,76800,230400,76800,844800,76800⟩ cert_38 = true := rfl

private def cert_39 : ExactCertTree :=
  (.sp 3 (.sp 0 (.tm2 1 0 0 0 false true) (.tm2 0 0 1 0 false true)) (.sp 0 (.lf 256 256 512 0 0 0 (-1064229) (931200) (-1064229) (931200)) (.tm2 1 0 0 0 false true)))
private theorem ok_39 : verifyExactTree ⟨153600,153600,1152000,76800,230400,76800,1075200,153600⟩ cert_39 = true := rfl

private def cert_40 : ExactCertTree :=
  (.sp 0 (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)))
private theorem ok_40 : verifyExactTree ⟨76800,76800,998400,76800,345600,38400,768000,153600⟩ cert_40 = true := rfl

private def cert_41 : ExactCertTree :=
  (.sp 3 (.sp 0 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.sp 0 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)))
private theorem ok_41 : verifyExactTree ⟨76800,76800,1152000,76800,345600,38400,768000,153600⟩ cert_41 = true := rfl

private def cert_42 : ExactCertTree :=
  (.sp 1 (.sp 2 (.sp 1 (.sp 0 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.tm2 1 0 0 0 false true)) (.sp 1 (.sp 3 (.tm2 1 0 0 0 false true) (.lf 0 0 0 0 0 1024 (-775959) (828389) (-775959) (828389))) (.tm2 1 0 0 0 false true))) (.sp 3 (.lf 0 256 0 768 0 0 (-837297) (890624) (-758832) (803761)) (.lf 256 256 512 0 0 0 (-1069128) (881583) (-983862) (830486))))
private theorem ok_42 : verifyExactTree ⟨76800,76800,1075200,153600,345600,38400,1075200,153600⟩ cert_42 = true := rfl

private def cert_43 : ExactCertTree :=
  (.sp 0 (.sp 3 (.tm2 1 0 0 0 false true) (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true))) (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)))
private theorem ok_43 : verifyExactTree ⟨38400,38400,998400,76800,422400,38400,768000,153600⟩ cert_43 = true := rfl

private def cert_44 : ExactCertTree :=
  (.sp 1 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true))
private theorem ok_44 : verifyExactTree ⟨115200,38400,998400,76800,422400,38400,768000,153600⟩ cert_44 = true := rfl

private def cert_45 : ExactCertTree :=
  (.sp 2 (.sp 3 (.tm2 0 0 0 1 false true) (.lf 0 0 0 0 0 1024 (-743016) (851496) (-697007) (836776))) (.sp 1 (.sp 0 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true)) (.tm2 0 1 0 0 false true)))
private theorem ok_45 : verifyExactTree ⟨76800,76800,998400,76800,422400,38400,1075200,153600⟩ cert_45 = true := rfl

private def cert_46 : ExactCertTree :=
  (.sp 3 (.sp 3 (.sp 0 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.sp 1 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true))) (.sp 1 (.tm2 0 1 0 0 false true) (.lf 0 256 0 768 0 0 (-793533) (973356) (-742679) (846030))))
private theorem ok_46 : verifyExactTree ⟨76800,76800,1152000,76800,422400,38400,921600,307200⟩ cert_46 = true := rfl

private def cert_47 : ExactCertTree :=
  (.sp 3 (.sp 0 (.tm2 1 0 0 0 false true) (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true))) (.tm2 1 0 0 0 false true))
private theorem ok_47 : verifyExactTree ⟨230400,76800,998400,76800,384000,76800,768000,153600⟩ cert_47 = true := rfl

private def cert_48 : ExactCertTree :=
  (.sp 0 (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 0 1 0 0 false true)) (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)))
private theorem ok_48 : verifyExactTree ⟨230400,76800,1152000,76800,384000,76800,768000,153600⟩ cert_48 = true := rfl

private def cert_49 : ExactCertTree :=
  (.sp 1 (.sp 3 (.sp 2 (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.tm2 0 1 0 0 false true)) (.sp 2 (.sp 3 (.tm2 1 0 0 0 false true) .sym) .sym)) (.sp 3 (.tm2 0 0 0 1 false true) .sym))
private theorem ok_49 : verifyExactTree ⟨230400,76800,1075200,153600,384000,76800,1075200,153600⟩ cert_49 = true := rfl

private def cert_50 : ExactCertTree :=
  (.sp 1 (.sp 3 (.sp 0 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 0 1 0 0 false true))) (.sp 1 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)))
private theorem ok_50 : verifyExactTree ⟨76800,76800,1075200,153600,480000,19200,768000,153600⟩ cert_50 = true := rfl

private def cert_51 : ExactCertTree :=
  (.sp 3 (.sp 2 (.sp 0 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.sp 0 (.tm2 1 1 0 0 false true) (.tm2 1 0 0 0 false true))) (.tm2 0 1 0 0 false true))
private theorem ok_51 : verifyExactTree ⟨76800,76800,998400,76800,518400,19200,768000,153600⟩ cert_51 = true := rfl

private def cert_52 : ExactCertTree :=
  (.sp 1 (.tm2 0 1 0 0 false true) (.lf 0 143 0 881 0 0 (-883922) (1033270) (-10668) (216956)))
private theorem ok_52 : verifyExactTree ⟨76800,76800,1152000,76800,518400,19200,768000,153600⟩ cert_52 = true := rfl

private def cert_53 : ExactCertTree :=
  (.sp 1 (.sp 3 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true)) (.tm2 0 1 0 0 false true))
private theorem ok_53 : verifyExactTree ⟨76800,76800,1075200,153600,499200,38400,1075200,153600⟩ cert_53 = true := rfl

private def cert_54 : ExactCertTree :=
  (.sp 3 (.sp 1 (.sp 1 (.sp 0 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true)) (.tm2 0 1 0 0 false true)) (.tm2 0 1 0 0 false true)) (.sp 1 (.tm2 0 0 0 1 false true) .sym))
private theorem ok_54 : verifyExactTree ⟨76800,76800,1075200,153600,556800,19200,921600,307200⟩ cert_54 = true := rfl

private def cert_55 : ExactCertTree :=
  (.sp 3 (.sp 1 (.tm2 0 1 0 0 false true) (.lf 0 162 0 862 0 0 (-717907) (954313) (16383) (220213))) (.sp 3 (.tm2 0 1 0 0 false true) .sym))
private theorem ok_55 : verifyExactTree ⟨76800,76800,1075200,153600,595200,19200,921600,307200⟩ cert_55 = true := rfl

private def cert_56 : ExactCertTree :=
  (.sp 3 (.sp 1 (.sp 2 (.sp 3 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true)) (.tm2 0 1 0 0 false true)) (.sp 2 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true))) (.sp 2 (.sp 3 (.tm2 0 0 0 1 false true) .sym) .sym))
private theorem ok_56 : verifyExactTree ⟨230400,76800,1075200,153600,537600,76800,921600,307200⟩ cert_56 = true := rfl

private def cert_57 : ExactCertTree :=
  (.sp 0 (.sp 0 (.sp 3 (.sp 2 (.tm2 0 1 0 0 false true) (.tm2 0 0 0 1 false true)) (.tm2 0 0 0 1 false true)) (.tm2 0 0 0 1 false true)) (.sp 1 (.tm2 0 0 0 1 false true) (.tm2 0 0 0 1 false true)))
private theorem ok_57 : verifyExactTree ⟨460800,153600,1075200,153600,153600,153600,691200,76800⟩ cert_57 = true := rfl

private def cert_58 : ExactCertTree :=
  (.sp 0 (.sp 3 (.tm2 0 0 0 1 false true) (.tm2 0 0 0 1 false true)) (.sp 3 (.tm2 0 0 0 1 false true) (.sp 1 (.tm2 0 0 0 1 false true) (.tm2 0 0 1 0 false true))))
private theorem ok_58 : verifyExactTree ⟨460800,153600,1075200,153600,76800,76800,844800,76800⟩ cert_58 = true := rfl

private def cert_59 : ExactCertTree :=
  (.sp 0 (.sp 1 (.tm2 0 0 0 1 false true) (.tm2 0 0 1 0 false true)) (.sp 1 (.sp 3 (.tm2 0 0 1 0 false true) (.tm2 0 0 1 0 false true)) (.tm2 0 0 1 0 false true)))
private theorem ok_59 : verifyExactTree ⟨460800,153600,1075200,153600,230400,76800,844800,76800⟩ cert_59 = true := rfl

private def cert_60 : ExactCertTree :=
  (.sp 3 (.sp 0 (.tm2 1 0 0 0 false true) (.tm2 0 0 1 0 false true)) (.sp 0 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)))
private theorem ok_60 : verifyExactTree ⟨460800,153600,960000,38400,76800,76800,998400,76800⟩ cert_60 = true := rfl

private def cert_61 : ExactCertTree :=
  (.sp 3 (.sp 0 (.tm2 0 1 0 0 false true) (.tm2 0 0 1 0 false true)) (.sp 2 (.sp 3 (.tm2 0 0 1 0 false true) (.tm2 1 0 0 0 false true)) (.sp 0 (.tm2 1 0 0 0 false true) .sym)))
private theorem ok_61 : verifyExactTree ⟨460800,153600,1036800,38400,76800,76800,998400,76800⟩ cert_61 = true := rfl

private def cert_62 : ExactCertTree :=
  (.sp 0 (.sp 1 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.sp 3 (.sp 2 (.tm2 1 0 0 0 false true) .sym) .sym))
private theorem ok_62 : verifyExactTree ⟨460800,153600,998400,76800,76800,76800,1152000,76800⟩ cert_62 = true := rfl

private def cert_63 : ExactCertTree :=
  (.sp 3 (.sp 0 (.tm2 0 0 0 1 false true) (.sp 2 (.tm2 0 0 1 0 false true) .sym)) (.sp 0 (.lf 256 256 512 0 0 0 (-760059) (1044990) (-812035) (1112531)) .sym))
private theorem ok_63 : verifyExactTree ⟨460800,153600,1152000,76800,76800,76800,1075200,153600⟩ cert_63 = true := rfl

private def cert_64 : ExactCertTree :=
  (.sp 3 (.sp 1 (.sp 0 (.sp 3 (.tm2 0 0 1 0 false true) (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true))) (.sp 3 (.tm2 0 0 1 0 false true) .sym)) (.sp 0 (.tm2 0 0 1 0 false true) .sym)) (.sp 1 (.sp 3 (.sp 0 (.sp 1 (.tm2 1 0 0 0 false true) .sym) .sym) .sym) .sym))
private theorem ok_64 : verifyExactTree ⟨460800,153600,1075200,153600,230400,76800,1075200,153600⟩ cert_64 = true := rfl

private def cert_65 : ExactCertTree :=
  (.sp 3 (.sp 1 (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.tm2 0 0 0 1 false true)) (.sp 1 (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.tm2 0 1 0 0 false true)))
private theorem ok_65 : verifyExactTree ⟨384000,76800,998400,76800,384000,76800,768000,153600⟩ cert_65 = true := rfl

private def cert_66 : ExactCertTree :=
  (.sp 3 (.tm2 0 0 1 0 false true) (.tm2 0 0 1 0 false true))
private theorem ok_66 : verifyExactTree ⟨384000,76800,1152000,76800,384000,76800,768000,153600⟩ cert_66 = true := rfl

private def cert_67 : ExactCertTree :=
  (.sp 3 (.tm2 0 0 1 0 false true) (.sp 2 (.tm2 0 0 1 0 false true) .sym))
private theorem ok_67 : verifyExactTree ⟨537600,76800,1075200,153600,384000,76800,768000,153600⟩ cert_67 = true := rfl

private def cert_68 : ExactCertTree :=
  (.sp 0 (.sp 2 (.sp 1 (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 0 1 0 0 false true)) (.tm2 0 0 0 1 false true)) (.tm2 0 0 0 1 false true)) (.sp 3 (.tm2 0 0 1 0 false true) .sym))
private theorem ok_68 : verifyExactTree ⟨460800,153600,1075200,153600,537600,76800,768000,153600⟩ cert_68 = true := rfl

private def cert_69 : ExactCertTree :=
  (.sp 2 (.sp 3 (.sp 1 (.sp 0 (.tm2 1 0 0 0 false true) .sym) .sym) .sym) .sym)
private theorem ok_69 : verifyExactTree ⟨460800,153600,1075200,153600,460800,153600,1075200,153600⟩ cert_69 = true := rfl

theorem cover_part3 (d : JointDist) (hv : jdValid d)
    (hbv : (⟨307200,307200,1075200,153600,307200,307200,614400,614400⟩ : Box4).valid) (hin : (⟨307200,307200,1075200,153600,307200,307200,614400,614400⟩ : Box4).inBox d)
    (hs01 : jdS0 d ≤ jdS1 d) (hsum : jdS0 d + jdS1 d ≤ 2 * d.D) :
    HasCycleGe2Sqrt3Sub1 d := by
  obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hbv hin 307200 rfl rfl
  cases hcov with
  | inl hinl =>
    obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 153600 rfl rfl
    cases hcov with
    | inl hinl =>
      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 153600 rfl rfl
      cases hcov with
      | inl hinl =>
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 153600 rfl rfl
        cases hcov with
        | inl hinl =>
          exact verifyExactTree_sound cert_0 _ d hv hvl hinl hs01 hsum ok_0
        | inr hinr =>
          exact verifyExactTree_sound cert_1 _ d hv hvr hinr hs01 hsum ok_1
      | inr hinr =>
        exact verifyExactTree_sound cert_2 _ d hv hvr hinr hs01 hsum ok_2
    | inr hinr =>
      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 153600 rfl rfl
      cases hcov with
      | inl hinl =>
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 153600 rfl rfl
        cases hcov with
        | inl hinl =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 76800 rfl rfl
          cases hcov with
          | inl hinl =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 76800 rfl rfl
            cases hcov with
            | inl hinl =>
              exact verifyExactTree_sound cert_3 _ d hv hvl hinl hs01 hsum ok_3
            | inr hinr =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 76800 rfl rfl
              cases hcov with
              | inl hinl =>
                exact verifyExactTree_sound cert_4 _ d hv hvl hinl hs01 hsum ok_4
              | inr hinr =>
                obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 38400 rfl rfl
                cases hcov with
                | inl hinl =>
                  exact verifyExactTree_sound cert_5 _ d hv hvl hinl hs01 hsum ok_5
                | inr hinr =>
                  exact verifyExactTree_sound cert_6 _ d hv hvr hinr hs01 hsum ok_6
          | inr hinr =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 76800 rfl rfl
            cases hcov with
            | inl hinl =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 76800 rfl rfl
              cases hcov with
              | inl hinl =>
                exact verifyExactTree_sound cert_7 _ d hv hvl hinl hs01 hsum ok_7
              | inr hinr =>
                exact verifyExactTree_sound cert_8 _ d hv hvr hinr hs01 hsum ok_8
            | inr hinr =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvr hinr 76800 rfl rfl
              cases hcov with
              | inl hinl =>
                obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 76800 rfl rfl
                cases hcov with
                | inl hinl =>
                  exact verifyExactTree_sound cert_9 _ d hv hvl hinl hs01 hsum ok_9
                | inr hinr =>
                  exact verifyExactTree_sound cert_10 _ d hv hvr hinr hs01 hsum ok_10
              | inr hinr =>
                obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 76800 rfl rfl
                cases hcov with
                | inl hinl =>
                  exact verifyExactTree_sound cert_11 _ d hv hvl hinl hs01 hsum ok_11
                | inr hinr =>
                  obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 38400 rfl rfl
                  cases hcov with
                  | inl hinl =>
                    exact verifyExactTree_sound cert_12 _ d hv hvl hinl hs01 hsum ok_12
                  | inr hinr =>
                    exact verifyExactTree_sound cert_13 _ d hv hvr hinr hs01 hsum ok_13
        | inr hinr =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 76800 rfl rfl
          cases hcov with
          | inl hinl =>
            exact verifyExactTree_sound cert_14 _ d hv hvl hinl hs01 hsum ok_14
          | inr hinr =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 76800 rfl rfl
            cases hcov with
            | inl hinl =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 38400 rfl rfl
              cases hcov with
              | inl hinl =>
                exact verifyExactTree_sound cert_15 _ d hv hvl hinl hs01 hsum ok_15
              | inr hinr =>
                exact verifyExactTree_sound cert_16 _ d hv hvr hinr hs01 hsum ok_16
            | inr hinr =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 38400 rfl rfl
              cases hcov with
              | inl hinl =>
                exact verifyExactTree_sound cert_17 _ d hv hvl hinl hs01 hsum ok_17
              | inr hinr =>
                obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvr hinr 76800 rfl rfl
                cases hcov with
                | inl hinl =>
                  exact verifyExactTree_sound cert_18 _ d hv hvl hinl hs01 hsum ok_18
                | inr hinr =>
                  exact verifyExactTree_sound cert_19 _ d hv hvr hinr hs01 hsum ok_19
      | inr hinr =>
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 153600 rfl rfl
        cases hcov with
        | inl hinl =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 76800 rfl rfl
          cases hcov with
          | inl hinl =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 76800 rfl rfl
            cases hcov with
            | inl hinl =>
              exact verifyExactTree_sound cert_20 _ d hv hvl hinl hs01 hsum ok_20
            | inr hinr =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 76800 rfl rfl
              cases hcov with
              | inl hinl =>
                exact verifyExactTree_sound cert_21 _ d hv hvl hinl hs01 hsum ok_21
              | inr hinr =>
                exact verifyExactTree_sound cert_22 _ d hv hvr hinr hs01 hsum ok_22
          | inr hinr =>
            exact verifyExactTree_sound cert_23 _ d hv hvr hinr hs01 hsum ok_23
        | inr hinr =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 76800 rfl rfl
          cases hcov with
          | inl hinl =>
            exact verifyExactTree_sound cert_24 _ d hv hvl hinl hs01 hsum ok_24
          | inr hinr =>
            exact verifyExactTree_sound cert_25 _ d hv hvr hinr hs01 hsum ok_25
  | inr hinr =>
    obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 153600 rfl rfl
    cases hcov with
    | inl hinl =>
      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 153600 rfl rfl
      cases hcov with
      | inl hinl =>
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 76800 rfl rfl
        cases hcov with
        | inl hinl =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 76800 rfl rfl
          cases hcov with
          | inl hinl =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 153600 rfl rfl
            cases hcov with
            | inl hinl =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 76800 rfl rfl
              cases hcov with
              | inl hinl =>
                exact verifyExactTree_sound cert_26 _ d hv hvl hinl hs01 hsum ok_26
              | inr hinr =>
                obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 38400 rfl rfl
                cases hcov with
                | inl hinl =>
                  exact verifyExactTree_sound cert_27 _ d hv hvl hinl hs01 hsum ok_27
                | inr hinr =>
                  exact verifyExactTree_sound cert_28 _ d hv hvr hinr hs01 hsum ok_28
            | inr hinr =>
              exact verifyExactTree_sound cert_29 _ d hv hvr hinr hs01 hsum ok_29
          | inr hinr =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 153600 rfl rfl
            cases hcov with
            | inl hinl =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 76800 rfl rfl
              cases hcov with
              | inl hinl =>
                exact verifyExactTree_sound cert_30 _ d hv hvl hinl hs01 hsum ok_30
              | inr hinr =>
                exact verifyExactTree_sound cert_31 _ d hv hvr hinr hs01 hsum ok_31
            | inr hinr =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 76800 rfl rfl
              cases hcov with
              | inl hinl =>
                exact verifyExactTree_sound cert_32 _ d hv hvl hinl hs01 hsum ok_32
              | inr hinr =>
                exact verifyExactTree_sound cert_33 _ d hv hvr hinr hs01 hsum ok_33
        | inr hinr =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 76800 rfl rfl
          cases hcov with
          | inl hinl =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 153600 rfl rfl
            cases hcov with
            | inl hinl =>
              exact verifyExactTree_sound cert_34 _ d hv hvl hinl hs01 hsum ok_34
            | inr hinr =>
              exact verifyExactTree_sound cert_35 _ d hv hvr hinr hs01 hsum ok_35
          | inr hinr =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 153600 rfl rfl
            cases hcov with
            | inl hinl =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 76800 rfl rfl
              cases hcov with
              | inl hinl =>
                exact verifyExactTree_sound cert_36 _ d hv hvl hinl hs01 hsum ok_36
              | inr hinr =>
                obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 76800 rfl rfl
                cases hcov with
                | inl hinl =>
                  exact verifyExactTree_sound cert_37 _ d hv hvl hinl hs01 hsum ok_37
                | inr hinr =>
                  exact verifyExactTree_sound cert_38 _ d hv hvr hinr hs01 hsum ok_38
            | inr hinr =>
              exact verifyExactTree_sound cert_39 _ d hv hvr hinr hs01 hsum ok_39
      | inr hinr =>
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 76800 rfl rfl
        cases hcov with
        | inl hinl =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 76800 rfl rfl
          cases hcov with
          | inl hinl =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 38400 rfl rfl
            cases hcov with
            | inl hinl =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 153600 rfl rfl
              cases hcov with
              | inl hinl =>
                obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 76800 rfl rfl
                cases hcov with
                | inl hinl =>
                  exact verifyExactTree_sound cert_40 _ d hv hvl hinl hs01 hsum ok_40
                | inr hinr =>
                  exact verifyExactTree_sound cert_41 _ d hv hvr hinr hs01 hsum ok_41
              | inr hinr =>
                exact verifyExactTree_sound cert_42 _ d hv hvr hinr hs01 hsum ok_42
            | inr hinr =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvr hinr 76800 rfl rfl
              cases hcov with
              | inl hinl =>
                obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 153600 rfl rfl
                cases hcov with
                | inl hinl =>
                  obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 38400 rfl rfl
                  cases hcov with
                  | inl hinl =>
                    exact verifyExactTree_sound cert_43 _ d hv hvl hinl hs01 hsum ok_43
                  | inr hinr =>
                    exact verifyExactTree_sound cert_44 _ d hv hvr hinr hs01 hsum ok_44
                | inr hinr =>
                  exact verifyExactTree_sound cert_45 _ d hv hvr hinr hs01 hsum ok_45
              | inr hinr =>
                exact verifyExactTree_sound cert_46 _ d hv hvr hinr hs01 hsum ok_46
          | inr hinr =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 153600 rfl rfl
            cases hcov with
            | inl hinl =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 76800 rfl rfl
              cases hcov with
              | inl hinl =>
                exact verifyExactTree_sound cert_47 _ d hv hvl hinl hs01 hsum ok_47
              | inr hinr =>
                exact verifyExactTree_sound cert_48 _ d hv hvr hinr hs01 hsum ok_48
            | inr hinr =>
              exact verifyExactTree_sound cert_49 _ d hv hvr hinr hs01 hsum ok_49
        | inr hinr =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 76800 rfl rfl
          cases hcov with
          | inl hinl =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 38400 rfl rfl
            cases hcov with
            | inl hinl =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 153600 rfl rfl
              cases hcov with
              | inl hinl =>
                obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 19200 rfl rfl
                cases hcov with
                | inl hinl =>
                  exact verifyExactTree_sound cert_50 _ d hv hvl hinl hs01 hsum ok_50
                | inr hinr =>
                  obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvr hinr 76800 rfl rfl
                  cases hcov with
                  | inl hinl =>
                    exact verifyExactTree_sound cert_51 _ d hv hvl hinl hs01 hsum ok_51
                  | inr hinr =>
                    exact verifyExactTree_sound cert_52 _ d hv hvr hinr hs01 hsum ok_52
              | inr hinr =>
                exact verifyExactTree_sound cert_53 _ d hv hvr hinr hs01 hsum ok_53
            | inr hinr =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 19200 rfl rfl
              cases hcov with
              | inl hinl =>
                exact verifyExactTree_sound cert_54 _ d hv hvl hinl hs01 hsum ok_54
              | inr hinr =>
                exact verifyExactTree_sound cert_55 _ d hv hvr hinr hs01 hsum ok_55
          | inr hinr =>
            exact verifyExactTree_sound cert_56 _ d hv hvr hinr hs01 hsum ok_56
    | inr hinr =>
      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 153600 rfl rfl
      cases hcov with
      | inl hinl =>
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 153600 rfl rfl
        cases hcov with
        | inl hinl =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 76800 rfl rfl
          cases hcov with
          | inl hinl =>
            exact verifyExactTree_sound cert_57 _ d hv hvl hinl hs01 hsum ok_57
          | inr hinr =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 76800 rfl rfl
            cases hcov with
            | inl hinl =>
              exact verifyExactTree_sound cert_58 _ d hv hvl hinl hs01 hsum ok_58
            | inr hinr =>
              exact verifyExactTree_sound cert_59 _ d hv hvr hinr hs01 hsum ok_59
        | inr hinr =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 76800 rfl rfl
          cases hcov with
          | inl hinl =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 76800 rfl rfl
            cases hcov with
            | inl hinl =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 76800 rfl rfl
              cases hcov with
              | inl hinl =>
                obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 38400 rfl rfl
                cases hcov with
                | inl hinl =>
                  exact verifyExactTree_sound cert_60 _ d hv hvl hinl hs01 hsum ok_60
                | inr hinr =>
                  exact verifyExactTree_sound cert_61 _ d hv hvr hinr hs01 hsum ok_61
              | inr hinr =>
                exact verifyExactTree_sound cert_62 _ d hv hvr hinr hs01 hsum ok_62
            | inr hinr =>
              exact verifyExactTree_sound cert_63 _ d hv hvr hinr hs01 hsum ok_63
          | inr hinr =>
            exact verifyExactTree_sound cert_64 _ d hv hvr hinr hs01 hsum ok_64
      | inr hinr =>
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 153600 rfl rfl
        cases hcov with
        | inl hinl =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 76800 rfl rfl
          cases hcov with
          | inl hinl =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 76800 rfl rfl
            cases hcov with
            | inl hinl =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 76800 rfl rfl
              cases hcov with
              | inl hinl =>
                exact verifyExactTree_sound cert_65 _ d hv hvl hinl hs01 hsum ok_65
              | inr hinr =>
                exact verifyExactTree_sound cert_66 _ d hv hvr hinr hs01 hsum ok_66
            | inr hinr =>
              exact verifyExactTree_sound cert_67 _ d hv hvr hinr hs01 hsum ok_67
          | inr hinr =>
            exact verifyExactTree_sound cert_68 _ d hv hvr hinr hs01 hsum ok_68
        | inr hinr =>
          exact verifyExactTree_sound cert_69 _ d hv hvr hinr hs01 hsum ok_69

end Track1ExactCert3
