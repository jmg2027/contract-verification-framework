/-
  Track1ExactCert5.lean — Exact 2√3 - 1 Certificate Partition #5
  (38 independent kernel `rfl` chunks, 122 TM2 stage evals; 0 axioms on Lean 4.16.0 & 4.33.1)
-/
import Track1ExactLowerBound
import Track1RandomLowerBound
import Track1RandomPareto

namespace Track1ExactCert5
open Track1RandomPareto
open Track1RandomLowerBound
open Track1ExactLowerBound

private def cert_0 : ExactCertTree :=
  (.sp 1 (.sp 0 (.sp 1 (.lf 2 0 0 0 0 1022 (-275430) (-290554) (-406928) (-146010)) (.sp 3 (.lf 260 260 504 0 0 0 (-71875) (0) (-32943) (-38932)) (.lf 0 0 22 0 47 955 (-256221) (-152105) (-409154) (58399)))) (.sp 3 (.lf 271 271 482 0 0 0 (-51670) (-400199) (-173170) (-308008)) (.sp 1 (.sp 2 (.lf 260 0 0 0 764 0 (-18376) (-23140) (-41516) (0)) (.lf 262 0 0 0 762 0 (-216268) (-324585) (-280112) (-193482))) (.lf 248 0 19 0 757 0 (-205026) (-201241) (-356588) (42066))))) (.sp 3 (.lf 264 264 496 0 0 0 (-533243) (-214273) (-507345) (-214778)) (.sp 1 (.sp 3 (.lf 234 0 46 0 744 0 (-222494) (-263242) (-472769) (37350)) (.sp 2 (.lf 218 0 77 0 729 0 (-184320) (-290192) (-434388) (302401)) (.tm2 0 0 0 1 false true))) (.sp 3 (.sp 0 (.lf 242 56 0 0 726 0 (-422196) (-2026) (-418144) (2026)) (.lf 227 275 522 0 0 0 (-131686) (-239658) (-397357) (79052))) (.sp 0 (.sp 1 (.lf 224 0 0 0 800 0 (-497524) (30440) (-736575) (353791)) (.sp 2 (.lf 215 0 0 0 809 0 (-214003) (0) (-476048) (262045)) (.lf 0 0 0 0 148 876 (-123629) (0) (-360614) (236985)))) (.sp 2 (.lf 151 0 0 167 706 0 (0) (-266800) (-404347) (137547)) (.lf 138 0 0 220 666 0 (-132943) (-320317) (-617465) (232305))))))))
private theorem ok_0 : verifyExactTree ⟨153600,153600,153600,153600,307200,307200,614400,614400⟩ cert_0 = true := rfl

private def cert_1 : ExactCertTree :=
  (.sp 1 (.sp 2 (.lf 284 284 456 0 0 0 (-167856) (-803124) (-419919) (-521105)) (.sp 0 (.lf 291 291 442 0 0 0 (-109111) (-767246) (-340762) (-455547)) (.sp 3 .sym (.sp 2 (.lf 292 292 440 0 0 0 (26993) (-782047) (-407698) (-415996)) .sym)))) (.sp 0 (.lf 271 271 482 0 0 0 (-119840) (-448357) (-160309) (-403316)) (.sp 2 (.lf 278 278 468 0 0 0 (-26216) (-542841) (-286008) (-336088)) (.sp 2 (.lf 288 288 448 0 0 0 (-89631) (-605613) (-344989) (-347795)) (.sp 0 (.lf 295 295 434 0 0 0 (-119841) (-579695) (-342585) (-338008)) .sym)))))
private theorem ok_1 : verifyExactTree ⟨460800,153600,153600,153600,307200,307200,307200,307200⟩ cert_1 = true := rfl

private def cert_2 : ExactCertTree :=
  (.sp 3 (.sp 1 (.sp 2 (.lf 279 231 514 0 0 0 (-14734) (-623451) (-394035) (-219046)) (.sp 2 (.lf 286 33 0 0 705 0 (72546) (-543108) (-410484) (-72546)) (.sp 0 (.lf 287 41 0 0 696 0 (879) (-486657) (-339500) (-75337)) (.lf 301 59 0 0 664 0 (75337) (-602999) (-455842) (-75337))))) (.sp 2 (.lf 245 0 0 17 762 0 (-51670) (-97426) (-230075) (51670)) (.tm2 1 0 0 0 false false))) (.sp 1 (.sp 3 (.lf 263 10 0 0 751 0 (119282) (-324773) (-229269) (31961)) (.sp 1 (.lf 256 0 0 0 768 0 (0) (0) (0) (0)) (.lf 216 0 0 77 731 0 (0) (-123421) (-132534) (9113)))) (.sp 1 (.sp 3 (.lf 220 0 0 67 737 0 (0) (-123454) (-123454) (0)) (.sp 1 (.lf 185 0 0 137 702 0 (-79052) (-338515) (-323036) (195987)) (.sp 3 (.lf 177 0 0 153 694 0 (0) (-244694) (-260329) (15635)) (.lf 152 0 0 207 665 0 (-81214) (-272276) (-392532) (96773))))) (.sp 3 (.lf 184 0 0 136 704 0 (-105657) (-323191) (-376280) (173400)) (.sp 1 (.sp 3 (.lf 157 0 0 194 673 0 (0) (-310138) (-325168) (15029)) (.lf 215 0 152 0 657 0 (0) (-365830) (-386828) (20998))) (.sp 2 (.lf 128 0 0 240 656 0 (0) (-383305) (-434402) (51098)) (.lf 220 0 144 0 660 0 (-47356) (-346373) (-393729) (0))))))))
private theorem ok_2 : verifyExactTree ⟨460800,153600,153600,153600,307200,307200,921600,307200⟩ cert_2 = true := rfl

private def cert_3 : ExactCertTree :=
  (.sp 0 (.sp 3 (.lf 284 284 456 0 0 0 (-776337) (-170303) (-535110) (-440927)) (.sp 1 (.lf 291 291 442 0 0 0 (-794231) (-106112) (-467540) (-334765)) (.sp 3 (.lf 299 299 426 0 0 0 (-828728) (-102933) (-448369) (-450176)) (.sp 1 (.lf 306 306 412 0 0 0 (-922955) (-134989) (-462180) (-437023)) (.sp 3 (.lf 309 309 406 0 0 0 (-965287) (-170119) (-488292) (-469699)) (.sp 2 (.lf 323 323 378 0 0 0 (-965367) (0) (-321789) (-643578)) (.lf 306 306 412 0 0 0 (-933229) (-84045) (-468766) (-461849)))))))) (.sp 1 (.lf 271 271 482 0 0 0 (-473321) (-122887) (-442686) (-162595)) (.sp 3 (.lf 278 278 468 0 0 0 (-585307) (-34122) (-374262) (-301142)) (.sp 2 (.lf 301 301 422 0 0 0 (-822357) (-19864) (-414677) (-412241)) (.lf 284 284 456 0 0 0 (-651089) (16273) (-329521) (-286525))))))
private theorem ok_3 : verifyExactTree ⟨153600,153600,460800,153600,307200,307200,307200,307200⟩ cert_3 = true := rfl

private def cert_4 : ExactCertTree :=
  (.sp 1 (.sp 0 (.lf 256 256 512 0 0 0 (-255163) (-251388) (-291658) (-276560)) (.sp 2 (.lf 264 264 496 0 0 0 (-72296) (-316702) (-131923) (-224508)) (.sp 2 (.lf 276 276 472 0 0 0 (-26993) (-360580) (-200760) (-196836)) (.lf 305 240 479 0 0 0 (-19864) (-313188) (19864) (-401766))))) (.sp 3 (.sp 0 (.lf 264 264 496 0 0 0 (-340351) (-75337) (-262682) (-149489)) (.lf 225 0 0 62 737 0 (-211955) (-228909) (37480) (-469069))) (.sp 2 (.tm2 0 1 0 0 false false) (.lf 264 264 496 0 0 0 (-351769) (-17039) (-302707) (-75280)))))
private theorem ok_4 : verifyExactTree ⟨460800,153600,460800,153600,307200,307200,307200,307200⟩ cert_4 = true := rfl

private def cert_5 : ExactCertTree :=
  (.sp 1 (.sp 1 (.sp 2 (.lf 211 0 0 0 813 0 (-370286) (-65894) (-603551) (470422)) (.sp 3 (.lf 241 61 0 0 722 0 (-523768) (-65894) (-444327) (79052)) (.lf 0 0 0 0 168 856 (-269524) (-41838) (-514280) (399768)))) (.sp 3 (.lf 235 85 0 0 704 0 (-558629) (1824) (-552987) (35405)) (.sp 1 (.sp 2 (.lf 205 0 0 0 819 0 (-249013) (0) (-577381) (328368)) (.lf 0 0 0 0 184 840 (-280641) (-36921) (-549569) (423939))) (.sp 0 (.lf 0 0 0 0 221 803 (-362084) (96572) (-541521) (447599)) (.lf 0 0 0 0 202 822 (-277102) (79325) (-576426) (384934)))))) (.sp 3 (.sp 2 (.lf 226 121 0 0 677 0 (-597246) (-26418) (-576993) (79052)) (.sp 3 (.lf 230 335 459 0 0 0 (-545109) (879) (-523827) (-879)) (.tm2 0 0 1 0 false true))) (.sp 2 (.lf 194 0 0 0 830 0 (-461512) (-26418) (-804663) (580308)) (.tm2 0 0 0 1 false true))))
private theorem ok_5 : verifyExactTree ⟨76800,76800,384000,76800,307200,307200,921600,307200⟩ cert_5 = true := rfl

private def cert_6 : ExactCertTree :=
  (.sp 3 (.sp 1 (.lf 215 0 90 0 719 0 (-108646) (-363019) (-523995) (32972)) (.lf 218 0 0 0 806 0 (-291645) (-242140) (-611773) (41150))) (.sp 1 (.sp 2 (.lf 212 0 0 0 812 0 (-191523) (0) (-474645) (283121)) (.lf 0 0 0 0 144 880 (-233401) (1251) (-572207) (361371))) (.sp 2 (.lf 200 0 0 0 824 0 (-353655) (-26418) (-712831) (543699)) (.tm2 0 0 0 1 false true))))
private theorem ok_6 : verifyExactTree ⟨230400,76800,384000,76800,307200,307200,921600,307200⟩ cert_6 = true := rfl

private def cert_7 : ExactCertTree :=
  (.sp 3 (.sp 1 (.lf 226 121 0 0 677 0 (-610619) (11240) (-553528) (-273)) (.sp 2 (.lf 214 169 0 0 641 0 (-629232) (26216) (-561944) (26418)) (.sp 0 (.tm2 0 0 1 0 false true) (.tm2 0 0 1 0 false true)))) (.sp 2 (.tm2 0 0 1 0 false true) (.sp 2 (.tm2 0 0 1 0 false true) (.tm2 0 0 0 1 false true))))
private theorem ok_7 : verifyExactTree ⟨76800,76800,537600,76800,307200,307200,768000,153600⟩ cert_7 = true := rfl

private def cert_8 : ExactCertTree :=
  (.sp 1 (.sp 3 (.lf 227 343 454 0 0 0 (-467719) (-36275) (-466393) (-10239)) (.sp 2 (.lf 195 0 0 0 829 0 (-149864) (0) (-541817) (391952)) (.lf 216 0 0 0 808 0 (-306584) (-11300) (-622731) (281418)))) (.sp 3 (.sp 3 (.lf 224 351 449 0 0 0 (-465110) (19864) (-442273) (6453)) (.sp 2 (.lf 213 386 425 0 0 0 (-435052) (9580) (-490651) (5016)) (.lf 225 348 451 0 0 0 (-469039) (11086) (-453929) (16103)))) (.sp 2 (.lf 182 0 0 0 842 0 (-248266) (1734) (-720051) (459216)) (.tm2 0 0 1 0 false true))))
private theorem ok_8 : verifyExactTree ⟨230400,76800,537600,76800,307200,307200,768000,153600⟩ cert_8 = true := rfl

private def cert_9 : ExactCertTree :=
  (.sp 0 (.sp 1 (.sp 2 (.lf 185 0 0 0 839 0 (-426129) (-2506) (-856521) (585403)) (.tm2 0 0 0 1 false true)) (.sp 2 (.tm2 0 0 1 0 false true) (.tm2 0 0 0 1 false true))) (.sp 2 (.tm2 0 0 1 0 false true) (.tm2 0 0 0 1 false true)))
private theorem ok_9 : verifyExactTree ⟨153600,153600,499200,38400,307200,307200,1075200,153600⟩ cert_9 = true := rfl

private def cert_10 : ExactCertTree :=
  (.sp 0 (.sp 2 (.tm2 0 0 0 1 false true) (.tm2 0 0 0 1 false true)) (.sp 2 (.tm2 0 0 1 0 false true) (.tm2 0 0 0 1 false true)))
private theorem ok_10 : verifyExactTree ⟨153600,153600,576000,38400,307200,307200,1075200,153600⟩ cert_10 = true := rfl

private def cert_11 : ExactCertTree :=
  (.sp 3 (.sp 1 (.sp 0 (.lf 230 270 524 0 0 0 (-92114) (-223330) (-426248) (73664)) (.lf 244 263 517 0 0 0 (-44289) (-149319) (-349433) (108443))) (.sp 0 (.sp 3 (.lf 225 264 535 0 0 0 (-105657) (-270771) (-334781) (66325)) (.lf 210 282 532 0 0 0 (-87836) (-13378) (-450956) (354471))) (.lf 199 0 0 99 726 0 (-10337) (-269279) (-393904) (105059)))) (.sp 1 (.sp 2 (.tm2 0 0 1 0 false true) (.sp 3 (.lf 224 0 126 0 674 0 (-68240) (-334996) (-425218) (91002)) (.tm2 0 0 1 0 false true))) (.sp 3 (.sp 0 (.sp 1 (.lf 202 0 167 0 655 0 (0) (-400374) (-480691) (80317)) (.lf 214 0 0 0 810 0 (-178658) (0) (-448631) (269972))) (.lf 209 0 160 0 655 0 (-34202) (-301925) (-470273) (114327))) (.sp 2 (.lf 185 0 191 0 648 0 (-73579) (-458475) (-832106) (278833)) (.sp 3 (.lf 220 0 0 0 804 0 (-144711) (-168569) (-609914) (365146)) (.tm2 0 0 1 0 false true))))))
private theorem ok_11 : verifyExactTree ⟨460800,153600,384000,76800,307200,307200,921600,307200⟩ cert_11 = true := rfl

private def cert_12 : ExactCertTree :=
  (.sp 0 (.sp 1 (.sp 3 (.lf 214 261 549 0 0 0 (-108443) (-304426) (-568693) (44289)) (.lf 214 0 0 0 810 0 (-211544) (16310) (-553389) (344991))) (.sp 3 (.sp 2 (.lf 195 276 553 0 0 0 (-116012) (-26993) (-534215) (459850)) (.lf 235 319 470 0 0 0 (-316595) (21351) (-359296) (53107))) (.sp 2 (.lf 192 0 0 0 832 0 (-171086) (26993) (-716263) (464198)) (.lf 216 0 0 0 808 0 (-268750) (19864) (-561595) (361560))))) (.sp 2 (.tm2 0 0 0 1 false true) (.tm2 0 0 0 1 false true)))
private theorem ok_12 : verifyExactTree ⟨460800,153600,537600,76800,307200,307200,768000,153600⟩ cert_12 = true := rfl

private def cert_13 : ExactCertTree :=
  (.sp 2 (.sp 3 (.lf 200 0 0 0 824 0 (-205201) (7327) (-666515) (452250)) (.lf 191 0 0 0 833 0 (-312082) (26260) (-818068) (534770))) (.sp 3 (.tm2 0 0 0 1 false true) (.sp 2 (.tm2 0 0 1 0 false true) (.sp 2 (.tm2 0 0 0 1 false true) (.tm2 0 0 0 1 false true)))))
private theorem ok_13 : verifyExactTree ⟨460800,153600,499200,38400,307200,307200,1075200,153600⟩ cert_13 = true := rfl

private def cert_14 : ExactCertTree :=
  (.sp 0 (.sp 1 (.sp 3 (.lf 200 0 0 0 824 0 (-224675) (9240) (-587485) (360704)) (.sp 2 (.lf 185 0 0 0 839 0 (-196979) (0) (-650629) (453650)) (.lf 208 0 0 0 816 0 (-274725) (-8018) (-604181) (344172)))) (.sp 2 (.lf 181 0 0 0 843 0 (-223392) (-24676) (-749013) (514217)) (.tm2 0 0 1 0 false true))) (.sp 2 (.lf 190 0 0 0 834 0 (-163141) (26993) (-724784) (513248)) (.lf 214 43 0 0 767 0 (-33747) (-7421) (-584750) (547437))))
private theorem ok_14 : verifyExactTree ⟨460800,153600,576000,38400,307200,307200,998400,76800⟩ cert_14 = true := rfl

private def cert_15 : ExactCertTree :=
  (.sp 1 (.tm2 0 0 1 0 false true) (.sp 2 (.lf 170 0 0 0 854 0 (-323012) (-26993) (-861627) (737589)) (.tm2 0 0 1 0 false true)))
private theorem ok_15 : verifyExactTree ⟨460800,153600,576000,38400,153600,153600,1152000,76800⟩ cert_15 = true := rfl

private def cert_16 : ExactCertTree :=
  (.sp 3 (.sp 0 (.tm2 0 0 1 0 false true) (.tm2 0 0 1 0 false true)) (.sp 1 (.sp 0 (.tm2 0 0 0 1 false true) (.tm2 0 0 1 0 false true)) (.sp 2 (.tm2 0 0 1 0 false true) .sym)))
private theorem ok_16 : verifyExactTree ⟨460800,153600,576000,38400,460800,153600,1152000,76800⟩ cert_16 = true := rfl

private def cert_17 : ExactCertTree :=
  (.sp 1 (.sp 0 (.sp 0 (.sp 1 (.lf 0 253 6 765 0 0 (-135106) (-105512) (31045) (-242880)) (.lf 0 6 0 0 0 1018 (-290040) (-127788) (-168470) (-223857))) (.sp 2 (.lf 263 248 513 0 0 0 (-398148) (-192768) (-157221) (-390985)) .sym)) (.sp 0 (.sp 2 (.lf 0 234 46 744 0 0 (-230989) (-130334) (25066) (-405177)) .sym) (.sp 2 (.lf 0 232 0 792 0 0 (-183411) (-358672) (13629) (-567449)) .sym))) (.sp 2 (.sp 0 (.sp 3 (.lf 18 277 0 729 0 0 (-432577) (31080) (-31080) (-345822)) (.sp 3 (.lf 33 286 0 705 0 0 (-512116) (68705) (-68705) (-397934)) (.sp 1 (.lf 41 287 0 696 0 0 (-486657) (879) (-75337) (-339500)) (.lf 59 301 0 664 0 0 (-678247) (78912) (-78912) (-459417))))) (.sp 3 (.lf 261 250 513 0 0 0 (-166819) (-60930) (60930) (-325053)) (.tm2 1 0 0 0 false false))) (.sp 0 (.sp 2 (.sp 0 (.lf 17 271 0 736 0 0 (-252159) (80202) (25066) (-202026)) (.sp 3 .sym (.lf 8 260 0 756 0 0 (-38986) (0) (0) (-38986)))) (.sp 3 .sym (.lf 0 251 21 752 0 0 (-50155) (-4702) (0) (-54857)))) (.sp 3 .sym (.tm2 0 0 0 1 true false)))))
private theorem ok_17 : verifyExactTree ⟨153600,153600,307200,307200,921600,307200,307200,307200⟩ cert_17 = true := rfl

private def cert_18 : ExactCertTree :=
  (.sp 1 (.sp 0 (.sp 0 (.sp 2 (.sp 1 .sym (.lf 0 215 90 719 0 0 (-419314) (-144988) (105657) (-463658))) .sym) .sym) .sym) (.sp 0 (.sp 2 (.sp 0 (.sp 1 (.lf 270 230 524 0 0 0 (-209659) (-77532) (67228) (-389165)) (.lf 263 244 517 0 0 0 (-178119) (-78849) (131483) (-257273))) (.sp 3 .sym (.lf 0 235 73 716 0 0 (-210362) (-99023) (99023) (-431635)))) (.sp 0 (.sp 2 (.sp 1 .sym (.lf 0 153 0 668 203 0 (-324787) (0) (9940) (-334728))) .sym) .sym)) (.sp 2 (.sp 1 (.sp 3 .sym (.sp 0 (.lf 0 229 0 795 0 0 (23851) (-198343) (262321) (-494988)) .sym)) (.sp 3 .sym (.tm2 0 0 0 1 true false))) .sym)))
private theorem ok_18 : verifyExactTree ⟨460800,153600,307200,307200,921600,307200,307200,307200⟩ cert_18 = true := rfl

private def cert_19 : ExactCertTree :=
  (.sp 3 (.tm2 0 0 0 1 false false) (.sp 1 (.sp 3 (.tm2 0 0 0 1 false false) (.tm2 0 0 0 1 false false)) (.sp 3 (.tm2 0 0 0 1 false false) (.tm2 0 0 0 1 false true))))
private theorem ok_19 : verifyExactTree ⟨153600,153600,76800,76800,768000,153600,921600,307200⟩ cert_19 = true := rfl

private def cert_20 : ExactCertTree :=
  (.sp 3 (.tm2 0 0 0 1 false false) (.sp 1 (.sp 3 (.tm2 0 0 0 1 false false) (.tm2 0 0 0 1 false true)) (.sp 3 (.tm2 0 0 0 1 false true) (.tm2 0 0 0 1 false true))))
private theorem ok_20 : verifyExactTree ⟨153600,153600,230400,76800,768000,153600,921600,307200⟩ cert_20 = true := rfl

private def cert_21 : ExactCertTree :=
  (.sp 0 (.sp 0 (.tm2 0 0 0 1 false false) (.sp 2 (.lf 0 0 0 25 0 999 (-24830) (0) (0) (-24830)) (.tm2 0 0 0 1 true false))) (.sp 2 (.tm2 0 0 0 1 false false) (.sp 0 (.tm2 0 0 0 1 true false) .sym)))
private theorem ok_21 : verifyExactTree ⟨153600,153600,153600,153600,1075200,153600,768000,153600⟩ cert_21 = true := rfl

private def cert_22 : ExactCertTree :=
  (.sp 1 (.sp 3 (.lf 5 0 0 15 0 1004 (0) (0) (0) (0)) (.tm2 0 0 0 1 false false)) (.tm2 0 0 0 1 false false))
private theorem ok_22 : verifyExactTree ⟨76800,76800,76800,76800,998400,76800,1075200,153600⟩ cert_22 = true := rfl

private def cert_23 : ExactCertTree :=
  (.sp 3 (.sp 0 (.lf 0 0 0 14 0 1010 (-87789) (-138148) (130334) (-71102)) (.lf 0 0 0 31 0 993 (0) (-23965) (49008) (-72973))) (.sp 0 (.sp 1 (.sp 2 (.lf 0 0 0 0 11 1013 (-6057) (-6057) (0) (0)) (.lf01 (-2457600) (-2380800) (0) (-76800) (0) (0) (2380800) (2380800))) (.sp 1 (.tm2 0 0 0 1 false true) (.lf 0 0 20 0 0 1004 (-67879) (63846) (-59320) (174016)))) (.sp 1 (.sp 1 (.sp 3 (.lf 0 0 0 0 0 1024 (41695) (-40662) (41695) (-40662)) (.tm2 0 0 0 1 true false)) (.lf 0 0 0 0 10 1014 (23220) (-15241) (0) (7979))) (.tm2 0 0 0 1 true true))))
private theorem ok_23 : verifyExactTree ⟨76800,76800,76800,76800,1152000,76800,1075200,153600⟩ cert_23 = true := rfl

private def cert_24 : ExactCertTree :=
  (.sp 1 (.sp 2 (.tm2 0 0 0 1 false true) (.sp 2 (.tm2 0 0 0 1 false true) (.tm2 0 0 0 1 true true))) (.sp 2 (.tm2 0 0 0 1 false true) (.tm2 0 0 0 1 false true)))
private theorem ok_24 : verifyExactTree ⟨76800,76800,230400,76800,1075200,153600,1075200,153600⟩ cert_24 = true := rfl

private def cert_25 : ExactCertTree :=
  (.sp 2 (.tm2 0 0 0 1 false false) (.sp 2 (.tm2 0 0 0 1 true false) (.tm2 0 0 0 1 true false)))
private theorem ok_25 : verifyExactTree ⟨230400,76800,153600,153600,1075200,153600,998400,76800⟩ cert_25 = true := rfl

private def cert_26 : ExactCertTree :=
  (.sp 2 (.sp 1 (.tm2 0 0 0 1 false false) (.lf 26 0 0 64 0 934 (-55038) (74243) (-74243) (184320))) (.sp 1 (.sp 1 (.sp 3 (.lf 0 0 0 0 37 987 (91970) (-59056) (32914) (0)) (.tm2 0 0 0 1 true false)) (.tm2 0 0 0 1 true true)) (.tm2 0 0 0 1 true true)))
private theorem ok_26 : verifyExactTree ⟨230400,76800,153600,153600,1075200,153600,1152000,76800⟩ cert_26 = true := rfl

private def cert_27 : ExactCertTree :=
  (.sp 3 (.sp 1 (.tm2 0 0 0 1 false false) (.sp 3 (.tm2 0 0 0 1 false false) (.tm2 0 0 0 1 false true))) (.sp 1 (.tm2 0 0 0 1 false true) (.sp 0 (.tm2 0 0 0 1 false true) (.lf 0 0 0 0 0 1024 (-349204) (290636) (-399882) (407685)))))
private theorem ok_27 : verifyExactTree ⟨153600,153600,384000,76800,691200,76800,921600,307200⟩ cert_27 = true := rfl

private def cert_28 : ExactCertTree :=
  (.sp 0 (.sp 3 (.sp 3 (.sp 0 (.sp 1 (.lf 118 315 0 591 0 0 (-876317) (40219) (-196639) (-575795)) (.lf 119 119 0 0 0 786 (-889701) (87848) (-219839) (-503808))) (.lf 93 93 0 0 0 838 (-690213) (72296) (-164375) (-454032))) (.tm2 0 0 0 1 false true)) (.tm2 0 0 0 1 false true)) (.sp 3 (.lf 0 0 0 0 0 1024 (-400931) (338284) (-310245) (280193)) (.tm2 0 0 0 1 false true)))
private theorem ok_28 : verifyExactTree ⟨153600,153600,537600,76800,691200,76800,921600,307200⟩ cert_28 = true := rfl

private def cert_29 : ExactCertTree :=
  (.sp 0 (.sp 1 (.tm2 0 0 0 1 false false) (.tm2 0 0 0 1 false true)) (.tm2 0 0 0 1 false false))
private theorem ok_29 : verifyExactTree ⟨153600,153600,460800,153600,844800,76800,768000,153600⟩ cert_29 = true := rfl

private def cert_30 : ExactCertTree :=
  (.sp 1 (.sp 3 (.tm2 0 0 0 1 false true) (.tm2 0 0 0 1 false true)) (.sp 2 (.sp 3 (.tm2 0 0 0 1 false true) (.tm2 0 0 0 1 false true)) (.tm2 0 0 0 1 false true)))
private theorem ok_30 : verifyExactTree ⟨153600,153600,460800,153600,844800,76800,1075200,153600⟩ cert_30 = true := rfl

private def cert_31 : ExactCertTree :=
  (.sp 3 (.sp 0 (.tm2 0 0 0 1 false false) (.tm2 0 0 0 1 false false)) (.sp 2 (.sp 3 (.tm2 0 0 0 1 false true) (.tm2 0 0 0 1 false true)) (.sp 3 (.tm2 0 0 0 1 false true) (.tm2 0 0 0 1 false true))))
private theorem ok_31 : verifyExactTree ⟨153600,153600,460800,153600,998400,76800,921600,307200⟩ cert_31 = true := rfl

private def cert_32 : ExactCertTree :=
  (.sp 3 (.sp 0 (.tm2 0 0 0 1 false false) (.tm2 0 0 0 1 true false)) (.sp 2 (.sp 3 (.tm2 0 0 0 1 true true) (.tm2 0 0 0 1 true true)) (.sp 3 (.tm2 0 0 0 1 true true) .sym)))
private theorem ok_32 : verifyExactTree ⟨153600,153600,460800,153600,1152000,76800,921600,307200⟩ cert_32 = true := rfl

private def cert_33 : ExactCertTree :=
  (.sp 1 (.sp 0 (.sp 1 (.sp 2 (.lf 57 36 0 0 0 931 (55222) (-496857) (-329585) (-147794)) (.tm2 0 0 0 1 false false)) (.lf 31 0 0 0 0 993 (94723) (-359444) (20326) (-284462))) (.sp 1 (.sp 2 (.sp 3 .sym (.lf 79 62 0 0 0 883 (113511) (-563325) (-418058) (-39053))) .sym) (.sp 3 (.lf 0 0 0 0 0 1024 (337997) (-385702) (271418) (-309958)) (.lf 243 13 0 0 768 0 (408241) (-334378) (96804) (-59))))) (.sp 1 (.sp 0 (.tm2 1 0 0 0 false false) (.tm2 0 0 1 0 true false)) (.sp 2 (.tm2 0 0 0 1 false true) (.tm2 1 0 0 0 true true))))
private theorem ok_33 : verifyExactTree ⟨460800,153600,307200,307200,768000,153600,768000,153600⟩ cert_33 = true := rfl

private def cert_34 : ExactCertTree :=
  (.sp 3 (.sp 0 (.sp 2 (.sp 1 .sym (.lf 13 243 0 768 0 0 (59) (-96804) (334378) (-408241))) (.sp 0 (.sp 2 (.lf 0 0 0 106 0 918 (80549) (-294769) (328948) (-504538)) .sym) .sym)) (.sp 2 (.sp 1 .sym (.lf 0 0 0 0 0 1024 (309958) (-271418) (385702) (-337997))) .sym)) (.sp 2 (.sp 1 (.sp 3 .sym (.tm2 0 0 0 1 true false)) (.tm2 0 0 0 1 true true)) (.sp 0 (.sp 1 .sym (.tm2 0 0 0 1 true true)) (.sp 1 .sym .sym))))
private theorem ok_34 : verifyExactTree ⟨460800,153600,307200,307200,1075200,153600,768000,153600⟩ cert_34 = true := rfl

private def cert_35 : ExactCertTree :=
  (.sp 1 (.sp 3 (.sp 0 (.lf 12 0 0 0 0 1012 (0) (-59272) (-105971) (46699)) (.lf 243 0 0 0 781 0 (442178) (-287411) (145723) (82772))) (.tm2 0 0 0 1 false false)) (.sp 3 (.tm2 0 0 0 1 false false) (.tm2 0 0 0 1 false true)))
private theorem ok_35 : verifyExactTree ⟨460800,153600,153600,153600,768000,153600,1075200,153600⟩ cert_35 = true := rfl

private def cert_36 : ExactCertTree :=
  (.sp 2 (.sp 1 (.sp 1 (.tm2 0 0 0 1 false true) (.sp 3 (.lf 240 13 0 0 771 0 (-72594) (-31599) (-396655) (337577)) (.tm2 0 0 0 1 false true))) (.sp 3 (.tm2 0 0 0 1 false true) (.sp 0 (.tm2 0 0 0 1 false true) .sym))) (.sp 3 (.tm2 0 0 0 1 true true) (.sp 0 (.tm2 0 0 0 1 false true) .sym)))
private theorem ok_36 : verifyExactTree ⟨460800,153600,460800,153600,768000,153600,1075200,153600⟩ cert_36 = true := rfl

private def cert_37 : ExactCertTree :=
  (.sp 3 (.sp 1 (.sp 3 (.sp 1 .sym (.tm2 0 0 0 1 true false)) (.sp 1 (.tm2 0 0 0 1 true false) (.tm2 0 0 0 1 true true))) (.tm2 0 0 0 1 true true)) (.sp 2 (.sp 1 (.tm2 0 0 0 1 true true) .sym) (.sp 3 (.sp 1 (.tm2 0 0 0 1 true true) .sym) .sym)))
private theorem ok_37 : verifyExactTree ⟨460800,153600,307200,307200,1075200,153600,1075200,153600⟩ cert_37 = true := rfl

theorem cover_part5 (d : JointDist) (hv : jdValid d)
    (hbv : (⟨307200,307200,307200,307200,614400,614400,614400,614400⟩ : Box4).valid) (hin : (⟨307200,307200,307200,307200,614400,614400,614400,614400⟩ : Box4).inBox d)
    (hs01 : jdS0 d ≤ jdS1 d) (hsum : jdS0 d + jdS1 d ≤ 2 * d.D) :
    HasCycleGe2Sqrt3Sub1 d := by
  obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hbv hin 307200 rfl rfl
  cases hcov with
  | inl hinl =>
    obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 153600 rfl rfl
    cases hcov with
    | inl hinl =>
      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 153600 rfl rfl
      cases hcov with
      | inl hinl =>
        exact verifyExactTree_sound cert_0 _ d hv hvl hinl hs01 hsum ok_0
      | inr hinr =>
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 307200 rfl rfl
        cases hcov with
        | inl hinl =>
          exact verifyExactTree_sound cert_1 _ d hv hvl hinl hs01 hsum ok_1
        | inr hinr =>
          exact verifyExactTree_sound cert_2 _ d hv hvr hinr hs01 hsum ok_2
    | inr hinr =>
      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 307200 rfl rfl
      cases hcov with
      | inl hinl =>
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 153600 rfl rfl
        cases hcov with
        | inl hinl =>
          exact verifyExactTree_sound cert_3 _ d hv hvl hinl hs01 hsum ok_3
        | inr hinr =>
          exact verifyExactTree_sound cert_4 _ d hv hvr hinr hs01 hsum ok_4
      | inr hinr =>
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 153600 rfl rfl
        cases hcov with
        | inl hinl =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 76800 rfl rfl
          cases hcov with
          | inl hinl =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 76800 rfl rfl
            cases hcov with
            | inl hinl =>
              exact verifyExactTree_sound cert_5 _ d hv hvl hinl hs01 hsum ok_5
            | inr hinr =>
              exact verifyExactTree_sound cert_6 _ d hv hvr hinr hs01 hsum ok_6
          | inr hinr =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 153600 rfl rfl
            cases hcov with
            | inl hinl =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 76800 rfl rfl
              cases hcov with
              | inl hinl =>
                exact verifyExactTree_sound cert_7 _ d hv hvl hinl hs01 hsum ok_7
              | inr hinr =>
                exact verifyExactTree_sound cert_8 _ d hv hvr hinr hs01 hsum ok_8
            | inr hinr =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvr hinr 38400 rfl rfl
              cases hcov with
              | inl hinl =>
                exact verifyExactTree_sound cert_9 _ d hv hvl hinl hs01 hsum ok_9
              | inr hinr =>
                exact verifyExactTree_sound cert_10 _ d hv hvr hinr hs01 hsum ok_10
        | inr hinr =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvr hinr 76800 rfl rfl
          cases hcov with
          | inl hinl =>
            exact verifyExactTree_sound cert_11 _ d hv hvl hinl hs01 hsum ok_11
          | inr hinr =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 153600 rfl rfl
            cases hcov with
            | inl hinl =>
              exact verifyExactTree_sound cert_12 _ d hv hvl hinl hs01 hsum ok_12
            | inr hinr =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvr hinr 38400 rfl rfl
              cases hcov with
              | inl hinl =>
                exact verifyExactTree_sound cert_13 _ d hv hvl hinl hs01 hsum ok_13
              | inr hinr =>
                obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 76800 rfl rfl
                cases hcov with
                | inl hinl =>
                  exact verifyExactTree_sound cert_14 _ d hv hvl hinl hs01 hsum ok_14
                | inr hinr =>
                  obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 153600 rfl rfl
                  cases hcov with
                  | inl hinl =>
                    exact verifyExactTree_sound cert_15 _ d hv hvl hinl hs01 hsum ok_15
                  | inr hinr =>
                    exact verifyExactTree_sound cert_16 _ d hv hvr hinr hs01 hsum ok_16
  | inr hinr =>
    obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 307200 rfl rfl
    cases hcov with
    | inl hinl =>
      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 153600 rfl rfl
      cases hcov with
      | inl hinl =>
        exact verifyExactTree_sound cert_17 _ d hv hvl hinl hs01 hsum ok_17
      | inr hinr =>
        exact verifyExactTree_sound cert_18 _ d hv hvr hinr hs01 hsum ok_18
    | inr hinr =>
      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 153600 rfl rfl
      cases hcov with
      | inl hinl =>
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 153600 rfl rfl
        cases hcov with
        | inl hinl =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 153600 rfl rfl
          cases hcov with
          | inl hinl =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 76800 rfl rfl
            cases hcov with
            | inl hinl =>
              exact verifyExactTree_sound cert_19 _ d hv hvl hinl hs01 hsum ok_19
            | inr hinr =>
              exact verifyExactTree_sound cert_20 _ d hv hvr hinr hs01 hsum ok_20
          | inr hinr =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 153600 rfl rfl
            cases hcov with
            | inl hinl =>
              exact verifyExactTree_sound cert_21 _ d hv hvl hinl hs01 hsum ok_21
            | inr hinr =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 76800 rfl rfl
              cases hcov with
              | inl hinl =>
                obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 76800 rfl rfl
                cases hcov with
                | inl hinl =>
                  obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 76800 rfl rfl
                  cases hcov with
                  | inl hinl =>
                    exact verifyExactTree_sound cert_22 _ d hv hvl hinl hs01 hsum ok_22
                  | inr hinr =>
                    exact verifyExactTree_sound cert_23 _ d hv hvr hinr hs01 hsum ok_23
                | inr hinr =>
                  exact verifyExactTree_sound cert_24 _ d hv hvr hinr hs01 hsum ok_24
              | inr hinr =>
                obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 76800 rfl rfl
                cases hcov with
                | inl hinl =>
                  exact verifyExactTree_sound cert_25 _ d hv hvl hinl hs01 hsum ok_25
                | inr hinr =>
                  exact verifyExactTree_sound cert_26 _ d hv hvr hinr hs01 hsum ok_26
        | inr hinr =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 153600 rfl rfl
          cases hcov with
          | inl hinl =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 76800 rfl rfl
            cases hcov with
            | inl hinl =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 76800 rfl rfl
              cases hcov with
              | inl hinl =>
                exact verifyExactTree_sound cert_27 _ d hv hvl hinl hs01 hsum ok_27
              | inr hinr =>
                exact verifyExactTree_sound cert_28 _ d hv hvr hinr hs01 hsum ok_28
            | inr hinr =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 153600 rfl rfl
              cases hcov with
              | inl hinl =>
                exact verifyExactTree_sound cert_29 _ d hv hvl hinl hs01 hsum ok_29
              | inr hinr =>
                exact verifyExactTree_sound cert_30 _ d hv hvr hinr hs01 hsum ok_30
          | inr hinr =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 76800 rfl rfl
            cases hcov with
            | inl hinl =>
              exact verifyExactTree_sound cert_31 _ d hv hvl hinl hs01 hsum ok_31
            | inr hinr =>
              exact verifyExactTree_sound cert_32 _ d hv hvr hinr hs01 hsum ok_32
      | inr hinr =>
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 153600 rfl rfl
        cases hcov with
        | inl hinl =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 153600 rfl rfl
          cases hcov with
          | inl hinl =>
            exact verifyExactTree_sound cert_33 _ d hv hvl hinl hs01 hsum ok_33
          | inr hinr =>
            exact verifyExactTree_sound cert_34 _ d hv hvr hinr hs01 hsum ok_34
        | inr hinr =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 153600 rfl rfl
          cases hcov with
          | inl hinl =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 153600 rfl rfl
            cases hcov with
            | inl hinl =>
              exact verifyExactTree_sound cert_35 _ d hv hvl hinl hs01 hsum ok_35
            | inr hinr =>
              exact verifyExactTree_sound cert_36 _ d hv hvr hinr hs01 hsum ok_36
          | inr hinr =>
            exact verifyExactTree_sound cert_37 _ d hv hvr hinr hs01 hsum ok_37

end Track1ExactCert5
