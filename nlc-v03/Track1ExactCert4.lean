/-
  Track1ExactCert4.lean — Exact 2√3 - 1 Certificate Partition #4
  (29 independent kernel `rfl` chunks, 110 TM2 stage evals; 0 axioms on Lean 4.16.0 & 4.33.1)
-/
import Track1ExactLowerBound
import Track1RandomLowerBound
import Track1RandomPareto

namespace Track1ExactCert4
open Track1RandomPareto
open Track1RandomLowerBound
open Track1ExactLowerBound

private def cert_0 : ExactCertTree :=
  (.sp 2 (.sp 0 (.tm2 0 1 0 0 false false) (.tm2 0 1 0 0 false false)) (.sp 0 (.lf 272 272 480 0 0 0 (-613967) (95117) (-185029) (-336160)) (.lf 257 257 510 0 0 0 (-345462) (88958) (-93600) (-200453))))
private theorem ok_0 : verifyExactTree ⟨460800,153600,768000,153600,307200,307200,153600,153600⟩ cert_0 = true := rfl

private def cert_1 : ExactCertTree :=
  (.sp 3 (.tm2 0 1 0 0 false false) (.sp 1 (.lf 229 336 459 0 0 0 (-456256) (24654) (-465866) (25705)) (.tm2 0 1 0 0 false true)))
private theorem ok_1 : verifyExactTree ⟨460800,153600,691200,76800,153600,153600,460800,153600⟩ cert_1 = true := rfl

private def cert_2 : ExactCertTree :=
  (.sp 0 (.sp 3 (.sp 1 (.lf 89 300 0 635 0 0 (-766772) (-12312) (-415866) (-406628)) (.tm2 0 1 0 0 false true)) (.sp 1 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true))) (.sp 3 (.tm2 0 1 0 0 false false) (.tm2 0 1 0 0 false true)))
private theorem ok_2 : verifyExactTree ⟨460800,153600,844800,76800,153600,153600,460800,153600⟩ cert_2 = true := rfl

private def cert_3 : ExactCertTree :=
  (.sp 1 (.sp 0 (.sp 3 (.lf 279 279 466 0 0 0 (-306809) (0) (-87660) (-219149)) (.sp 2 (.lf 296 296 432 0 0 0 (-658559) (34587) (-232315) (-340723)) (.lf 284 284 456 0 0 0 (-346276) (0) (-76950) (-269326)))) (.lf 271 271 482 0 0 0 (-405499) (73551) (-252885) (-66189))) (.sp 3 (.sp 0 (.sp 2 (.lf 296 296 432 0 0 0 (-665041) (79052) (-224568) (-414460)) (.lf 283 283 458 0 0 0 (-374491) (0) (-112347) (-262144))) (.lf 278 278 468 0 0 0 (-415709) (73579) (-124229) (-214385))) (.sp 0 (.sp 2 (.tm2 0 1 0 0 false true) (.lf 295 295 434 0 0 0 (-618078) (158714) (-137459) (-323534))) (.tm2 0 1 0 0 false true))))
private theorem ok_3 : verifyExactTree ⟨460800,153600,768000,153600,460800,153600,460800,153600⟩ cert_3 = true := rfl

private def cert_4 : ExactCertTree :=
  (.sp 1 (.tm2 0 1 0 0 false true) (.sp 0 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true)))
private theorem ok_4 : verifyExactTree ⟨460800,153600,691200,76800,153600,153600,691200,76800⟩ cert_4 = true := rfl

private def cert_5 : ExactCertTree :=
  (.sp 2 (.sp 2 (.tm2 0 0 0 1 false true) (.tm2 0 0 0 1 false true)) (.sp 1 (.tm2 0 0 0 1 false true) (.sp 0 (.tm2 0 1 0 0 false true) (.tm2 1 0 0 0 false true))))
private theorem ok_5 : verifyExactTree ⟨460800,153600,691200,76800,153600,153600,844800,76800⟩ cert_5 = true := rfl

private def cert_6 : ExactCertTree :=
  (.sp 0 (.sp 3 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true)) (.sp 3 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true)))
private theorem ok_6 : verifyExactTree ⟨460800,153600,844800,76800,76800,76800,768000,153600⟩ cert_6 = true := rfl

private def cert_7 : ExactCertTree :=
  (.sp 0 (.sp 1 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true)) (.tm2 0 1 0 0 false true))
private theorem ok_7 : verifyExactTree ⟨460800,153600,844800,76800,230400,76800,691200,76800⟩ cert_7 = true := rfl

private def cert_8 : ExactCertTree :=
  (.sp 0 (.sp 2 (.tm2 0 1 0 0 false true) (.sp 0 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true))) (.sp 1 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true)))
private theorem ok_8 : verifyExactTree ⟨460800,153600,844800,76800,230400,76800,844800,76800⟩ cert_8 = true := rfl

private def cert_9 : ExactCertTree :=
  (.sp 0 (.sp 2 (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 0 0 0 1 false true)) (.sp 3 (.lf 256 256 512 0 0 0 (-379907) (316608) (-348151) (273907)) (.tm2 0 1 0 0 false true))) (.sp 3 (.lf 256 256 512 0 0 0 (-323964) (247452) (-402762) (335541)) (.sp 2 (.tm2 1 0 0 0 false true) (.lf 256 256 512 0 0 0 (-294812) (363475) (-331932) (418927)))))
private theorem ok_9 : verifyExactTree ⟨460800,153600,691200,76800,460800,153600,768000,153600⟩ cert_9 = true := rfl

private def cert_10 : ExactCertTree :=
  (.sp 3 (.sp 0 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.sp 1 (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true))))
private theorem ok_10 : verifyExactTree ⟨384000,76800,844800,76800,384000,76800,768000,153600⟩ cert_10 = true := rfl

private def cert_11 : ExactCertTree :=
  (.sp 3 (.tm2 0 1 0 0 false true) (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)))
private theorem ok_11 : verifyExactTree ⟨537600,76800,844800,76800,384000,76800,768000,153600⟩ cert_11 = true := rfl

private def cert_12 : ExactCertTree :=
  (.sp 0 (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 0 0 0 1 false true)) (.sp 3 (.lf 269 217 538 0 0 0 (-348129) (449974) (-53107) (165897)) (.tm2 1 0 0 0 false true)))
private theorem ok_12 : verifyExactTree ⟨460800,153600,844800,76800,537600,76800,768000,153600⟩ cert_12 = true := rfl

private def cert_13 : ExactCertTree :=
  (.sp 2 (.tm2 0 0 1 0 false true) (.tm2 0 0 1 0 false true))
private theorem ok_13 : verifyExactTree ⟨460800,153600,652800,38400,153600,153600,998400,76800⟩ cert_13 = true := rfl

private def cert_14 : ExactCertTree :=
  (.sp 2 (.tm2 0 0 1 0 false true) (.sp 2 (.tm2 0 0 1 0 false true) (.sp 1 (.tm2 0 0 1 0 false true) (.sp 2 (.tm2 0 0 1 0 false true) (.tm2 0 0 1 0 false true)))))
private theorem ok_14 : verifyExactTree ⟨460800,153600,652800,38400,153600,153600,1152000,76800⟩ cert_14 = true := rfl

private def cert_15 : ExactCertTree :=
  (.sp 3 (.tm2 0 0 1 0 false true) (.sp 1 (.sp 2 (.lf 143 0 0 0 881 0 (-209050) (9934) (-1093016) (841456)) (.tm2 0 0 1 0 false true)) (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true))))
private theorem ok_15 : verifyExactTree ⟨460800,153600,729600,38400,76800,76800,1075200,153600⟩ cert_15 = true := rfl

private def cert_16 : ExactCertTree :=
  (.sp 0 (.tm2 0 0 1 0 false true) (.tm2 0 0 1 0 false true))
private theorem ok_16 : verifyExactTree ⟨460800,153600,729600,38400,230400,76800,998400,76800⟩ cert_16 = true := rfl

private def cert_17 : ExactCertTree :=
  (.sp 2 (.sp 0 (.tm2 0 0 1 0 false true) (.tm2 2 0 1 0 false true)) (.sp 3 (.tm2 1 0 1 0 false true) (.sp 0 (.tm2 0 0 1 0 false true) .sym)))
private theorem ok_17 : verifyExactTree ⟨460800,153600,729600,38400,230400,76800,1152000,76800⟩ cert_17 = true := rfl

private def cert_18 : ExactCertTree :=
  (.sp 0 (.tm2 0 0 0 1 false true) (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)))
private theorem ok_18 : verifyExactTree ⟨460800,153600,844800,76800,76800,76800,998400,76800⟩ cert_18 = true := rfl

private def cert_19 : ExactCertTree :=
  (.sp 3 (.sp 0 (.tm2 1 0 0 0 false true) (.sp 1 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true))) (.sp 0 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)))
private theorem ok_19 : verifyExactTree ⟨460800,153600,844800,76800,230400,76800,998400,76800⟩ cert_19 = true := rfl

private def cert_20 : ExactCertTree :=
  (.sp 2 (.sp 2 (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.sp 0 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true))) (.sp 0 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)))
private theorem ok_20 : verifyExactTree ⟨460800,153600,844800,76800,76800,76800,1113600,38400⟩ cert_20 = true := rfl

private def cert_21 : ExactCertTree :=
  (.sp 2 (.sp 0 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.sp 0 (.tm2 1 0 0 0 false true) .sym))
private theorem ok_21 : verifyExactTree ⟨460800,153600,844800,76800,230400,76800,1113600,38400⟩ cert_21 = true := rfl

private def cert_22 : ExactCertTree :=
  (.sp 2 (.sp 0 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.sp 0 (.sp 0 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) .sym))
private theorem ok_22 : verifyExactTree ⟨460800,153600,806400,38400,153600,153600,1190400,38400⟩ cert_22 = true := rfl

private def cert_23 : ExactCertTree :=
  (.sp 2 (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.sp 0 (.tm2 1 0 0 0 false true) .sym))
private theorem ok_23 : verifyExactTree ⟨460800,153600,883200,38400,153600,153600,1190400,38400⟩ cert_23 = true := rfl

private def cert_24 : ExactCertTree :=
  (.sp 0 (.sp 2 (.tm2 0 0 1 0 false true) (.tm2 0 0 0 1 false true)) (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 0 0 1 0 false true)))
private theorem ok_24 : verifyExactTree ⟨460800,153600,691200,76800,384000,76800,998400,76800⟩ cert_24 = true := rfl

private def cert_25 : ExactCertTree :=
  (.sp 0 (.sp 3 (.tm2 0 0 0 1 false true) (.tm2 0 1 0 0 false true)) (.sp 3 (.sp 0 (.tm2 1 0 0 0 false true) .sym) .sym))
private theorem ok_25 : verifyExactTree ⟨460800,153600,844800,76800,384000,76800,998400,76800⟩ cert_25 = true := rfl

private def cert_26 : ExactCertTree :=
  (.sp 1 (.sp 0 (.sp 1 (.tm2 0 0 0 1 false true) (.tm2 0 0 0 1 false true)) (.sp 3 (.tm2 1 0 0 0 false true) .sym)) (.sp 0 (.sp 2 (.tm2 0 1 0 0 false true) .sym) .sym))
private theorem ok_26 : verifyExactTree ⟨460800,153600,768000,153600,537600,76800,998400,76800⟩ cert_26 = true := rfl

private def cert_27 : ExactCertTree :=
  (.sp 2 (.sp 1 (.sp 0 (.sp 2 (.tm2 0 0 1 0 false true) (.sp 1 (.tm2 0 0 1 0 false true) (.tm2 0 0 1 0 false true))) (.sp 2 (.sp 0 (.tm2 0 0 1 0 false true) .sym) .sym)) (.sp 0 (.sp 2 (.tm2 1 0 0 0 false true) .sym) .sym)) (.sp 1 (.sp 0 (.sp 1 (.tm2 0 0 0 1 false true) .sym) .sym) .sym))
private theorem ok_27 : verifyExactTree ⟨460800,153600,768000,153600,460800,153600,1113600,38400⟩ cert_27 = true := rfl

private def cert_28 : ExactCertTree :=
  (.sp 2 (.sp 0 (.sp 1 (.sp 1 (.sp 2 (.tm2 0 0 1 0 false true) (.sp 0 (.tm2 0 0 1 0 false true) .sym)) (.sp 1 (.sp 2 (.sp 3 (.tm2 0 0 1 0 false true) .sym) .sym) .sym)) .sym) .sym) .sym)
private theorem ok_28 : verifyExactTree ⟨460800,153600,768000,153600,460800,153600,1190400,38400⟩ cert_28 = true := rfl

theorem cover_part4 (d : JointDist) (hv : jdValid d)
    (hbv : (⟨460800,153600,768000,153600,307200,307200,614400,614400⟩ : Box4).valid) (hin : (⟨460800,153600,768000,153600,307200,307200,614400,614400⟩ : Box4).inBox d)
    (hs01 : jdS0 d ≤ jdS1 d) (hsum : jdS0 d + jdS1 d ≤ 2 * d.D) :
    HasCycleGe2Sqrt3Sub1 d := by
  obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hbv hin 307200 rfl rfl
  cases hcov with
  | inl hinl =>
    obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 153600 rfl rfl
    cases hcov with
    | inl hinl =>
      exact verifyExactTree_sound cert_0 _ d hv hvl hinl hs01 hsum ok_0
    | inr hinr =>
      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 153600 rfl rfl
      cases hcov with
      | inl hinl =>
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 76800 rfl rfl
        cases hcov with
        | inl hinl =>
          exact verifyExactTree_sound cert_1 _ d hv hvl hinl hs01 hsum ok_1
        | inr hinr =>
          exact verifyExactTree_sound cert_2 _ d hv hvr hinr hs01 hsum ok_2
      | inr hinr =>
        exact verifyExactTree_sound cert_3 _ d hv hvr hinr hs01 hsum ok_3
  | inr hinr =>
    obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 153600 rfl rfl
    cases hcov with
    | inl hinl =>
      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 153600 rfl rfl
      cases hcov with
      | inl hinl =>
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 76800 rfl rfl
        cases hcov with
        | inl hinl =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 76800 rfl rfl
          cases hcov with
          | inl hinl =>
            exact verifyExactTree_sound cert_4 _ d hv hvl hinl hs01 hsum ok_4
          | inr hinr =>
            exact verifyExactTree_sound cert_5 _ d hv hvr hinr hs01 hsum ok_5
        | inr hinr =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 76800 rfl rfl
          cases hcov with
          | inl hinl =>
            exact verifyExactTree_sound cert_6 _ d hv hvl hinl hs01 hsum ok_6
          | inr hinr =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 76800 rfl rfl
            cases hcov with
            | inl hinl =>
              exact verifyExactTree_sound cert_7 _ d hv hvl hinl hs01 hsum ok_7
            | inr hinr =>
              exact verifyExactTree_sound cert_8 _ d hv hvr hinr hs01 hsum ok_8
      | inr hinr =>
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvr hinr 76800 rfl rfl
        cases hcov with
        | inl hinl =>
          exact verifyExactTree_sound cert_9 _ d hv hvl hinl hs01 hsum ok_9
        | inr hinr =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 76800 rfl rfl
          cases hcov with
          | inl hinl =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 76800 rfl rfl
            cases hcov with
            | inl hinl =>
              exact verifyExactTree_sound cert_10 _ d hv hvl hinl hs01 hsum ok_10
            | inr hinr =>
              exact verifyExactTree_sound cert_11 _ d hv hvr hinr hs01 hsum ok_11
          | inr hinr =>
            exact verifyExactTree_sound cert_12 _ d hv hvr hinr hs01 hsum ok_12
    | inr hinr =>
      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 153600 rfl rfl
      cases hcov with
      | inl hinl =>
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 76800 rfl rfl
        cases hcov with
        | inl hinl =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 38400 rfl rfl
          cases hcov with
          | inl hinl =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 76800 rfl rfl
            cases hcov with
            | inl hinl =>
              exact verifyExactTree_sound cert_13 _ d hv hvl hinl hs01 hsum ok_13
            | inr hinr =>
              exact verifyExactTree_sound cert_14 _ d hv hvr hinr hs01 hsum ok_14
          | inr hinr =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 76800 rfl rfl
            cases hcov with
            | inl hinl =>
              exact verifyExactTree_sound cert_15 _ d hv hvl hinl hs01 hsum ok_15
            | inr hinr =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 76800 rfl rfl
              cases hcov with
              | inl hinl =>
                exact verifyExactTree_sound cert_16 _ d hv hvl hinl hs01 hsum ok_16
              | inr hinr =>
                exact verifyExactTree_sound cert_17 _ d hv hvr hinr hs01 hsum ok_17
        | inr hinr =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 76800 rfl rfl
          cases hcov with
          | inl hinl =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 76800 rfl rfl
            cases hcov with
            | inl hinl =>
              exact verifyExactTree_sound cert_18 _ d hv hvl hinl hs01 hsum ok_18
            | inr hinr =>
              exact verifyExactTree_sound cert_19 _ d hv hvr hinr hs01 hsum ok_19
          | inr hinr =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 38400 rfl rfl
            cases hcov with
            | inl hinl =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 76800 rfl rfl
              cases hcov with
              | inl hinl =>
                exact verifyExactTree_sound cert_20 _ d hv hvl hinl hs01 hsum ok_20
              | inr hinr =>
                exact verifyExactTree_sound cert_21 _ d hv hvr hinr hs01 hsum ok_21
            | inr hinr =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvr hinr 38400 rfl rfl
              cases hcov with
              | inl hinl =>
                exact verifyExactTree_sound cert_22 _ d hv hvl hinl hs01 hsum ok_22
              | inr hinr =>
                exact verifyExactTree_sound cert_23 _ d hv hvr hinr hs01 hsum ok_23
      | inr hinr =>
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 76800 rfl rfl
        cases hcov with
        | inl hinl =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 76800 rfl rfl
          cases hcov with
          | inl hinl =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 76800 rfl rfl
            cases hcov with
            | inl hinl =>
              exact verifyExactTree_sound cert_24 _ d hv hvl hinl hs01 hsum ok_24
            | inr hinr =>
              exact verifyExactTree_sound cert_25 _ d hv hvr hinr hs01 hsum ok_25
          | inr hinr =>
            exact verifyExactTree_sound cert_26 _ d hv hvr hinr hs01 hsum ok_26
        | inr hinr =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 38400 rfl rfl
          cases hcov with
          | inl hinl =>
            exact verifyExactTree_sound cert_27 _ d hv hvl hinl hs01 hsum ok_27
          | inr hinr =>
            exact verifyExactTree_sound cert_28 _ d hv hvr hinr hs01 hsum ok_28

end Track1ExactCert4
