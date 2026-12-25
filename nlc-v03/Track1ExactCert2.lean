/-
  Track1ExactCert2.lean — Exact 2√3 - 1 Certificate Partition #2
  (37 independent kernel `rfl` chunks, 90 TM2 stage evals; 0 axioms on Lean 4.16.0 & 4.33.1)
-/
import Track1ExactLowerBound
import Track1RandomLowerBound
import Track1RandomPareto

namespace Track1ExactCert2
open Track1RandomPareto
open Track1RandomLowerBound
open Track1ExactLowerBound

private def cert_0 : ExactCertTree :=
  (.sp 3 (.sp 2 (.tm2 1 0 0 0 false true) (.sp 1 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true))) (.sp 0 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)))
private theorem ok_0 : verifyExactTree ⟨76800,76800,691200,76800,153600,153600,691200,76800⟩ cert_0 = true := rfl

private def cert_1 : ExactCertTree :=
  (.sp 0 (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.tm2 1 0 0 0 false true))
private theorem ok_1 : verifyExactTree ⟨76800,76800,691200,76800,384000,76800,652800,38400⟩ cert_1 = true := rfl

private def cert_2 : ExactCertTree :=
  (.sp 0 (.sp 0 (.sp 2 (.sp 1 (.lf 319 319 386 0 0 0 (-1059923) (0) (-452026) (-607897)) (.tm2 1 0 0 0 false true)) (.sp 1 (.lf 314 314 396 0 0 0 (-1145963) (45290) (-507004) (-551679)) (.lf 164 338 0 522 0 0 (-1192264) (70390) (-240601) (-747946)))) (.tm2 1 0 0 0 false true)) (.tm2 1 0 0 0 false true))
private theorem ok_2 : verifyExactTree ⟨76800,76800,691200,76800,537600,76800,652800,38400⟩ cert_2 = true := rfl

private def cert_3 : ExactCertTree :=
  (.sp 1 (.tm2 0 0 1 0 false true) (.tm2 2 0 1 0 false true))
private theorem ok_3 : verifyExactTree ⟨38400,38400,691200,76800,384000,76800,729600,38400⟩ cert_3 = true := rfl

private def cert_4 : ExactCertTree :=
  (.tm2 0 0 1 0 false true)
private theorem ok_4 : verifyExactTree ⟨19200,19200,652800,38400,499200,38400,729600,38400⟩ cert_4 = true := rfl

private def cert_5 : ExactCertTree :=
  (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true))
private theorem ok_5 : verifyExactTree ⟨19200,19200,729600,38400,480000,19200,729600,38400⟩ cert_5 = true := rfl

private def cert_6 : ExactCertTree :=
  (.tm2 0 0 1 0 false true)
private theorem ok_6 : verifyExactTree ⟨9600,9600,710400,19200,518400,19200,729600,38400⟩ cert_6 = true := rfl

private def cert_7 : ExactCertTree :=
  (.sp 3 (.lf 316 236 472 0 0 0 (-1168497) (373814) (-684687) (-9195)) (.tm2 1 0 0 0 false true))
private theorem ok_7 : verifyExactTree ⟨9600,9600,748800,19200,508800,9600,729600,38400⟩ cert_7 = true := rfl

private def cert_8 : ExactCertTree :=
  (.lf 314 237 473 0 0 0 (-1209393) (382597) (-672798) (5852))
private theorem ok_8 : verifyExactTree ⟨9600,9600,748800,19200,528000,9600,710400,19200⟩ cert_8 = true := rfl

private def cert_9 : ExactCertTree :=
  (.tm2 1 0 0 0 false true)
private theorem ok_9 : verifyExactTree ⟨9600,9600,748800,19200,528000,9600,739200,9600⟩ cert_9 = true := rfl

private def cert_10 : ExactCertTree :=
  (.tm2 0 0 1 0 false true)
private theorem ok_10 : verifyExactTree ⟨9600,9600,739200,9600,528000,9600,758400,9600⟩ cert_10 = true := rfl

private def cert_11 : ExactCertTree :=
  (.sp 0 (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 2 1 1 0 false true)) (.tm2 1 0 0 0 false true))
private theorem ok_11 : verifyExactTree ⟨4800,4800,758400,9600,523200,4800,758400,9600⟩ cert_11 = true := rfl

private def cert_12 : ExactCertTree :=
  (.tm2 2 0 0 1 false true)
private theorem ok_12 : verifyExactTree ⟨4800,4800,753600,4800,532800,4800,758400,9600⟩ cert_12 = true := rfl

private def cert_13 : ExactCertTree :=
  (.sp 0 (.sp 3 (.lf 317 236 471 0 0 0 (-1087149) (392507) (-694642) (0)) (.tm2 4 2 1 1 false true)) (.tm2 1 0 0 0 false true))
private theorem ok_13 : verifyExactTree ⟨4800,4800,763200,4800,532800,4800,758400,9600⟩ cert_13 = true := rfl

private def cert_14 : ExactCertTree :=
  (.tm2 1 0 0 0 false true)
private theorem ok_14 : verifyExactTree ⟨14400,4800,758400,9600,528000,9600,758400,9600⟩ cert_14 = true := rfl

private def cert_15 : ExactCertTree :=
  (.tm2 1 0 0 0 false true)
private theorem ok_15 : verifyExactTree ⟨28800,9600,729600,38400,518400,19200,729600,38400⟩ cert_15 = true := rfl

private def cert_16 : ExactCertTree :=
  (.tm2 0 0 1 0 false true)
private theorem ok_16 : verifyExactTree ⟨19200,19200,652800,38400,576000,38400,729600,38400⟩ cert_16 = true := rfl

private def cert_17 : ExactCertTree :=
  (.sp 0 (.sp 1 (.tm2 1 0 0 0 false true) (.lf 106 230 0 688 0 0 (-984094) (555613) (-338719) (-6829))) (.lf 102 231 0 691 0 0 (-975551) (518200) (-300150) (-19373)))
private theorem ok_17 : verifyExactTree ⟨19200,19200,729600,38400,556800,19200,710400,19200⟩ cert_17 = true := rfl

private def cert_18 : ExactCertTree :=
  (.sp 1 (.tm2 0 0 1 0 false true) (.sp 0 (.sp 1 (.sp 2 (.tm2 0 1 1 0 false true) (.lf 108 229 0 687 0 0 (-988617) (534964) (-343220) (1471))) (.tm2 0 1 0 0 false true)) (.tm2 1 0 0 0 false true)))
private theorem ok_18 : verifyExactTree ⟨19200,19200,729600,38400,556800,19200,748800,19200⟩ cert_18 = true := rfl

private def cert_19 : ExactCertTree :=
  (.tm2 0 1 0 0 false true)
private theorem ok_19 : verifyExactTree ⟨19200,19200,729600,38400,595200,19200,729600,38400⟩ cert_19 = true := rfl

private def cert_20 : ExactCertTree :=
  (.sp 1 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true))
private theorem ok_20 : verifyExactTree ⟨57600,19200,691200,76800,537600,76800,729600,38400⟩ cert_20 = true := rfl

private def cert_21 : ExactCertTree :=
  (.sp 1 (.tm2 0 0 1 0 false true) (.sp 3 (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.tm2 0 0 1 0 false true)))
private theorem ok_21 : verifyExactTree ⟨115200,38400,691200,76800,460800,153600,729600,38400⟩ cert_21 = true := rfl

private def cert_22 : ExactCertTree :=
  (.sp 0 (.sp 2 (.tm2 0 0 1 0 false true) (.sp 2 (.tm2 0 0 1 0 false true) (.tm2 0 0 1 1 false true))) (.sp 2 (.tm2 0 0 1 0 false true) (.tm2 0 0 1 0 false true)))
private theorem ok_22 : verifyExactTree ⟨76800,76800,652800,38400,307200,307200,844800,76800⟩ cert_22 = true := rfl

private def cert_23 : ExactCertTree :=
  (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 0 0 1 0 false true))
private theorem ok_23 : verifyExactTree ⟨76800,76800,729600,38400,153600,153600,844800,76800⟩ cert_23 = true := rfl

private def cert_24 : ExactCertTree :=
  (.sp 0 (.sp 0 (.sp 1 (.tm2 0 0 1 0 false true) (.sp 3 (.tm2 0 0 1 0 false true) (.tm2 0 0 1 0 false true))) (.tm2 0 0 1 0 false true)) (.tm2 0 0 1 0 false true))
private theorem ok_24 : verifyExactTree ⟨76800,76800,729600,38400,384000,76800,844800,76800⟩ cert_24 = true := rfl

private def cert_25 : ExactCertTree :=
  (.tm2 0 0 1 0 false true)
private theorem ok_25 : verifyExactTree ⟨19200,19200,729600,38400,480000,19200,787200,19200⟩ cert_25 = true := rfl

private def cert_26 : ExactCertTree :=
  (.tm2 0 0 1 0 false true)
private theorem ok_26 : verifyExactTree ⟨19200,19200,710400,19200,518400,19200,787200,19200⟩ cert_26 = true := rfl

private def cert_27 : ExactCertTree :=
  (.tm2 0 0 1 0 false true)
private theorem ok_27 : verifyExactTree ⟨19200,19200,748800,19200,508800,9600,787200,19200⟩ cert_27 = true := rfl

private def cert_28 : ExactCertTree :=
  (.sp 1 (.tm2 0 0 1 0 false true) (.sp 0 (.sp 2 (.sp 3 (.tm2 2 0 0 1 false true) (.tm2 0 0 1 0 false true)) (.tm2 0 0 0 1 false true)) (.tm2 0 0 1 0 false true)))
private theorem ok_28 : verifyExactTree ⟨9600,9600,748800,19200,528000,9600,787200,19200⟩ cert_28 = true := rfl

private def cert_29 : ExactCertTree :=
  (.tm2 0 1 0 0 false true)
private theorem ok_29 : verifyExactTree ⟨28800,9600,748800,19200,528000,9600,787200,19200⟩ cert_29 = true := rfl

private def cert_30 : ExactCertTree :=
  (.tm2 0 0 1 1 false true)
private theorem ok_30 : verifyExactTree ⟨19200,19200,729600,38400,499200,38400,825600,19200⟩ cert_30 = true := rfl

private def cert_31 : ExactCertTree :=
  (.tm2 0 0 1 0 false true)
private theorem ok_31 : verifyExactTree ⟨57600,19200,729600,38400,499200,38400,806400,38400⟩ cert_31 = true := rfl

private def cert_32 : ExactCertTree :=
  (.tm2 0 0 0 1 false true)
private theorem ok_32 : verifyExactTree ⟨38400,38400,729600,38400,499200,38400,883200,38400⟩ cert_32 = true := rfl

private def cert_33 : ExactCertTree :=
  (.tm2 0 0 1 0 false true)
private theorem ok_33 : verifyExactTree ⟨115200,38400,729600,38400,499200,38400,844800,76800⟩ cert_33 = true := rfl

private def cert_34 : ExactCertTree :=
  (.sp 0 (.sp 2 (.sp 3 (.sp 1 (.tm2 0 0 0 1 false true) (.tm2 0 0 0 1 false true)) (.tm2 0 0 0 1 false true)) (.tm2 0 0 0 1 false true)) (.tm2 0 1 0 0 false true))
private theorem ok_34 : verifyExactTree ⟨76800,76800,729600,38400,576000,38400,844800,76800⟩ cert_34 = true := rfl

private def cert_35 : ExactCertTree :=
  (.sp 2 (.sp 3 (.tm2 0 0 1 0 false true) (.tm2 0 0 1 0 false true)) (.sp 2 (.tm2 0 0 0 1 false true) (.tm2 0 0 0 1 false true)))
private theorem ok_35 : verifyExactTree ⟨76800,76800,652800,38400,307200,307200,1075200,153600⟩ cert_35 = true := rfl

private def cert_36 : ExactCertTree :=
  (.sp 2 (.sp 3 (.sp 2 (.lf 256 0 0 0 768 0 (-851368) (627894) (-845691) (669342)) (.tm2 0 0 1 0 false true)) (.tm2 0 0 0 1 false true)) (.sp 3 (.tm2 0 0 0 1 false true) (.tm2 0 0 0 1 false true)))
private theorem ok_36 : verifyExactTree ⟨76800,76800,729600,38400,307200,307200,1075200,153600⟩ cert_36 = true := rfl

theorem cover_part2 (d : JointDist) (hv : jdValid d)
    (hbv : (⟨76800,76800,691200,76800,307200,307200,921600,307200⟩ : Box4).valid) (hin : (⟨76800,76800,691200,76800,307200,307200,921600,307200⟩ : Box4).inBox d)
    (hs01 : jdS0 d ≤ jdS1 d) (hsum : jdS0 d + jdS1 d ≤ 2 * d.D) :
    HasCycleGe2Sqrt3Sub1 d := by
  obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hbv hin 153600 rfl rfl
  cases hcov with
  | inl hinl =>
    obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 76800 rfl rfl
    cases hcov with
    | inl hinl =>
      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 153600 rfl rfl
      cases hcov with
      | inl hinl =>
        exact verifyExactTree_sound cert_0 _ d hv hvl hinl hs01 hsum ok_0
      | inr hinr =>
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 38400 rfl rfl
        cases hcov with
        | inl hinl =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 76800 rfl rfl
          cases hcov with
          | inl hinl =>
            exact verifyExactTree_sound cert_1 _ d hv hvl hinl hs01 hsum ok_1
          | inr hinr =>
            exact verifyExactTree_sound cert_2 _ d hv hvr hinr hs01 hsum ok_2
        | inr hinr =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 38400 rfl rfl
          cases hcov with
          | inl hinl =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 76800 rfl rfl
            cases hcov with
            | inl hinl =>
              exact verifyExactTree_sound cert_3 _ d hv hvl hinl hs01 hsum ok_3
            | inr hinr =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 19200 rfl rfl
              cases hcov with
              | inl hinl =>
                obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 38400 rfl rfl
                cases hcov with
                | inl hinl =>
                  obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 38400 rfl rfl
                  cases hcov with
                  | inl hinl =>
                    exact verifyExactTree_sound cert_4 _ d hv hvl hinl hs01 hsum ok_4
                  | inr hinr =>
                    obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 19200 rfl rfl
                    cases hcov with
                    | inl hinl =>
                      exact verifyExactTree_sound cert_5 _ d hv hvl hinl hs01 hsum ok_5
                    | inr hinr =>
                      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 9600 rfl rfl
                      cases hcov with
                      | inl hinl =>
                        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 19200 rfl rfl
                        cases hcov with
                        | inl hinl =>
                          exact verifyExactTree_sound cert_6 _ d hv hvl hinl hs01 hsum ok_6
                        | inr hinr =>
                          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 9600 rfl rfl
                          cases hcov with
                          | inl hinl =>
                            exact verifyExactTree_sound cert_7 _ d hv hvl hinl hs01 hsum ok_7
                          | inr hinr =>
                            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 19200 rfl rfl
                            cases hcov with
                            | inl hinl =>
                              exact verifyExactTree_sound cert_8 _ d hv hvl hinl hs01 hsum ok_8
                            | inr hinr =>
                              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 9600 rfl rfl
                              cases hcov with
                              | inl hinl =>
                                exact verifyExactTree_sound cert_9 _ d hv hvl hinl hs01 hsum ok_9
                              | inr hinr =>
                                obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvr hinr 9600 rfl rfl
                                cases hcov with
                                | inl hinl =>
                                  exact verifyExactTree_sound cert_10 _ d hv hvl hinl hs01 hsum ok_10
                                | inr hinr =>
                                  obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 4800 rfl rfl
                                  cases hcov with
                                  | inl hinl =>
                                    obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 4800 rfl rfl
                                    cases hcov with
                                    | inl hinl =>
                                      exact verifyExactTree_sound cert_11 _ d hv hvl hinl hs01 hsum ok_11
                                    | inr hinr =>
                                      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvr hinr 4800 rfl rfl
                                      cases hcov with
                                      | inl hinl =>
                                        exact verifyExactTree_sound cert_12 _ d hv hvl hinl hs01 hsum ok_12
                                      | inr hinr =>
                                        exact verifyExactTree_sound cert_13 _ d hv hvr hinr hs01 hsum ok_13
                                  | inr hinr =>
                                    exact verifyExactTree_sound cert_14 _ d hv hvr hinr hs01 hsum ok_14
                      | inr hinr =>
                        exact verifyExactTree_sound cert_15 _ d hv hvr hinr hs01 hsum ok_15
                | inr hinr =>
                  obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvr hinr 38400 rfl rfl
                  cases hcov with
                  | inl hinl =>
                    exact verifyExactTree_sound cert_16 _ d hv hvl hinl hs01 hsum ok_16
                  | inr hinr =>
                    obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 19200 rfl rfl
                    cases hcov with
                    | inl hinl =>
                      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 19200 rfl rfl
                      cases hcov with
                      | inl hinl =>
                        exact verifyExactTree_sound cert_17 _ d hv hvl hinl hs01 hsum ok_17
                      | inr hinr =>
                        exact verifyExactTree_sound cert_18 _ d hv hvr hinr hs01 hsum ok_18
                    | inr hinr =>
                      exact verifyExactTree_sound cert_19 _ d hv hvr hinr hs01 hsum ok_19
              | inr hinr =>
                exact verifyExactTree_sound cert_20 _ d hv hvr hinr hs01 hsum ok_20
          | inr hinr =>
            exact verifyExactTree_sound cert_21 _ d hv hvr hinr hs01 hsum ok_21
    | inr hinr =>
      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvr hinr 38400 rfl rfl
      cases hcov with
      | inl hinl =>
        exact verifyExactTree_sound cert_22 _ d hv hvl hinl hs01 hsum ok_22
      | inr hinr =>
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 153600 rfl rfl
        cases hcov with
        | inl hinl =>
          exact verifyExactTree_sound cert_23 _ d hv hvl hinl hs01 hsum ok_23
        | inr hinr =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 76800 rfl rfl
          cases hcov with
          | inl hinl =>
            exact verifyExactTree_sound cert_24 _ d hv hvl hinl hs01 hsum ok_24
          | inr hinr =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 38400 rfl rfl
            cases hcov with
            | inl hinl =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 38400 rfl rfl
              cases hcov with
              | inl hinl =>
                obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 38400 rfl rfl
                cases hcov with
                | inl hinl =>
                  obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 19200 rfl rfl
                  cases hcov with
                  | inl hinl =>
                    obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 19200 rfl rfl
                    cases hcov with
                    | inl hinl =>
                      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 19200 rfl rfl
                      cases hcov with
                      | inl hinl =>
                        exact verifyExactTree_sound cert_25 _ d hv hvl hinl hs01 hsum ok_25
                      | inr hinr =>
                        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvr hinr 19200 rfl rfl
                        cases hcov with
                        | inl hinl =>
                          exact verifyExactTree_sound cert_26 _ d hv hvl hinl hs01 hsum ok_26
                        | inr hinr =>
                          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 9600 rfl rfl
                          cases hcov with
                          | inl hinl =>
                            exact verifyExactTree_sound cert_27 _ d hv hvl hinl hs01 hsum ok_27
                          | inr hinr =>
                            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 9600 rfl rfl
                            cases hcov with
                            | inl hinl =>
                              exact verifyExactTree_sound cert_28 _ d hv hvl hinl hs01 hsum ok_28
                            | inr hinr =>
                              exact verifyExactTree_sound cert_29 _ d hv hvr hinr hs01 hsum ok_29
                    | inr hinr =>
                      exact verifyExactTree_sound cert_30 _ d hv hvr hinr hs01 hsum ok_30
                  | inr hinr =>
                    exact verifyExactTree_sound cert_31 _ d hv hvr hinr hs01 hsum ok_31
                | inr hinr =>
                  exact verifyExactTree_sound cert_32 _ d hv hvr hinr hs01 hsum ok_32
              | inr hinr =>
                exact verifyExactTree_sound cert_33 _ d hv hvr hinr hs01 hsum ok_33
            | inr hinr =>
              exact verifyExactTree_sound cert_34 _ d hv hvr hinr hs01 hsum ok_34
  | inr hinr =>
    obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvr hinr 38400 rfl rfl
    cases hcov with
    | inl hinl =>
      exact verifyExactTree_sound cert_35 _ d hv hvl hinl hs01 hsum ok_35
    | inr hinr =>
      exact verifyExactTree_sound cert_36 _ d hv hvr hinr hs01 hsum ok_36

end Track1ExactCert2
