/-
  Track1ExactCert1.lean — Exact 2√3 - 1 Certificate Partition #1
  (63 independent kernel `rfl` chunks, 196 TM2 stage evals; 0 axioms on Lean 4.16.0 & 4.33.1)
-/
import Track1ExactLowerBound
import Track1RandomLowerBound
import Track1RandomPareto

namespace Track1ExactCert1
open Track1RandomPareto
open Track1RandomLowerBound
open Track1ExactLowerBound

private def cert_0 : ExactCertTree :=
  (.sp 1 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true))
private theorem ok_0 : verifyExactTree ⟨38400,38400,844800,76800,153600,153600,652800,38400⟩ cert_0 = true := rfl

private def cert_1 : ExactCertTree :=
  (.tm2 1 0 0 0 false true)
private theorem ok_1 : verifyExactTree ⟨38400,38400,844800,76800,384000,76800,652800,38400⟩ cert_1 = true := rfl

private def cert_2 : ExactCertTree :=
  (.sp 3 (.sp 0 (.sp 2 (.tm2 1 0 0 0 false true) (.lf 170 341 0 513 0 0 (-1189352) (78533) (-252815) (-776214))) (.tm2 1 0 0 0 false true)) (.sp 0 (.sp 2 (.tm2 1 0 0 0 false true) (.lf 101 231 0 692 0 0 (-960557) (525052) (-353437) (-5106))) (.tm2 1 0 0 0 false true)))
private theorem ok_2 : verifyExactTree ⟨38400,38400,806400,38400,537600,76800,652800,38400⟩ cert_2 = true := rfl

private def cert_3 : ExactCertTree :=
  (.sp 0 (.sp 2 (.tm2 1 0 0 0 false true) (.lf 102 231 0 691 0 0 (-1052402) (565307) (-356152) (10726))) (.tm2 1 0 0 0 false true))
private theorem ok_3 : verifyExactTree ⟨38400,38400,883200,38400,537600,76800,652800,38400⟩ cert_3 = true := rfl

private def cert_4 : ExactCertTree :=
  (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true))
private theorem ok_4 : verifyExactTree ⟨38400,38400,844800,76800,153600,153600,729600,38400⟩ cert_4 = true := rfl

private def cert_5 : ExactCertTree :=
  (.tm2 1 0 0 0 false true)
private theorem ok_5 : verifyExactTree ⟨19200,19200,806400,38400,384000,76800,729600,38400⟩ cert_5 = true := rfl

private def cert_6 : ExactCertTree :=
  (.sp 2 (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 2 1 0 0 false true)) (.sp 2 (.tm2 0 1 0 0 false true) (.lf 102 230 0 692 0 0 (-1014424) (532313) (-338130) (6204))))
private theorem ok_6 : verifyExactTree ⟨19200,19200,806400,38400,537600,76800,710400,19200⟩ cert_6 = true := rfl

private def cert_7 : ExactCertTree :=
  (.tm2 1 0 0 0 false true)
private theorem ok_7 : verifyExactTree ⟨9600,9600,806400,38400,480000,19200,748800,19200⟩ cert_7 = true := rfl

private def cert_8 : ExactCertTree :=
  (.tm2 1 0 0 0 false true)
private theorem ok_8 : verifyExactTree ⟨9600,9600,787200,19200,508800,9600,748800,19200⟩ cert_8 = true := rfl

private def cert_9 : ExactCertTree :=
  (.sp 3 (.tm2 1 0 0 0 false true) (.sp 1 (.sp 0 (.tm2 2 1 0 0 false true) (.tm2 1 0 0 0 false true)) (.tm2 1 1 0 0 false true)))
private theorem ok_9 : verifyExactTree ⟨9600,9600,787200,19200,523200,4800,748800,19200⟩ cert_9 = true := rfl

private def cert_10 : ExactCertTree :=
  (.sp 1 (.sp 0 (.tm2 1 2 0 0 false true) (.tm2 1 0 0 0 false true)) (.tm2 0 1 0 0 false true))
private theorem ok_10 : verifyExactTree ⟨9600,9600,787200,19200,532800,4800,748800,19200⟩ cert_10 = true := rfl

private def cert_11 : ExactCertTree :=
  (.tm2 1 1 0 0 false true)
private theorem ok_11 : verifyExactTree ⟨9600,9600,825600,19200,518400,19200,748800,19200⟩ cert_11 = true := rfl

private def cert_12 : ExactCertTree :=
  (.tm2 1 0 0 0 false true)
private theorem ok_12 : verifyExactTree ⟨28800,9600,806400,38400,499200,38400,748800,19200⟩ cert_12 = true := rfl

private def cert_13 : ExactCertTree :=
  (.tm2 0 1 0 0 false true)
private theorem ok_13 : verifyExactTree ⟨19200,19200,806400,38400,576000,38400,748800,19200⟩ cert_13 = true := rfl

private def cert_14 : ExactCertTree :=
  (.sp 2 (.tm2 1 0 0 0 false true) (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 0 1 0 0 false true)))
private theorem ok_14 : verifyExactTree ⟨19200,19200,883200,38400,460800,153600,710400,19200⟩ cert_14 = true := rfl

private def cert_15 : ExactCertTree :=
  (.sp 2 (.tm2 1 0 0 0 false true) (.sp 2 (.tm2 1 1 0 0 false true) (.tm2 0 1 0 0 false true)))
private theorem ok_15 : verifyExactTree ⟨19200,19200,883200,38400,460800,153600,748800,19200⟩ cert_15 = true := rfl

private def cert_16 : ExactCertTree :=
  (.sp 2 (.tm2 1 0 0 0 false true) (.sp 1 (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 0 1 0 0 false true)) (.tm2 1 1 0 0 false true)))
private theorem ok_16 : verifyExactTree ⟨57600,19200,844800,76800,460800,153600,729600,38400⟩ cert_16 = true := rfl

private def cert_17 : ExactCertTree :=
  (.tm2 1 0 0 0 false true)
private theorem ok_17 : verifyExactTree ⟨19200,19200,806400,38400,153600,153600,806400,38400⟩ cert_17 = true := rfl

private def cert_18 : ExactCertTree :=
  (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 1 0 1 0 false true))
private theorem ok_18 : verifyExactTree ⟨19200,19200,806400,38400,384000,76800,806400,38400⟩ cert_18 = true := rfl

private def cert_19 : ExactCertTree :=
  (.tm2 1 0 0 0 false true)
private theorem ok_19 : verifyExactTree ⟨4800,4800,787200,19200,480000,19200,777600,9600⟩ cert_19 = true := rfl

private def cert_20 : ExactCertTree :=
  (.sp 2 (.sp 1 (.sp 2 (.tm2 1 0 0 0 false true) .loc) (.sp 2 (.tm2 1 0 0 0 false true) .loc)) (.sp 2 .loc (.tm2 0 1 0 0 false true)))
private theorem ok_20 : verifyExactTree ⟨4800,4800,777600,9600,518400,19200,777600,9600⟩ cert_20 = true := rfl

private def cert_21 : ExactCertTree :=
  (.tm2 1 0 0 0 false true)
private theorem ok_21 : verifyExactTree ⟨2400,2400,796800,9600,504000,4800,777600,9600⟩ cert_21 = true := rfl

private def cert_22 : ExactCertTree :=
  (.sp 3 (.tm2 1 0 0 0 false true) (.sp 1 (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 1 1 0 0 false true)) (.tm2 1 1 0 0 false true)))
private theorem ok_22 : verifyExactTree ⟨2400,2400,796800,9600,513600,4800,777600,9600⟩ cert_22 = true := rfl

private def cert_23 : ExactCertTree :=
  (.tm2 0 1 0 0 false true)
private theorem ok_23 : verifyExactTree ⟨2400,2400,796800,9600,528000,9600,777600,9600⟩ cert_23 = true := rfl

private def cert_24 : ExactCertTree :=
  (.tm2 1 1 0 0 false true)
private theorem ok_24 : verifyExactTree ⟨7200,2400,796800,9600,518400,19200,777600,9600⟩ cert_24 = true := rfl

private def cert_25 : ExactCertTree :=
  (.sp 0 (.tm2 0 0 1 1 false true) (.tm2 1 0 0 1 false true))
private theorem ok_25 : verifyExactTree ⟨4800,4800,772800,4800,499200,38400,792000,4800⟩ cert_25 = true := rfl

private def cert_26 : ExactCertTree :=
  (.sp 2 (.tm2 1 0 0 0 false true) (.sp 2 (.sp 2 (.tm2 1 0 0 0 false true) (.sp 2 (.tm2 0 0 1 0 false true) (.tm2 0 0 0 1 false true))) (.tm2 0 0 0 1 false true)))
private theorem ok_26 : verifyExactTree ⟨1200,1200,782400,4800,499200,38400,789600,2400⟩ cert_26 = true := rfl

private def cert_27 : ExactCertTree :=
  (.tm2 0 0 1 1 false true)
private theorem ok_27 : verifyExactTree ⟨1200,1200,780000,2400,499200,38400,794400,2400⟩ cert_27 = true := rfl

private def cert_28 : ExactCertTree :=
  (.tm2 0 0 1 1 false true)
private theorem ok_28 : verifyExactTree ⟨1200,1200,783600,1200,499200,38400,793200,1200⟩ cert_28 = true := rfl

private def cert_29 : ExactCertTree :=
  (.sp 0 (.sp 0 (.tm2 0 0 1 1 false true) (.tm2 0 0 1 1 false true)) (.tm2 0 0 1 1 false true))
private theorem ok_29 : verifyExactTree ⟨1200,1200,786000,1200,499200,38400,793200,1200⟩ cert_29 = true := rfl

private def cert_30 : ExactCertTree :=
  (.tm2 0 0 1 1 false true)
private theorem ok_30 : verifyExactTree ⟨1200,1200,784800,2400,499200,38400,795600,1200⟩ cert_30 = true := rfl

private def cert_31 : ExactCertTree :=
  (.tm2 2 0 0 1 false true)
private theorem ok_31 : verifyExactTree ⟨3600,1200,782400,4800,499200,38400,792000,4800⟩ cert_31 = true := rfl

private def cert_32 : ExactCertTree :=
  (.tm2 2 1 0 0 false true)
private theorem ok_32 : verifyExactTree ⟨7200,2400,782400,4800,499200,38400,792000,4800⟩ cert_32 = true := rfl

private def cert_33 : ExactCertTree :=
  (.tm2 0 0 1 1 false true)
private theorem ok_33 : verifyExactTree ⟨4800,4800,777600,9600,499200,38400,801600,4800⟩ cert_33 = true := rfl

private def cert_34 : ExactCertTree :=
  (.tm2 1 0 0 0 false true)
private theorem ok_34 : verifyExactTree ⟨4800,4800,796800,9600,480000,19200,796800,9600⟩ cert_34 = true := rfl

private def cert_35 : ExactCertTree :=
  (.tm2 2 1 1 0 false true)
private theorem ok_35 : verifyExactTree ⟨4800,4800,796800,9600,504000,4800,796800,9600⟩ cert_35 = true := rfl

private def cert_36 : ExactCertTree :=
  (.sp 1 (.tm2 4 2 1 1 false true) (.tm2 0 1 0 0 false true))
private theorem ok_36 : verifyExactTree ⟨4800,4800,796800,9600,511200,2400,796800,9600⟩ cert_36 = true := rfl

private def cert_37 : ExactCertTree :=
  (.sp 1 (.sp 3 (.tm2 0 1 0 1 false true) (.tm2 0 1 0 0 false true)) (.tm2 0 1 0 0 false true))
private theorem ok_37 : verifyExactTree ⟨4800,4800,796800,9600,516000,2400,796800,9600⟩ cert_37 = true := rfl

private def cert_38 : ExactCertTree :=
  (.tm2 0 1 0 0 false true)
private theorem ok_38 : verifyExactTree ⟨4800,4800,796800,9600,528000,9600,796800,9600⟩ cert_38 = true := rfl

private def cert_39 : ExactCertTree :=
  (.tm2 2 0 0 1 false true)
private theorem ok_39 : verifyExactTree ⟨14400,4800,787200,19200,499200,38400,787200,19200⟩ cert_39 = true := rfl

private def cert_40 : ExactCertTree :=
  (.tm2 1 1 0 0 false true)
private theorem ok_40 : verifyExactTree ⟨28800,9600,787200,19200,499200,38400,787200,19200⟩ cert_40 = true := rfl

private def cert_41 : ExactCertTree :=
  (.sp 1 (.sp 3 (.tm2 1 1 0 0 false true) (.tm2 1 1 0 0 false true)) (.tm2 1 1 0 0 false true))
private theorem ok_41 : verifyExactTree ⟨4800,4800,825600,19200,499200,38400,787200,19200⟩ cert_41 = true := rfl

private def cert_42 : ExactCertTree :=
  (.tm2 1 1 0 0 false true)
private theorem ok_42 : verifyExactTree ⟨14400,4800,825600,19200,499200,38400,787200,19200⟩ cert_42 = true := rfl

private def cert_43 : ExactCertTree :=
  (.tm2 1 1 0 0 false true)
private theorem ok_43 : verifyExactTree ⟨28800,9600,825600,19200,499200,38400,787200,19200⟩ cert_43 = true := rfl

private def cert_44 : ExactCertTree :=
  (.sp 0 (.sp 1 (.tm2 0 0 1 0 false true) (.tm2 2 0 1 0 false true)) (.tm2 0 0 1 0 false true))
private theorem ok_44 : verifyExactTree ⟨19200,19200,806400,38400,480000,19200,825600,19200⟩ cert_44 = true := rfl

private def cert_45 : ExactCertTree :=
  (.sp 1 (.sp 3 (.tm2 0 0 0 1 false true) (.tm2 0 0 0 1 false true)) (.sp 2 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true)))
private theorem ok_45 : verifyExactTree ⟨19200,19200,806400,38400,518400,19200,825600,19200⟩ cert_45 = true := rfl

private def cert_46 : ExactCertTree :=
  (.sp 1 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true))
private theorem ok_46 : verifyExactTree ⟨19200,19200,806400,38400,576000,38400,806400,38400⟩ cert_46 = true := rfl

private def cert_47 : ExactCertTree :=
  (.sp 2 (.tm2 1 0 0 0 false true) (.sp 2 (.tm2 1 0 0 0 false true) (.sp 2 (.tm2 1 1 0 0 false true) (.tm2 0 1 0 0 false true))))
private theorem ok_47 : verifyExactTree ⟨57600,19200,806400,38400,307200,307200,806400,38400⟩ cert_47 = true := rfl

private def cert_48 : ExactCertTree :=
  (.sp 2 (.tm2 0 0 1 0 false true) (.sp 0 (.sp 3 (.sp 2 (.tm2 0 0 1 0 false true) (.tm2 0 0 0 1 false true)) (.tm2 0 0 0 1 false true)) (.tm2 0 0 1 1 false true)))
private theorem ok_48 : verifyExactTree ⟨38400,38400,806400,38400,307200,307200,883200,38400⟩ cert_48 = true := rfl

private def cert_49 : ExactCertTree :=
  (.tm2 1 0 0 0 false true)
private theorem ok_49 : verifyExactTree ⟨19200,19200,883200,38400,153600,153600,806400,38400⟩ cert_49 = true := rfl

private def cert_50 : ExactCertTree :=
  (.sp 1 (.sp 0 (.tm2 1 1 0 0 false true) (.tm2 1 1 0 0 false true)) (.tm2 1 1 0 0 false true))
private theorem ok_50 : verifyExactTree ⟨9600,9600,864000,19200,460800,153600,787200,19200⟩ cert_50 = true := rfl

private def cert_51 : ExactCertTree :=
  (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 1 1 0 0 false true))
private theorem ok_51 : verifyExactTree ⟨9600,9600,864000,19200,460800,153600,825600,19200⟩ cert_51 = true := rfl

private def cert_52 : ExactCertTree :=
  (.sp 3 (.tm2 1 1 0 0 false true) (.tm2 1 1 0 0 false true))
private theorem ok_52 : verifyExactTree ⟨9600,9600,902400,19200,460800,153600,806400,38400⟩ cert_52 = true := rfl

private def cert_53 : ExactCertTree :=
  (.sp 1 (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 1 1 0 0 false true)) (.tm2 1 1 0 0 false true))
private theorem ok_53 : verifyExactTree ⟨28800,9600,883200,38400,460800,153600,806400,38400⟩ cert_53 = true := rfl

private def cert_54 : ExactCertTree :=
  (.sp 2 (.tm2 1 0 0 0 false true) (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 0 1 0 0 false true)))
private theorem ok_54 : verifyExactTree ⟨57600,19200,883200,38400,307200,307200,806400,38400⟩ cert_54 = true := rfl

private def cert_55 : ExactCertTree :=
  (.sp 2 (.tm2 1 0 0 0 false true) (.sp 2 (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.tm2 0 1 0 0 false true)))
private theorem ok_55 : verifyExactTree ⟨19200,19200,883200,38400,307200,307200,883200,38400⟩ cert_55 = true := rfl

private def cert_56 : ExactCertTree :=
  (.sp 2 (.tm2 1 0 0 0 false true) (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 0 1 0 0 false true)))
private theorem ok_56 : verifyExactTree ⟨57600,19200,883200,38400,307200,307200,883200,38400⟩ cert_56 = true := rfl

private def cert_57 : ExactCertTree :=
  (.sp 0 (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.tm2 1 0 0 0 false true))
private theorem ok_57 : verifyExactTree ⟨115200,38400,844800,76800,153600,153600,691200,76800⟩ cert_57 = true := rfl

private def cert_58 : ExactCertTree :=
  (.sp 1 (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.sp 0 (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true))))
private theorem ok_58 : verifyExactTree ⟨115200,38400,844800,76800,153600,153600,844800,76800⟩ cert_58 = true := rfl

private def cert_59 : ExactCertTree :=
  (.sp 2 (.sp 3 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.sp 1 (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)) (.sp 0 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true))))
private theorem ok_59 : verifyExactTree ⟨115200,38400,844800,76800,460800,153600,691200,76800⟩ cert_59 = true := rfl

private def cert_60 : ExactCertTree :=
  (.sp 2 (.sp 2 (.tm2 1 0 0 0 false true) (.tm2 1 0 1 0 false true)) (.sp 1 (.sp 2 (.tm2 0 1 0 0 false true) (.tm2 0 1 0 0 false true)) (.tm2 0 1 0 0 false true)))
private theorem ok_60 : verifyExactTree ⟨115200,38400,844800,76800,460800,153600,844800,76800⟩ cert_60 = true := rfl

private def cert_61 : ExactCertTree :=
  (.sp 3 (.sp 1 (.sp 2 (.lf 256 0 0 0 768 0 (-886743) (692517) (-878962) (705910)) (.tm2 0 0 1 0 false true)) (.sp 2 (.lf 256 0 0 0 768 0 (-878108) (779954) (-888722) (766615)) (.sp 0 (.tm2 1 0 0 0 false true) (.tm2 1 0 0 0 false true)))) (.sp 2 (.lf 256 0 0 0 768 0 (-984000) (787200) (-984000) (787200)) (.tm2 0 0 1 0 false true)))
private theorem ok_61 : verifyExactTree ⟨76800,76800,844800,76800,153600,153600,1075200,153600⟩ cert_61 = true := rfl

private def cert_62 : ExactCertTree :=
  (.sp 3 (.sp 2 (.sp 1 (.tm2 0 0 0 1 false true) (.tm2 0 0 0 1 false true)) (.tm2 0 0 0 1 false true)) (.tm2 0 0 0 1 false true))
private theorem ok_62 : verifyExactTree ⟨76800,76800,844800,76800,460800,153600,1075200,153600⟩ cert_62 = true := rfl

theorem cover_part1 (d : JointDist) (hv : jdValid d)
    (hbv : (⟨76800,76800,844800,76800,307200,307200,921600,307200⟩ : Box4).valid) (hin : (⟨76800,76800,844800,76800,307200,307200,921600,307200⟩ : Box4).inBox d)
    (hs01 : jdS0 d ≤ jdS1 d) (hsum : jdS0 d + jdS1 d ≤ 2 * d.D) :
    HasCycleGe2Sqrt3Sub1 d := by
  obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hbv hin 153600 rfl rfl
  cases hcov with
  | inl hinl =>
    obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 38400 rfl rfl
    cases hcov with
    | inl hinl =>
      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 76800 rfl rfl
      cases hcov with
      | inl hinl =>
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 38400 rfl rfl
        cases hcov with
        | inl hinl =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 153600 rfl rfl
          cases hcov with
          | inl hinl =>
            exact verifyExactTree_sound cert_0 _ d hv hvl hinl hs01 hsum ok_0
          | inr hinr =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 76800 rfl rfl
            cases hcov with
            | inl hinl =>
              exact verifyExactTree_sound cert_1 _ d hv hvl hinl hs01 hsum ok_1
            | inr hinr =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvr hinr 38400 rfl rfl
              cases hcov with
              | inl hinl =>
                exact verifyExactTree_sound cert_2 _ d hv hvl hinl hs01 hsum ok_2
              | inr hinr =>
                exact verifyExactTree_sound cert_3 _ d hv hvr hinr hs01 hsum ok_3
        | inr hinr =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 153600 rfl rfl
          cases hcov with
          | inl hinl =>
            exact verifyExactTree_sound cert_4 _ d hv hvl hinl hs01 hsum ok_4
          | inr hinr =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 19200 rfl rfl
            cases hcov with
            | inl hinl =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 38400 rfl rfl
              cases hcov with
              | inl hinl =>
                obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 76800 rfl rfl
                cases hcov with
                | inl hinl =>
                  exact verifyExactTree_sound cert_5 _ d hv hvl hinl hs01 hsum ok_5
                | inr hinr =>
                  obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 19200 rfl rfl
                  cases hcov with
                  | inl hinl =>
                    exact verifyExactTree_sound cert_6 _ d hv hvl hinl hs01 hsum ok_6
                  | inr hinr =>
                    obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 38400 rfl rfl
                    cases hcov with
                    | inl hinl =>
                      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 9600 rfl rfl
                      cases hcov with
                      | inl hinl =>
                        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 19200 rfl rfl
                        cases hcov with
                        | inl hinl =>
                          exact verifyExactTree_sound cert_7 _ d hv hvl hinl hs01 hsum ok_7
                        | inr hinr =>
                          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvr hinr 19200 rfl rfl
                          cases hcov with
                          | inl hinl =>
                            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 9600 rfl rfl
                            cases hcov with
                            | inl hinl =>
                              exact verifyExactTree_sound cert_8 _ d hv hvl hinl hs01 hsum ok_8
                            | inr hinr =>
                              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 4800 rfl rfl
                              cases hcov with
                              | inl hinl =>
                                exact verifyExactTree_sound cert_9 _ d hv hvl hinl hs01 hsum ok_9
                              | inr hinr =>
                                exact verifyExactTree_sound cert_10 _ d hv hvr hinr hs01 hsum ok_10
                          | inr hinr =>
                            exact verifyExactTree_sound cert_11 _ d hv hvr hinr hs01 hsum ok_11
                      | inr hinr =>
                        exact verifyExactTree_sound cert_12 _ d hv hvr hinr hs01 hsum ok_12
                    | inr hinr =>
                      exact verifyExactTree_sound cert_13 _ d hv hvr hinr hs01 hsum ok_13
              | inr hinr =>
                obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 19200 rfl rfl
                cases hcov with
                | inl hinl =>
                  exact verifyExactTree_sound cert_14 _ d hv hvl hinl hs01 hsum ok_14
                | inr hinr =>
                  exact verifyExactTree_sound cert_15 _ d hv hvr hinr hs01 hsum ok_15
            | inr hinr =>
              exact verifyExactTree_sound cert_16 _ d hv hvr hinr hs01 hsum ok_16
      | inr hinr =>
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvr hinr 38400 rfl rfl
        cases hcov with
        | inl hinl =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 38400 rfl rfl
          cases hcov with
          | inl hinl =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 19200 rfl rfl
            cases hcov with
            | inl hinl =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 153600 rfl rfl
              cases hcov with
              | inl hinl =>
                exact verifyExactTree_sound cert_17 _ d hv hvl hinl hs01 hsum ok_17
              | inr hinr =>
                obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 76800 rfl rfl
                cases hcov with
                | inl hinl =>
                  exact verifyExactTree_sound cert_18 _ d hv hvl hinl hs01 hsum ok_18
                | inr hinr =>
                  obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 38400 rfl rfl
                  cases hcov with
                  | inl hinl =>
                    obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 19200 rfl rfl
                    cases hcov with
                    | inl hinl =>
                      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 19200 rfl rfl
                      cases hcov with
                      | inl hinl =>
                        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 9600 rfl rfl
                        cases hcov with
                        | inl hinl =>
                          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 4800 rfl rfl
                          cases hcov with
                          | inl hinl =>
                            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 9600 rfl rfl
                            cases hcov with
                            | inl hinl =>
                              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 19200 rfl rfl
                              cases hcov with
                              | inl hinl =>
                                exact verifyExactTree_sound cert_19 _ d hv hvl hinl hs01 hsum ok_19
                              | inr hinr =>
                                obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvr hinr 9600 rfl rfl
                                cases hcov with
                                | inl hinl =>
                                  exact verifyExactTree_sound cert_20 _ d hv hvl hinl hs01 hsum ok_20
                                | inr hinr =>
                                  obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 2400 rfl rfl
                                  cases hcov with
                                  | inl hinl =>
                                    obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 9600 rfl rfl
                                    cases hcov with
                                    | inl hinl =>
                                      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 4800 rfl rfl
                                      cases hcov with
                                      | inl hinl =>
                                        exact verifyExactTree_sound cert_21 _ d hv hvl hinl hs01 hsum ok_21
                                      | inr hinr =>
                                        exact verifyExactTree_sound cert_22 _ d hv hvr hinr hs01 hsum ok_22
                                    | inr hinr =>
                                      exact verifyExactTree_sound cert_23 _ d hv hvr hinr hs01 hsum ok_23
                                  | inr hinr =>
                                    exact verifyExactTree_sound cert_24 _ d hv hvr hinr hs01 hsum ok_24
                            | inr hinr =>
                              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvr hinr 9600 rfl rfl
                              cases hcov with
                              | inl hinl =>
                                obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 4800 rfl rfl
                                cases hcov with
                                | inl hinl =>
                                  obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 4800 rfl rfl
                                  cases hcov with
                                  | inl hinl =>
                                    exact verifyExactTree_sound cert_25 _ d hv hvl hinl hs01 hsum ok_25
                                  | inr hinr =>
                                    obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 2400 rfl rfl
                                    cases hcov with
                                    | inl hinl =>
                                      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 1200 rfl rfl
                                      cases hcov with
                                      | inl hinl =>
                                        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 2400 rfl rfl
                                        cases hcov with
                                        | inl hinl =>
                                          exact verifyExactTree_sound cert_26 _ d hv hvl hinl hs01 hsum ok_26
                                        | inr hinr =>
                                          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvr hinr 2400 rfl rfl
                                          cases hcov with
                                          | inl hinl =>
                                            exact verifyExactTree_sound cert_27 _ d hv hvl hinl hs01 hsum ok_27
                                          | inr hinr =>
                                            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 1200 rfl rfl
                                            cases hcov with
                                            | inl hinl =>
                                              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 1200 rfl rfl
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
                                obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 19200 rfl rfl
                                cases hcov with
                                | inl hinl =>
                                  exact verifyExactTree_sound cert_34 _ d hv hvl hinl hs01 hsum ok_34
                                | inr hinr =>
                                  obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 9600 rfl rfl
                                  cases hcov with
                                  | inl hinl =>
                                    obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 4800 rfl rfl
                                    cases hcov with
                                    | inl hinl =>
                                      exact verifyExactTree_sound cert_35 _ d hv hvl hinl hs01 hsum ok_35
                                    | inr hinr =>
                                      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 2400 rfl rfl
                                      cases hcov with
                                      | inl hinl =>
                                        exact verifyExactTree_sound cert_36 _ d hv hvl hinl hs01 hsum ok_36
                                      | inr hinr =>
                                        exact verifyExactTree_sound cert_37 _ d hv hvr hinr hs01 hsum ok_37
                                  | inr hinr =>
                                    exact verifyExactTree_sound cert_38 _ d hv hvr hinr hs01 hsum ok_38
                          | inr hinr =>
                            exact verifyExactTree_sound cert_39 _ d hv hvr hinr hs01 hsum ok_39
                        | inr hinr =>
                          exact verifyExactTree_sound cert_40 _ d hv hvr hinr hs01 hsum ok_40
                      | inr hinr =>
                        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 9600 rfl rfl
                        cases hcov with
                        | inl hinl =>
                          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 4800 rfl rfl
                          cases hcov with
                          | inl hinl =>
                            exact verifyExactTree_sound cert_41 _ d hv hvl hinl hs01 hsum ok_41
                          | inr hinr =>
                            exact verifyExactTree_sound cert_42 _ d hv hvr hinr hs01 hsum ok_42
                        | inr hinr =>
                          exact verifyExactTree_sound cert_43 _ d hv hvr hinr hs01 hsum ok_43
                    | inr hinr =>
                      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 19200 rfl rfl
                      cases hcov with
                      | inl hinl =>
                        exact verifyExactTree_sound cert_44 _ d hv hvl hinl hs01 hsum ok_44
                      | inr hinr =>
                        exact verifyExactTree_sound cert_45 _ d hv hvr hinr hs01 hsum ok_45
                  | inr hinr =>
                    exact verifyExactTree_sound cert_46 _ d hv hvr hinr hs01 hsum ok_46
            | inr hinr =>
              exact verifyExactTree_sound cert_47 _ d hv hvr hinr hs01 hsum ok_47
          | inr hinr =>
            exact verifyExactTree_sound cert_48 _ d hv hvr hinr hs01 hsum ok_48
        | inr hinr =>
          obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 38400 rfl rfl
          cases hcov with
          | inl hinl =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvl hinl 19200 rfl rfl
            cases hcov with
            | inl hinl =>
              obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvl hinl 153600 rfl rfl
              cases hcov with
              | inl hinl =>
                exact verifyExactTree_sound cert_49 _ d hv hvl hinl hs01 hsum ok_49
              | inr hinr =>
                obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 9600 rfl rfl
                cases hcov with
                | inl hinl =>
                  obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp1 _ d hvl hinl 19200 rfl rfl
                  cases hcov with
                  | inl hinl =>
                    obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 19200 rfl rfl
                    cases hcov with
                    | inl hinl =>
                      exact verifyExactTree_sound cert_50 _ d hv hvl hinl hs01 hsum ok_50
                    | inr hinr =>
                      exact verifyExactTree_sound cert_51 _ d hv hvr hinr hs01 hsum ok_51
                  | inr hinr =>
                    exact verifyExactTree_sound cert_52 _ d hv hvr hinr hs01 hsum ok_52
                | inr hinr =>
                  exact verifyExactTree_sound cert_53 _ d hv hvr hinr hs01 hsum ok_53
            | inr hinr =>
              exact verifyExactTree_sound cert_54 _ d hv hvr hinr hs01 hsum ok_54
          | inr hinr =>
            obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp0 _ d hvr hinr 19200 rfl rfl
            cases hcov with
            | inl hinl =>
              exact verifyExactTree_sound cert_55 _ d hv hvl hinl hs01 hsum ok_55
            | inr hinr =>
              exact verifyExactTree_sound cert_56 _ d hv hvr hinr hs01 hsum ok_56
    | inr hinr =>
      obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 153600 rfl rfl
      cases hcov with
      | inl hinl =>
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvl hinl 76800 rfl rfl
        cases hcov with
        | inl hinl =>
          exact verifyExactTree_sound cert_57 _ d hv hvl hinl hs01 hsum ok_57
        | inr hinr =>
          exact verifyExactTree_sound cert_58 _ d hv hvr hinr hs01 hsum ok_58
      | inr hinr =>
        obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp3 _ d hvr hinr 76800 rfl rfl
        cases hcov with
        | inl hinl =>
          exact verifyExactTree_sound cert_59 _ d hv hvl hinl hs01 hsum ok_59
        | inr hinr =>
          exact verifyExactTree_sound cert_60 _ d hv hvr hinr hs01 hsum ok_60
  | inr hinr =>
    obtain ⟨hvl, hvr, hcov⟩ := box_cover_sp2 _ d hvr hinr 153600 rfl rfl
    cases hcov with
    | inl hinl =>
      exact verifyExactTree_sound cert_61 _ d hv hvl hinl hs01 hsum ok_61
    | inr hinr =>
      exact verifyExactTree_sound cert_62 _ d hv hvr hinr hs01 hsum ok_62

end Track1ExactCert1
