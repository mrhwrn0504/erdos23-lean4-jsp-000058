module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3672 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10587,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3672_valid : lpqSparseCertificateCheck lpqOrder10Cert3672 = true := by
  decide +kernel

def lpqOrder10Cert3673 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10588,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 6), (4, 9)],
  demands := [(0, 4), (1, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(302, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3673_valid : lpqSparseCertificateCheck lpqOrder10Cert3673 = true := by
  decide +kernel

def lpqOrder10Cert3674 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10589,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 6), (4, 9)],
  demands := [(0, 4), (1, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(430, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3674_valid : lpqSparseCertificateCheck lpqOrder10Cert3674 = true := by
  decide +kernel

def lpqOrder10Cert3675 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10590,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 6), (4, 9)],
  demands := [(1, 4), (2, 4), (5, 9), (8, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(300, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3675_valid : lpqSparseCertificateCheck lpqOrder10Cert3675 = true := by
  decide +kernel

def lpqOrder10Cert3676 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10591,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3676_valid : lpqSparseCertificateCheck lpqOrder10Cert3676 = true := by
  decide +kernel

def lpqOrder10Cert3677 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10592,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  demands := [(1, 3), (1, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(430, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3677_valid : lpqSparseCertificateCheck lpqOrder10Cert3677 = true := by
  decide +kernel

def lpqOrder10Cert3678 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10593,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3678_valid : lpqSparseCertificateCheck lpqOrder10Cert3678 = true := by
  decide +kernel

def lpqOrder10Cert3679 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10598,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 7), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(348, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3679_valid : lpqSparseCertificateCheck lpqOrder10Cert3679 = true := by
  decide +kernel

def lpqOrder10Cert3680 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10599,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(1, 2), (1, 3), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(17, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3680_valid : lpqSparseCertificateCheck lpqOrder10Cert3680 = true := by
  decide +kernel

def lpqOrder10Cert3681 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10600,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (5, 7), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3681_valid : lpqSparseCertificateCheck lpqOrder10Cert3681 = true := by
  decide +kernel

def lpqOrder10Cert3682 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10601,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3682_valid : lpqSparseCertificateCheck lpqOrder10Cert3682 = true := by
  decide +kernel

def lpqOrder10Cert3683 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10602,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3683_valid : lpqSparseCertificateCheck lpqOrder10Cert3683 = true := by
  decide +kernel

def lpqOrder10Cert3684 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10606,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3684_valid : lpqSparseCertificateCheck lpqOrder10Cert3684 = true := by
  decide +kernel

def lpqOrder10Cert3685 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10607,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 9)],
  demands := [(0, 4), (1, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ))), (3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((100 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3685_valid : lpqSparseCertificateCheck lpqOrder10Cert3685 = true := by
  decide +kernel

def lpqOrder10Cert3686 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10608,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  demands := [(1, 3), (1, 4), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(17, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3686_valid : lpqSparseCertificateCheck lpqOrder10Cert3686 = true := by
  decide +kernel

def lpqOrder10Cert3687 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10609,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3687_valid : lpqSparseCertificateCheck lpqOrder10Cert3687 = true := by
  decide +kernel

def lpqOrder10Cert3688 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10612,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(49, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3688_valid : lpqSparseCertificateCheck lpqOrder10Cert3688 = true := by
  decide +kernel

def lpqOrder10Cert3689 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10613,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3689_valid : lpqSparseCertificateCheck lpqOrder10Cert3689 = true := by
  decide +kernel

def lpqOrder10Cert3690 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10614,
  edges := [(0, 5), (0, 9), (1, 5), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3690_valid : lpqSparseCertificateCheck lpqOrder10Cert3690 = true := by
  decide +kernel

def lpqOrder10Cert3691 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10615,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(35, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3691_valid : lpqSparseCertificateCheck lpqOrder10Cert3691 = true := by
  decide +kernel

def lpqOrder10Cert3692 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10616,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (5, 7), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3692_valid : lpqSparseCertificateCheck lpqOrder10Cert3692 = true := by
  decide +kernel

def lpqOrder10Cert3693 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10617,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3693_valid : lpqSparseCertificateCheck lpqOrder10Cert3693 = true := by
  decide +kernel

def lpqOrder10Cert3694 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10618,
  edges := [(0, 5), (0, 8), (0, 9), (1, 5), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3694_valid : lpqSparseCertificateCheck lpqOrder10Cert3694 = true := by
  decide +kernel

def lpqOrder10Cert3695 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10620,
  edges := [(0, 5), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3695_valid : lpqSparseCertificateCheck lpqOrder10Cert3695 = true := by
  decide +kernel

end Erdos23
