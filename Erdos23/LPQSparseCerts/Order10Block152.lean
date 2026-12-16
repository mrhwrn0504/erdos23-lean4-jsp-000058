module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3648 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10558,
  edges := [(0, 4), (0, 5), (0, 7), (1, 5), (1, 7), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 9), (4, 8), (5, 8), (6, 8)],
  demands := [(0, 3), (4, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3648_valid : lpqSparseCertificateCheck lpqOrder10Cert3648 = true := by
  decide +kernel

def lpqOrder10Cert3649 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10559,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 4), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3649_valid : lpqSparseCertificateCheck lpqOrder10Cert3649 = true := by
  decide +kernel

def lpqOrder10Cert3650 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10560,
  edges := [(0, 4), (0, 7), (1, 5), (1, 6), (1, 8), (2, 5), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 1), (4, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3650_valid : lpqSparseCertificateCheck lpqOrder10Cert3650 = true := by
  decide +kernel

def lpqOrder10Cert3651 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10561,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3651_valid : lpqSparseCertificateCheck lpqOrder10Cert3651 = true := by
  decide +kernel

def lpqOrder10Cert3652 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10562,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(1, 3), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3652_valid : lpqSparseCertificateCheck lpqOrder10Cert3652 = true := by
  decide +kernel

def lpqOrder10Cert3653 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10563,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3653_valid : lpqSparseCertificateCheck lpqOrder10Cert3653 = true := by
  decide +kernel

def lpqOrder10Cert3654 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10564,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 5), (2, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3654_valid : lpqSparseCertificateCheck lpqOrder10Cert3654 = true := by
  decide +kernel

def lpqOrder10Cert3655 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10565,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 9), (4, 6), (4, 8), (4, 9)],
  demands := [(1, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3655_valid : lpqSparseCertificateCheck lpqOrder10Cert3655 = true := by
  decide +kernel

def lpqOrder10Cert3656 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10566,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3656_valid : lpqSparseCertificateCheck lpqOrder10Cert3656 = true := by
  decide +kernel

def lpqOrder10Cert3657 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10567,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(1, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3657_valid : lpqSparseCertificateCheck lpqOrder10Cert3657 = true := by
  decide +kernel

def lpqOrder10Cert3658 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10568,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3658_valid : lpqSparseCertificateCheck lpqOrder10Cert3658 = true := by
  decide +kernel

def lpqOrder10Cert3659 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10569,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3659_valid : lpqSparseCertificateCheck lpqOrder10Cert3659 = true := by
  decide +kernel

def lpqOrder10Cert3660 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10570,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 4), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3660_valid : lpqSparseCertificateCheck lpqOrder10Cert3660 = true := by
  decide +kernel

def lpqOrder10Cert3661 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10571,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(1, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3661_valid : lpqSparseCertificateCheck lpqOrder10Cert3661 = true := by
  decide +kernel

def lpqOrder10Cert3662 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10572,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 4), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3662_valid : lpqSparseCertificateCheck lpqOrder10Cert3662 = true := by
  decide +kernel

def lpqOrder10Cert3663 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10573,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3663_valid : lpqSparseCertificateCheck lpqOrder10Cert3663 = true := by
  decide +kernel

def lpqOrder10Cert3664 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10575,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3664_valid : lpqSparseCertificateCheck lpqOrder10Cert3664 = true := by
  decide +kernel

def lpqOrder10Cert3665 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10580,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 9)],
  demands := [(0, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3665_valid : lpqSparseCertificateCheck lpqOrder10Cert3665 = true := by
  decide +kernel

def lpqOrder10Cert3666 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10581,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3666_valid : lpqSparseCertificateCheck lpqOrder10Cert3666 = true := by
  decide +kernel

def lpqOrder10Cert3667 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10582,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3667_valid : lpqSparseCertificateCheck lpqOrder10Cert3667 = true := by
  decide +kernel

def lpqOrder10Cert3668 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10583,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3668_valid : lpqSparseCertificateCheck lpqOrder10Cert3668 = true := by
  decide +kernel

def lpqOrder10Cert3669 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10584,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 9)],
  demands := [(1, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3669_valid : lpqSparseCertificateCheck lpqOrder10Cert3669 = true := by
  decide +kernel

def lpqOrder10Cert3670 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10585,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  demands := [(1, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3670_valid : lpqSparseCertificateCheck lpqOrder10Cert3670 = true := by
  decide +kernel

def lpqOrder10Cert3671 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10586,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3671_valid : lpqSparseCertificateCheck lpqOrder10Cert3671 = true := by
  decide +kernel

end Erdos23
