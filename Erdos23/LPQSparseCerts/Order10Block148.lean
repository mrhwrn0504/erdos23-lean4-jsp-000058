module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3552 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10395,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(1, 5), (2, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3552_valid : lpqSparseCertificateCheck lpqOrder10Cert3552 = true := by
  decide +kernel

def lpqOrder10Cert3553 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10396,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3553_valid : lpqSparseCertificateCheck lpqOrder10Cert3553 = true := by
  decide +kernel

def lpqOrder10Cert3554 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10397,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3554_valid : lpqSparseCertificateCheck lpqOrder10Cert3554 = true := by
  decide +kernel

def lpqOrder10Cert3555 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10398,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3555_valid : lpqSparseCertificateCheck lpqOrder10Cert3555 = true := by
  decide +kernel

def lpqOrder10Cert3556 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10408,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3556_valid : lpqSparseCertificateCheck lpqOrder10Cert3556 = true := by
  decide +kernel

def lpqOrder10Cert3557 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10409,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3557_valid : lpqSparseCertificateCheck lpqOrder10Cert3557 = true := by
  decide +kernel

def lpqOrder10Cert3558 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10410,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3558_valid : lpqSparseCertificateCheck lpqOrder10Cert3558 = true := by
  decide +kernel

def lpqOrder10Cert3559 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10411,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3559_valid : lpqSparseCertificateCheck lpqOrder10Cert3559 = true := by
  decide +kernel

def lpqOrder10Cert3560 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10412,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3560_valid : lpqSparseCertificateCheck lpqOrder10Cert3560 = true := by
  decide +kernel

def lpqOrder10Cert3561 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10413,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3561_valid : lpqSparseCertificateCheck lpqOrder10Cert3561 = true := by
  decide +kernel

def lpqOrder10Cert3562 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10414,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3562_valid : lpqSparseCertificateCheck lpqOrder10Cert3562 = true := by
  decide +kernel

def lpqOrder10Cert3563 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10416,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3563_valid : lpqSparseCertificateCheck lpqOrder10Cert3563 = true := by
  decide +kernel

def lpqOrder10Cert3564 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10417,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3564_valid : lpqSparseCertificateCheck lpqOrder10Cert3564 = true := by
  decide +kernel

def lpqOrder10Cert3565 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10419,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3565_valid : lpqSparseCertificateCheck lpqOrder10Cert3565 = true := by
  decide +kernel

def lpqOrder10Cert3566 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10423,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3566_valid : lpqSparseCertificateCheck lpqOrder10Cert3566 = true := by
  decide +kernel

def lpqOrder10Cert3567 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10424,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3567_valid : lpqSparseCertificateCheck lpqOrder10Cert3567 = true := by
  decide +kernel

def lpqOrder10Cert3568 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10425,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 6), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3568_valid : lpqSparseCertificateCheck lpqOrder10Cert3568 = true := by
  decide +kernel

def lpqOrder10Cert3569 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10426,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3569_valid : lpqSparseCertificateCheck lpqOrder10Cert3569 = true := by
  decide +kernel

def lpqOrder10Cert3570 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10427,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3570_valid : lpqSparseCertificateCheck lpqOrder10Cert3570 = true := by
  decide +kernel

def lpqOrder10Cert3571 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10428,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 6), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3571_valid : lpqSparseCertificateCheck lpqOrder10Cert3571 = true := by
  decide +kernel

def lpqOrder10Cert3572 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10429,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3572_valid : lpqSparseCertificateCheck lpqOrder10Cert3572 = true := by
  decide +kernel

def lpqOrder10Cert3573 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10433,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 9)],
  demands := [(3, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3573_valid : lpqSparseCertificateCheck lpqOrder10Cert3573 = true := by
  decide +kernel

def lpqOrder10Cert3574 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10434,
  edges := [(0, 4), (0, 5), (0, 7), (1, 5), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 7), (3, 9), (4, 8), (5, 8), (6, 8)],
  demands := [(4, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3574_valid : lpqSparseCertificateCheck lpqOrder10Cert3574 = true := by
  decide +kernel

def lpqOrder10Cert3575 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10435,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3575_valid : lpqSparseCertificateCheck lpqOrder10Cert3575 = true := by
  decide +kernel

end Erdos23
