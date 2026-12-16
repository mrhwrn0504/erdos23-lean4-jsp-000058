module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1488 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3951,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 3), (1, 5), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1488_valid : lpqSparseCertificateCheck lpqOrder10Cert1488 = true := by
  decide +kernel

def lpqOrder10Cert1489 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3952,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (2, 5), (3, 5), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(185, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1489_valid : lpqSparseCertificateCheck lpqOrder10Cert1489 = true := by
  decide +kernel

def lpqOrder10Cert1490 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3953,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1490_valid : lpqSparseCertificateCheck lpqOrder10Cert1490 = true := by
  decide +kernel

def lpqOrder10Cert1491 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3954,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1491_valid : lpqSparseCertificateCheck lpqOrder10Cert1491 = true := by
  decide +kernel

def lpqOrder10Cert1492 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3955,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 3), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(411, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1492_valid : lpqSparseCertificateCheck lpqOrder10Cert1492 = true := by
  decide +kernel

def lpqOrder10Cert1493 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3956,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1493_valid : lpqSparseCertificateCheck lpqOrder10Cert1493 = true := by
  decide +kernel

def lpqOrder10Cert1494 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3957,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1494_valid : lpqSparseCertificateCheck lpqOrder10Cert1494 = true := by
  decide +kernel

def lpqOrder10Cert1495 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3958,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 3), (1, 5), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1495_valid : lpqSparseCertificateCheck lpqOrder10Cert1495 = true := by
  decide +kernel

def lpqOrder10Cert1496 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3959,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 3), (1, 5), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1496_valid : lpqSparseCertificateCheck lpqOrder10Cert1496 = true := by
  decide +kernel

def lpqOrder10Cert1497 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3960,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1497_valid : lpqSparseCertificateCheck lpqOrder10Cert1497 = true := by
  decide +kernel

def lpqOrder10Cert1498 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3961,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 5), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1498_valid : lpqSparseCertificateCheck lpqOrder10Cert1498 = true := by
  decide +kernel

def lpqOrder10Cert1499 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3962,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1499_valid : lpqSparseCertificateCheck lpqOrder10Cert1499 = true := by
  decide +kernel

def lpqOrder10Cert1500 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3963,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1500_valid : lpqSparseCertificateCheck lpqOrder10Cert1500 = true := by
  decide +kernel

def lpqOrder10Cert1501 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3964,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 3), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1501_valid : lpqSparseCertificateCheck lpqOrder10Cert1501 = true := by
  decide +kernel

def lpqOrder10Cert1502 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3965,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1502_valid : lpqSparseCertificateCheck lpqOrder10Cert1502 = true := by
  decide +kernel

def lpqOrder10Cert1503 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3966,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(478, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1503_valid : lpqSparseCertificateCheck lpqOrder10Cert1503 = true := by
  decide +kernel

def lpqOrder10Cert1504 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3967,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1504_valid : lpqSparseCertificateCheck lpqOrder10Cert1504 = true := by
  decide +kernel

def lpqOrder10Cert1505 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3968,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 4), (0, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1505_valid : lpqSparseCertificateCheck lpqOrder10Cert1505 = true := by
  decide +kernel

def lpqOrder10Cert1506 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3969,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1506_valid : lpqSparseCertificateCheck lpqOrder10Cert1506 = true := by
  decide +kernel

def lpqOrder10Cert1507 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3978,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 5), (3, 4), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1507_valid : lpqSparseCertificateCheck lpqOrder10Cert1507 = true := by
  decide +kernel

def lpqOrder10Cert1508 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3979,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(2, 5), (3, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1508_valid : lpqSparseCertificateCheck lpqOrder10Cert1508 = true := by
  decide +kernel

def lpqOrder10Cert1509 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3980,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 9)],
  demands := [(1, 3), (1, 4), (3, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(206, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1509_valid : lpqSparseCertificateCheck lpqOrder10Cert1509 = true := by
  decide +kernel

def lpqOrder10Cert1510 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3981,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1510_valid : lpqSparseCertificateCheck lpqOrder10Cert1510 = true := by
  decide +kernel

def lpqOrder10Cert1511 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3982,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1511_valid : lpqSparseCertificateCheck lpqOrder10Cert1511 = true := by
  decide +kernel

end Erdos23
