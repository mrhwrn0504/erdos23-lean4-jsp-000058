module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1512 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3983,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1512_valid : lpqSparseCertificateCheck lpqOrder10Cert1512 = true := by
  decide +kernel

def lpqOrder10Cert1513 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3984,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7), (5, 8), (5, 9)],
  demands := [(0, 4), (1, 3), (1, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(76, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1513_valid : lpqSparseCertificateCheck lpqOrder10Cert1513 = true := by
  decide +kernel

def lpqOrder10Cert1514 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3985,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1514_valid : lpqSparseCertificateCheck lpqOrder10Cert1514 = true := by
  decide +kernel

def lpqOrder10Cert1515 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3986,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (1, 4), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1515_valid : lpqSparseCertificateCheck lpqOrder10Cert1515 = true := by
  decide +kernel

def lpqOrder10Cert1516 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3987,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1516_valid : lpqSparseCertificateCheck lpqOrder10Cert1516 = true := by
  decide +kernel

def lpqOrder10Cert1517 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3988,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(334, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1517_valid : lpqSparseCertificateCheck lpqOrder10Cert1517 = true := by
  decide +kernel

def lpqOrder10Cert1518 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3989,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1518_valid : lpqSparseCertificateCheck lpqOrder10Cert1518 = true := by
  decide +kernel

def lpqOrder10Cert1519 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3990,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1519_valid : lpqSparseCertificateCheck lpqOrder10Cert1519 = true := by
  decide +kernel

def lpqOrder10Cert1520 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3993,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(350, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1520_valid : lpqSparseCertificateCheck lpqOrder10Cert1520 = true := by
  decide +kernel

def lpqOrder10Cert1521 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3994,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 5), (6, 7), (6, 9), (8, 9)],
  weights := [25, 25, 49, 25, 25, 49, 25, 25, 49, 25],
  dualCuts := [(348, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1521_valid : lpqSparseCertificateCheck lpqOrder10Cert1521 = true := by
  decide +kernel

def lpqOrder10Cert1522 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3995,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(346, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1522_valid : lpqSparseCertificateCheck lpqOrder10Cert1522 = true := by
  decide +kernel

def lpqOrder10Cert1523 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3996,
  edges := [(0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1523_valid : lpqSparseCertificateCheck lpqOrder10Cert1523 = true := by
  decide +kernel

def lpqOrder10Cert1524 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3997,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 5), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1524_valid : lpqSparseCertificateCheck lpqOrder10Cert1524 = true := by
  decide +kernel

def lpqOrder10Cert1525 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3998,
  edges := [(0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(478, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1525_valid : lpqSparseCertificateCheck lpqOrder10Cert1525 = true := by
  decide +kernel

def lpqOrder10Cert1526 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3999,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1526_valid : lpqSparseCertificateCheck lpqOrder10Cert1526 = true := by
  decide +kernel

def lpqOrder10Cert1527 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4000,
  edges := [(0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (6, 7), (6, 8)],
  weights := [25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1527_valid : lpqSparseCertificateCheck lpqOrder10Cert1527 = true := by
  decide +kernel

def lpqOrder10Cert1528 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4001,
  edges := [(0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (1, 3), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1528_valid : lpqSparseCertificateCheck lpqOrder10Cert1528 = true := by
  decide +kernel

def lpqOrder10Cert1529 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4003,
  edges := [(0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1529_valid : lpqSparseCertificateCheck lpqOrder10Cert1529 = true := by
  decide +kernel

def lpqOrder10Cert1530 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4004,
  edges := [(0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1530_valid : lpqSparseCertificateCheck lpqOrder10Cert1530 = true := by
  decide +kernel

def lpqOrder10Cert1531 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4005,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (6, 9)],
  demands := [(0, 7), (0, 8), (1, 7), (1, 8), (4, 5), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1531_valid : lpqSparseCertificateCheck lpqOrder10Cert1531 = true := by
  decide +kernel

def lpqOrder10Cert1532 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4006,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1532_valid : lpqSparseCertificateCheck lpqOrder10Cert1532 = true := by
  decide +kernel

def lpqOrder10Cert1533 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4007,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(0, 7), (0, 8), (1, 7), (1, 8), (3, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1533_valid : lpqSparseCertificateCheck lpqOrder10Cert1533 = true := by
  decide +kernel

def lpqOrder10Cert1534 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4008,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(0, 7), (0, 8), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1534_valid : lpqSparseCertificateCheck lpqOrder10Cert1534 = true := by
  decide +kernel

def lpqOrder10Cert1535 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4010,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1535_valid : lpqSparseCertificateCheck lpqOrder10Cert1535 = true := by
  decide +kernel

end Erdos23
