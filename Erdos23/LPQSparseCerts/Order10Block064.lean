module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1536 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4011,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 9)],
  demands := [(0, 4), (1, 4), (1, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(72, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1536_valid : lpqSparseCertificateCheck lpqOrder10Cert1536 = true := by
  decide +kernel

def lpqOrder10Cert1537 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4012,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(346, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1537_valid : lpqSparseCertificateCheck lpqOrder10Cert1537 = true := by
  decide +kernel

def lpqOrder10Cert1538 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4013,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1538_valid : lpqSparseCertificateCheck lpqOrder10Cert1538 = true := by
  decide +kernel

def lpqOrder10Cert1539 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4014,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1539_valid : lpqSparseCertificateCheck lpqOrder10Cert1539 = true := by
  decide +kernel

def lpqOrder10Cert1540 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4015,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(1, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1540_valid : lpqSparseCertificateCheck lpqOrder10Cert1540 = true := by
  decide +kernel

def lpqOrder10Cert1541 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4016,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  demands := [(0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(8, ((49 : ℚ) / (2 : ℚ))), (33, ((49 : ℚ) / (2 : ℚ))), (41, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1541_valid : lpqSparseCertificateCheck lpqOrder10Cert1541 = true := by
  decide +kernel

def lpqOrder10Cert1542 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4017,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  demands := [(0, 4), (1, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1542_valid : lpqSparseCertificateCheck lpqOrder10Cert1542 = true := by
  decide +kernel

def lpqOrder10Cert1543 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4018,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  demands := [(0, 4), (1, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1543_valid : lpqSparseCertificateCheck lpqOrder10Cert1543 = true := by
  decide +kernel

def lpqOrder10Cert1544 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4019,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1544_valid : lpqSparseCertificateCheck lpqOrder10Cert1544 = true := by
  decide +kernel

def lpqOrder10Cert1545 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4020,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 4), (1, 3), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1545_valid : lpqSparseCertificateCheck lpqOrder10Cert1545 = true := by
  decide +kernel

def lpqOrder10Cert1546 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4021,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1546_valid : lpqSparseCertificateCheck lpqOrder10Cert1546 = true := by
  decide +kernel

def lpqOrder10Cert1547 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4022,
  edges := [(0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1547_valid : lpqSparseCertificateCheck lpqOrder10Cert1547 = true := by
  decide +kernel

def lpqOrder10Cert1548 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4023,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1548_valid : lpqSparseCertificateCheck lpqOrder10Cert1548 = true := by
  decide +kernel

def lpqOrder10Cert1549 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4024,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 4), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1549_valid : lpqSparseCertificateCheck lpqOrder10Cert1549 = true := by
  decide +kernel

def lpqOrder10Cert1550 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4025,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1550_valid : lpqSparseCertificateCheck lpqOrder10Cert1550 = true := by
  decide +kernel

def lpqOrder10Cert1551 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4028,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(4, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1551_valid : lpqSparseCertificateCheck lpqOrder10Cert1551 = true := by
  decide +kernel

def lpqOrder10Cert1552 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4029,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  demands := [(0, 4), (1, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1552_valid : lpqSparseCertificateCheck lpqOrder10Cert1552 = true := by
  decide +kernel

def lpqOrder10Cert1553 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4030,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1553_valid : lpqSparseCertificateCheck lpqOrder10Cert1553 = true := by
  decide +kernel

def lpqOrder10Cert1554 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4031,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 4), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1554_valid : lpqSparseCertificateCheck lpqOrder10Cert1554 = true := by
  decide +kernel

def lpqOrder10Cert1555 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4032,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1555_valid : lpqSparseCertificateCheck lpqOrder10Cert1555 = true := by
  decide +kernel

def lpqOrder10Cert1556 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4033,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(350, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1556_valid : lpqSparseCertificateCheck lpqOrder10Cert1556 = true := by
  decide +kernel

def lpqOrder10Cert1557 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4034,
  edges := [(0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1557_valid : lpqSparseCertificateCheck lpqOrder10Cert1557 = true := by
  decide +kernel

def lpqOrder10Cert1558 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4035,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1558_valid : lpqSparseCertificateCheck lpqOrder10Cert1558 = true := by
  decide +kernel

def lpqOrder10Cert1559 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4036,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 4), (1, 4), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1559_valid : lpqSparseCertificateCheck lpqOrder10Cert1559 = true := by
  decide +kernel

end Erdos23
