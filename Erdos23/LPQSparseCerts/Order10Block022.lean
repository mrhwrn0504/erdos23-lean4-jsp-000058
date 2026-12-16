module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0528 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1608,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0528_valid : lpqSparseCertificateCheck lpqOrder10Cert0528 = true := by
  decide +kernel

def lpqOrder10Cert0529 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1609,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0529_valid : lpqSparseCertificateCheck lpqOrder10Cert0529 = true := by
  decide +kernel

def lpqOrder10Cert0530 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1610,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0530_valid : lpqSparseCertificateCheck lpqOrder10Cert0530 = true := by
  decide +kernel

def lpqOrder10Cert0531 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1611,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0531_valid : lpqSparseCertificateCheck lpqOrder10Cert0531 = true := by
  decide +kernel

def lpqOrder10Cert0532 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1633,
  edges := [(0, 6), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 2), (0, 4), (1, 4), (2, 3), (2, 4), (2, 5), (4, 5), (6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ))), (136, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0532_valid : lpqSparseCertificateCheck lpqOrder10Cert0532 = true := by
  decide +kernel

def lpqOrder10Cert0533 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1635,
  edges := [(0, 6), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (1, 4), (2, 4), (4, 5), (6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(136, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0533_valid : lpqSparseCertificateCheck lpqOrder10Cert0533 = true := by
  decide +kernel

def lpqOrder10Cert0534 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1637,
  edges := [(0, 6), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0534_valid : lpqSparseCertificateCheck lpqOrder10Cert0534 = true := by
  decide +kernel

def lpqOrder10Cert0535 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1643,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (8, 9)],
  demands := [(0, 2), (2, 3), (2, 9), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (2 : ℚ))), (98, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0535_valid : lpqSparseCertificateCheck lpqOrder10Cert0535 = true := by
  decide +kernel

def lpqOrder10Cert0536 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1645,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (8, 9)],
  demands := [(4, 6), (4, 7), (5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0536_valid : lpqSparseCertificateCheck lpqOrder10Cert0536 = true := by
  decide +kernel

def lpqOrder10Cert0537 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1648,
  edges := [(0, 6), (0, 9), (1, 7), (2, 7), (3, 8), (4, 8), (5, 9), (7, 9), (8, 9)],
  demands := [(1, 3), (1, 4), (1, 6), (2, 3), (2, 4), (2, 6), (3, 6), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (2 : ℚ))), (67, ((25 : ℚ) / (2 : ℚ))), (140, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0537_valid : lpqSparseCertificateCheck lpqOrder10Cert0537 = true := by
  decide +kernel

def lpqOrder10Cert0538 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1655,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0538_valid : lpqSparseCertificateCheck lpqOrder10Cert0538 = true := by
  decide +kernel

def lpqOrder10Cert0539 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1656,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 2), (1, 4), (2, 3), (2, 4), (2, 5), (4, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(8, ((24 : ℚ) / (1 : ℚ))), (67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0539_valid : lpqSparseCertificateCheck lpqOrder10Cert0539 = true := by
  decide +kernel

def lpqOrder10Cert0540 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1657,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 1), (0, 2), (0, 5), (1, 4), (2, 4), (4, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(339, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0540_valid : lpqSparseCertificateCheck lpqOrder10Cert0540 = true := by
  decide +kernel

def lpqOrder10Cert0541 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1658,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 4), (2, 4), (4, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(339, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0541_valid : lpqSparseCertificateCheck lpqOrder10Cert0541 = true := by
  decide +kernel

def lpqOrder10Cert0542 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1660,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 1), (0, 2), (0, 5), (2, 3), (2, 4), (2, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 49, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(66, ((49 : ℚ) / (2 : ℚ))), (413, ((1 : ℚ) / (2 : ℚ))), (479, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0542_valid : lpqSparseCertificateCheck lpqOrder10Cert0542 = true := by
  decide +kernel

def lpqOrder10Cert0543 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1661,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0543_valid : lpqSparseCertificateCheck lpqOrder10Cert0543 = true := by
  decide +kernel

def lpqOrder10Cert0544 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1662,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 1), (0, 2), (0, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 49, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ))), (5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0544_valid : lpqSparseCertificateCheck lpqOrder10Cert0544 = true := by
  decide +kernel

def lpqOrder10Cert0545 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1663,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 7), (7, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0545_valid : lpqSparseCertificateCheck lpqOrder10Cert0545 = true := by
  decide +kernel

def lpqOrder10Cert0546 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1670,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 2), (1, 9), (2, 3), (2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 49, 25, 49, 25, 49, 25, 25],
  dualCuts := [(66, ((24 : ℚ) / (1 : ℚ))), (199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0546_valid : lpqSparseCertificateCheck lpqOrder10Cert0546 = true := by
  decide +kernel

def lpqOrder10Cert0547 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1671,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 9), (2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(199, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0547_valid : lpqSparseCertificateCheck lpqOrder10Cert0547 = true := by
  decide +kernel

def lpqOrder10Cert0548 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1680,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (4, 8), (5, 9), (7, 9)],
  demands := [(1, 6), (1, 8), (2, 6), (2, 8), (3, 5), (3, 7), (4, 5), (4, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(339, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0548_valid : lpqSparseCertificateCheck lpqOrder10Cert0548 = true := by
  decide +kernel

def lpqOrder10Cert0549 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1681,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9), (7, 9)],
  demands := [(1, 6), (1, 8), (2, 6), (2, 8), (4, 5), (4, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(83, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0549_valid : lpqSparseCertificateCheck lpqOrder10Cert0549 = true := by
  decide +kernel

def lpqOrder10Cert0550 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1682,
  edges := [(0, 6), (0, 8), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (7, 9)],
  demands := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 6), (2, 8), (6, 9)],
  weights := [25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(67, ((24 : ℚ) / (1 : ℚ))), (339, ((1 : ℚ) / (1 : ℚ))), (479, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0550_valid : lpqSparseCertificateCheck lpqOrder10Cert0550 = true := by
  decide +kernel

def lpqOrder10Cert0551 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1683,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (7, 9)],
  demands := [(1, 6), (1, 8), (2, 6), (2, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0551_valid : lpqSparseCertificateCheck lpqOrder10Cert0551 = true := by
  decide +kernel

end Erdos23
