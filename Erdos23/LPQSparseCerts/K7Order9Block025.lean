module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0600 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1441,
  edges := [(0, 7), (1, 6), (2, 5), (3, 4), (3, 8), (4, 7), (5, 8), (6, 8)],
  demands := [(0, 1), (0, 2), (0, 8), (1, 2), (1, 4), (2, 4), (5, 7), (6, 7)],
  weights := [49, 49, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (179, ((73 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((123 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0600_valid : lpqSparseCertificateCheck lpqK7Order9Cert0600 = true := by
  decide +kernel

def lpqK7Order9Cert0601 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1442,
  edges := [(0, 7), (1, 6), (2, 5), (3, 4), (3, 8), (4, 7), (5, 8), (6, 8), (7, 8)],
  demands := [(0, 1), (0, 2), (1, 2), (1, 4), (2, 4)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0601_valid : lpqSparseCertificateCheck lpqK7Order9Cert0601 = true := by
  decide +kernel

def lpqK7Order9Cert0602 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1446,
  edges := [(0, 8), (1, 7), (2, 6), (3, 4), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 3), (1, 3), (2, 4), (3, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0602_valid : lpqSparseCertificateCheck lpqK7Order9Cert0602 = true := by
  decide +kernel

def lpqK7Order9Cert0603 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1447,
  edges := [(0, 7), (1, 6), (2, 4), (3, 5), (3, 8), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8)],
  demands := [(0, 1), (0, 2), (1, 2), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0603_valid : lpqSparseCertificateCheck lpqK7Order9Cert0603 = true := by
  decide +kernel

def lpqK7Order9Cert0604 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1450,
  edges := [(0, 8), (1, 6), (2, 5), (2, 8), (3, 4), (3, 8), (4, 7), (5, 7), (6, 7)],
  demands := [(0, 1), (0, 7), (1, 2), (1, 3), (6, 8)],
  weights := [49, 25, 25, 25, 25],
  dualCuts := [(33, ((24 : ℚ) / (1 : ℚ))), (97, ((1 : ℚ) / (1 : ℚ))), (255, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0604_valid : lpqSparseCertificateCheck lpqK7Order9Cert0604 = true := by
  decide +kernel

def lpqK7Order9Cert0605 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1453,
  edges := [(0, 8), (1, 6), (2, 5), (2, 8), (3, 4), (3, 8), (4, 7), (5, 7), (6, 7), (7, 8)],
  demands := [(0, 1), (1, 2), (1, 3)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0605_valid : lpqSparseCertificateCheck lpqK7Order9Cert0605 = true := by
  decide +kernel

def lpqK7Order9Cert0606 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1454,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(1, 2), (1, 3), (2, 3)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (4, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0606_valid : lpqSparseCertificateCheck lpqK7Order9Cert0606 = true := by
  decide +kernel

def lpqK7Order9Cert0607 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1463,
  edges := [(0, 8), (1, 6), (1, 8), (2, 5), (2, 7), (3, 4), (3, 8), (4, 7), (5, 6), (5, 8), (6, 7)],
  demands := [(0, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0607_valid : lpqSparseCertificateCheck lpqK7Order9Cert0607 = true := by
  decide +kernel

def lpqK7Order9Cert0608 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1465,
  edges := [(0, 8), (1, 6), (1, 8), (2, 5), (2, 7), (3, 4), (3, 8), (4, 7), (5, 6), (5, 8), (6, 7), (7, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0608_valid : lpqSparseCertificateCheck lpqK7Order9Cert0608 = true := by
  decide +kernel

def lpqK7Order9Cert0609 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1466,
  edges := [(0, 8), (1, 7), (2, 5), (3, 4), (3, 8), (4, 6), (5, 7), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 5), (1, 3), (2, 4), (2, 8), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(83, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0609_valid : lpqSparseCertificateCheck lpqK7Order9Cert0609 = true := by
  decide +kernel

def lpqK7Order9Cert0610 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1467,
  edges := [(0, 8), (1, 6), (2, 5), (2, 7), (3, 4), (3, 8), (4, 7), (5, 6), (7, 8)],
  demands := [(0, 1), (0, 5), (1, 3), (1, 7), (3, 5), (4, 6), (6, 8)],
  weights := [49, 25, 49, 25, 25, 25, 25],
  dualCuts := [(49, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0610_valid : lpqSparseCertificateCheck lpqK7Order9Cert0610 = true := by
  decide +kernel

def lpqK7Order9Cert0611 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1468,
  edges := [(0, 7), (1, 6), (2, 5), (2, 8), (3, 4), (3, 8), (4, 7), (5, 6), (6, 8), (7, 8)],
  demands := [(0, 1), (0, 5), (1, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(49, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0611_valid : lpqSparseCertificateCheck lpqK7Order9Cert0611 = true := by
  decide +kernel

def lpqK7Order9Cert0612 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1474,
  edges := [(0, 8), (1, 6), (2, 5), (2, 7), (3, 4), (3, 8), (4, 7), (5, 6), (5, 8), (6, 7), (7, 8)],
  demands := [(0, 1), (1, 3)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0612_valid : lpqSparseCertificateCheck lpqK7Order9Cert0612 = true := by
  decide +kernel

def lpqK7Order9Cert0613 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1479,
  edges := [(0, 8), (1, 5), (2, 4), (3, 7), (3, 8), (4, 7), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 4), (1, 3), (1, 4), (2, 5), (2, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(10, ((25 : ℚ) / (2 : ℚ))), (17, ((25 : ℚ) / (2 : ℚ))), (27, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0613_valid : lpqSparseCertificateCheck lpqK7Order9Cert0613 = true := by
  decide +kernel

def lpqK7Order9Cert0614 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1480,
  edges := [(0, 8), (1, 7), (2, 6), (2, 8), (3, 5), (3, 7), (4, 5), (4, 6)],
  demands := [(0, 1), (0, 3), (0, 4), (1, 2), (1, 4), (2, 3), (5, 8), (6, 7), (7, 8)],
  weights := [81, 49, 25, 49, 25, 25, 25, 25, 49],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (93, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((7 : ℚ) / (1 : ℚ)))],
  recordedValue := ((81 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0614_valid : lpqSparseCertificateCheck lpqK7Order9Cert0614 = true := by
  decide +kernel

def lpqK7Order9Cert0615 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1481,
  edges := [(0, 8), (1, 6), (2, 5), (2, 8), (3, 4), (3, 7), (4, 5), (6, 7), (7, 8)],
  demands := [(0, 1), (0, 4), (1, 2), (1, 4), (5, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0615_valid : lpqSparseCertificateCheck lpqK7Order9Cert0615 = true := by
  decide +kernel

def lpqK7Order9Cert0616 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1483,
  edges := [(0, 6), (1, 5), (2, 6), (2, 8), (3, 4), (3, 8), (4, 7), (5, 7), (7, 8)],
  demands := [(0, 1), (0, 3), (0, 7), (1, 2), (1, 3), (4, 6), (5, 6)],
  weights := [49, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((24 : ℚ) / (1 : ℚ))), (221, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0616_valid : lpqSparseCertificateCheck lpqK7Order9Cert0616 = true := by
  decide +kernel

def lpqK7Order9Cert0617 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1484,
  edges := [(0, 7), (1, 5), (2, 6), (2, 7), (3, 4), (3, 8), (4, 6), (5, 8), (6, 8), (7, 8)],
  demands := [(0, 1), (0, 4), (1, 2), (1, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0617_valid : lpqSparseCertificateCheck lpqK7Order9Cert0617 = true := by
  decide +kernel

def lpqK7Order9Cert0618 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1491,
  edges := [(0, 8), (1, 4), (2, 6), (2, 8), (3, 5), (3, 7), (4, 7), (5, 6), (5, 8), (6, 7), (7, 8)],
  demands := [(0, 1), (1, 2), (1, 5)],
  weights := [25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0618_valid : lpqSparseCertificateCheck lpqK7Order9Cert0618 = true := by
  decide +kernel

def lpqK7Order9Cert0619 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1493,
  edges := [(0, 8), (1, 7), (2, 6), (3, 5), (3, 8), (4, 5), (4, 7), (4, 8), (5, 6), (6, 7)],
  demands := [(0, 1), (0, 6), (1, 3), (2, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0619_valid : lpqSparseCertificateCheck lpqK7Order9Cert0619 = true := by
  decide +kernel

def lpqK7Order9Cert0620 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1494,
  edges := [(0, 8), (1, 7), (2, 5), (2, 6), (3, 4), (3, 8), (4, 6), (5, 7), (5, 8), (6, 7)],
  demands := [(0, 1), (0, 6), (1, 3)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0620_valid : lpqSparseCertificateCheck lpqK7Order9Cert0620 = true := by
  decide +kernel

def lpqK7Order9Cert0621 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1495,
  edges := [(0, 7), (1, 6), (2, 5), (2, 8), (3, 4), (3, 7), (4, 5), (4, 8), (5, 6), (6, 8), (7, 8)],
  demands := [(0, 1), (0, 5), (1, 3)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0621_valid : lpqSparseCertificateCheck lpqK7Order9Cert0621 = true := by
  decide +kernel

def lpqK7Order9Cert0622 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1507,
  edges := [(0, 8), (1, 7), (1, 8), (2, 5), (2, 8), (3, 4), (3, 7), (4, 6), (5, 6), (6, 7)],
  demands := [(0, 3), (0, 6), (2, 3), (4, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(108, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0622_valid : lpqSparseCertificateCheck lpqK7Order9Cert0622 = true := by
  decide +kernel

def lpqK7Order9Cert0623 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1509,
  edges := [(0, 8), (1, 6), (1, 8), (2, 5), (2, 7), (3, 4), (3, 8), (4, 7), (5, 6), (6, 7), (7, 8)],
  demands := [(0, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0623_valid : lpqSparseCertificateCheck lpqK7Order9Cert0623 = true := by
  decide +kernel

end Erdos23
