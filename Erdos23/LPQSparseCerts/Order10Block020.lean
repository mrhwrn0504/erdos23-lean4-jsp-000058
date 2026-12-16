module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0480 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1393,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0480_valid : lpqSparseCertificateCheck lpqOrder10Cert0480 = true := by
  decide +kernel

def lpqOrder10Cert0481 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1394,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0481_valid : lpqSparseCertificateCheck lpqOrder10Cert0481 = true := by
  decide +kernel

def lpqOrder10Cert0482 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1395,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0482_valid : lpqSparseCertificateCheck lpqOrder10Cert0482 = true := by
  decide +kernel

def lpqOrder10Cert0483 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1402,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0483_valid : lpqSparseCertificateCheck lpqOrder10Cert0483 = true := by
  decide +kernel

def lpqOrder10Cert0484 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1403,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(415, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0484_valid : lpqSparseCertificateCheck lpqOrder10Cert0484 = true := by
  decide +kernel

def lpqOrder10Cert0485 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1404,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0485_valid : lpqSparseCertificateCheck lpqOrder10Cert0485 = true := by
  decide +kernel

def lpqOrder10Cert0486 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1410,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0486_valid : lpqSparseCertificateCheck lpqOrder10Cert0486 = true := by
  decide +kernel

def lpqOrder10Cert0487 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1466,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(195, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0487_valid : lpqSparseCertificateCheck lpqOrder10Cert0487 = true := by
  decide +kernel

def lpqOrder10Cert0488 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1468,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0488_valid : lpqSparseCertificateCheck lpqOrder10Cert0488 = true := by
  decide +kernel

def lpqOrder10Cert0489 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1474,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(195, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0489_valid : lpqSparseCertificateCheck lpqOrder10Cert0489 = true := by
  decide +kernel

def lpqOrder10Cert0490 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1475,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (2, 3), (2, 4), (2, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0490_valid : lpqSparseCertificateCheck lpqOrder10Cert0490 = true := by
  decide +kernel

def lpqOrder10Cert0491 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1476,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(195, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0491_valid : lpqSparseCertificateCheck lpqOrder10Cert0491 = true := by
  decide +kernel

def lpqOrder10Cert0492 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1477,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0492_valid : lpqSparseCertificateCheck lpqOrder10Cert0492 = true := by
  decide +kernel

def lpqOrder10Cert0493 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1478,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0493_valid : lpqSparseCertificateCheck lpqOrder10Cert0493 = true := by
  decide +kernel

def lpqOrder10Cert0494 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1483,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 9), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 49, 25, 49, 25, 49, 25, 25],
  dualCuts := [(195, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0494_valid : lpqSparseCertificateCheck lpqOrder10Cert0494 = true := by
  decide +kernel

def lpqOrder10Cert0495 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1489,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9), (7, 9)],
  demands := [(0, 9), (3, 6), (3, 8), (4, 6), (4, 8), (5, 6), (5, 8), (6, 7)],
  weights := [25, 49, 25, 49, 25, 49, 25, 25],
  dualCuts := [(32, ((24 : ℚ) / (1 : ℚ))), (284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0495_valid : lpqSparseCertificateCheck lpqOrder10Cert0495 = true := by
  decide +kernel

def lpqOrder10Cert0496 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1493,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(3, 8), (4, 8), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(316, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0496_valid : lpqSparseCertificateCheck lpqOrder10Cert0496 = true := by
  decide +kernel

def lpqOrder10Cert0497 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1494,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(3, 7), (4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(195, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0497_valid : lpqSparseCertificateCheck lpqOrder10Cert0497 = true := by
  decide +kernel

def lpqOrder10Cert0498 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1495,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9), (7, 9), (8, 9)],
  demands := [(3, 6), (4, 6), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0498_valid : lpqSparseCertificateCheck lpqOrder10Cert0498 = true := by
  decide +kernel

def lpqOrder10Cert0499 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1497,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0499_valid : lpqSparseCertificateCheck lpqOrder10Cert0499 = true := by
  decide +kernel

def lpqOrder10Cert0500 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1511,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 2), (0, 5), (2, 3), (2, 4), (2, 5), (3, 5), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (2 : ℚ))), (272, ((25 : ℚ) / (2 : ℚ))), (339, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0500_valid : lpqSparseCertificateCheck lpqOrder10Cert0500 = true := by
  decide +kernel

def lpqOrder10Cert0501 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1513,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 2), (0, 5), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5), (6, 7), (6, 9), (8, 9)],
  weights := [25, 49, 25, 25, 25, 49, 49, 25, 49, 25],
  dualCuts := [(338, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0501_valid : lpqSparseCertificateCheck lpqOrder10Cert0501 = true := by
  decide +kernel

def lpqOrder10Cert0502 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1515,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 5), (2, 5), (3, 5), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0502_valid : lpqSparseCertificateCheck lpqOrder10Cert0502 = true := by
  decide +kernel

def lpqOrder10Cert0503 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1517,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(0, 2), (2, 4), (2, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(322, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0503_valid : lpqSparseCertificateCheck lpqOrder10Cert0503 = true := by
  decide +kernel

end Erdos23
