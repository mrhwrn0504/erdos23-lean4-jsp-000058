module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0552 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1376,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0552_valid : lpqSparseCertificateCheck lpqK7Order9Cert0552 = true := by
  decide +kernel

def lpqK7Order9Cert0553 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1379,
  edges := [(0, 8), (1, 6), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (3, 5), (3, 6), (3, 8), (4, 5), (4, 6), (4, 7)],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0553_valid : lpqSparseCertificateCheck lpqK7Order9Cert0553 = true := by
  decide +kernel

def lpqK7Order9Cert0554 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1380,
  edges := [(0, 8), (1, 5), (1, 6), (1, 8), (2, 4), (2, 6), (2, 8), (3, 4), (3, 5), (3, 8), (4, 7), (5, 7), (6, 7), (7, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0554_valid : lpqSparseCertificateCheck lpqK7Order9Cert0554 = true := by
  decide +kernel

def lpqK7Order9Cert0555 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1381,
  edges := [(0, 8), (1, 6), (1, 7), (2, 5), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (4, 7), (5, 8), (6, 8), (7, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0555_valid : lpqSparseCertificateCheck lpqK7Order9Cert0555 = true := by
  decide +kernel

def lpqK7Order9Cert0556 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1383,
  edges := [(0, 6), (1, 5), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 7), (3, 8), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0556_valid : lpqSparseCertificateCheck lpqK7Order9Cert0556 = true := by
  decide +kernel

def lpqK7Order9Cert0557 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1384,
  edges := [(0, 5), (1, 4), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 6), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 3), (0, 4)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0557_valid : lpqSparseCertificateCheck lpqK7Order9Cert0557 = true := by
  decide +kernel

def lpqK7Order9Cert0558 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1385,
  edges := [(0, 5), (0, 7), (0, 8), (1, 4), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 6), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0558_valid : lpqSparseCertificateCheck lpqK7Order9Cert0558 = true := by
  decide +kernel

def lpqK7Order9Cert0559 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1386,
  edges := [(0, 6), (1, 5), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 4), (4, 5), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0559_valid : lpqSparseCertificateCheck lpqK7Order9Cert0559 = true := by
  decide +kernel

def lpqK7Order9Cert0560 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1387,
  edges := [(0, 5), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 7), (2, 8), (3, 6), (4, 5), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0560_valid : lpqSparseCertificateCheck lpqK7Order9Cert0560 = true := by
  decide +kernel

def lpqK7Order9Cert0561 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1388,
  edges := [(0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (3, 5), (3, 6), (3, 8), (4, 5), (4, 6), (4, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0561_valid : lpqSparseCertificateCheck lpqK7Order9Cert0561 = true := by
  decide +kernel

def lpqK7Order9Cert0562 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1389,
  edges := [(0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 8), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0562_valid : lpqSparseCertificateCheck lpqK7Order9Cert0562 = true := by
  decide +kernel

def lpqK7Order9Cert0563 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1390,
  edges := [(0, 7), (0, 8), (1, 4), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0563_valid : lpqSparseCertificateCheck lpqK7Order9Cert0563 = true := by
  decide +kernel

def lpqK7Order9Cert0564 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1392,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 3), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0564_valid : lpqSparseCertificateCheck lpqK7Order9Cert0564 = true := by
  decide +kernel

def lpqK7Order9Cert0565 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1393,
  edges := [(0, 6), (0, 7), (0, 8), (1, 3), (2, 3), (2, 4), (2, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0565_valid : lpqSparseCertificateCheck lpqK7Order9Cert0565 = true := by
  decide +kernel

def lpqK7Order9Cert0566 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1394,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 6), (1, 7), (1, 8), (2, 3), (2, 6), (2, 7), (2, 8), (3, 5), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0566_valid : lpqSparseCertificateCheck lpqK7Order9Cert0566 = true := by
  decide +kernel

def lpqK7Order9Cert0567 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1395,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0567_valid : lpqSparseCertificateCheck lpqK7Order9Cert0567 = true := by
  decide +kernel

def lpqK7Order9Cert0568 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1396,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 7), (1, 8), (2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0568_valid : lpqSparseCertificateCheck lpqK7Order9Cert0568 = true := by
  decide +kernel

def lpqK7Order9Cert0569 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1397,
  edges := [(0, 2), (0, 7), (0, 8), (1, 2), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0569_valid : lpqSparseCertificateCheck lpqK7Order9Cert0569 = true := by
  decide +kernel

def lpqK7Order9Cert0570 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1399,
  edges := [(0, 7), (0, 8), (1, 6), (1, 8), (2, 5), (2, 7), (2, 8), (3, 5), (3, 6), (3, 8), (4, 5), (4, 6), (4, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0570_valid : lpqSparseCertificateCheck lpqK7Order9Cert0570 = true := by
  decide +kernel

def lpqK7Order9Cert0571 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1400,
  edges := [(0, 6), (0, 8), (1, 5), (1, 8), (2, 4), (2, 6), (2, 8), (3, 4), (3, 5), (3, 8), (4, 7), (5, 7), (6, 7), (7, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0571_valid : lpqSparseCertificateCheck lpqK7Order9Cert0571 = true := by
  decide +kernel

def lpqK7Order9Cert0572 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1401,
  edges := [(0, 4), (1, 4), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (3, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0572_valid : lpqSparseCertificateCheck lpqK7Order9Cert0572 = true := by
  decide +kernel

def lpqK7Order9Cert0573 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1402,
  edges := [(0, 6), (1, 5), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 7), (3, 8), (4, 6), (5, 6)],
  demands := [(0, 7), (0, 8)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0573_valid : lpqSparseCertificateCheck lpqK7Order9Cert0573 = true := by
  decide +kernel

def lpqK7Order9Cert0574 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1403,
  edges := [(0, 5), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 7), (2, 8), (3, 6), (4, 5), (4, 7), (4, 8), (5, 6)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0574_valid : lpqSparseCertificateCheck lpqK7Order9Cert0574 = true := by
  decide +kernel

def lpqK7Order9Cert0575 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1404,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 6), (2, 7), (2, 8), (3, 5), (3, 7), (3, 8), (4, 5), (4, 6), (4, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0575_valid : lpqSparseCertificateCheck lpqK7Order9Cert0575 = true := by
  decide +kernel

end Erdos23
