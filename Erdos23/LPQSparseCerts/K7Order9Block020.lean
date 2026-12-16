module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0480 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1234,
  edges := [(0, 8), (1, 7), (1, 8), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6), (5, 8), (6, 7)],
  demands := [(0, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0480_valid : lpqSparseCertificateCheck lpqK7Order9Cert0480 = true := by
  decide +kernel

def lpqK7Order9Cert0481 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1235,
  edges := [(0, 8), (1, 6), (1, 8), (2, 5), (2, 7), (3, 4), (3, 6), (3, 8), (4, 5), (4, 7), (5, 8), (6, 7), (7, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0481_valid : lpqSparseCertificateCheck lpqK7Order9Cert0481 = true := by
  decide +kernel

def lpqK7Order9Cert0482 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1237,
  edges := [(0, 8), (1, 7), (2, 6), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6), (4, 8), (5, 7), (6, 7), (7, 8)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0482_valid : lpqSparseCertificateCheck lpqK7Order9Cert0482 = true := by
  decide +kernel

def lpqK7Order9Cert0483 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1239,
  edges := [(0, 4), (1, 3), (1, 7), (1, 8), (2, 3), (2, 4), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0483_valid : lpqSparseCertificateCheck lpqK7Order9Cert0483 = true := by
  decide +kernel

def lpqK7Order9Cert0484 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1240,
  edges := [(0, 4), (1, 2), (1, 4), (2, 3), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0484_valid : lpqSparseCertificateCheck lpqK7Order9Cert0484 = true := by
  decide +kernel

def lpqK7Order9Cert0485 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1243,
  edges := [(0, 4), (1, 3), (2, 4), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0485_valid : lpqSparseCertificateCheck lpqK7Order9Cert0485 = true := by
  decide +kernel

def lpqK7Order9Cert0486 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1247,
  edges := [(0, 8), (1, 6), (1, 7), (2, 4), (2, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 6), (5, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0486_valid : lpqSparseCertificateCheck lpqK7Order9Cert0486 = true := by
  decide +kernel

def lpqK7Order9Cert0487 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1248,
  edges := [(0, 6), (1, 5), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0487_valid : lpqSparseCertificateCheck lpqK7Order9Cert0487 = true := by
  decide +kernel

def lpqK7Order9Cert0488 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1249,
  edges := [(0, 6), (1, 5), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0488_valid : lpqSparseCertificateCheck lpqK7Order9Cert0488 = true := by
  decide +kernel

def lpqK7Order9Cert0489 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1251,
  edges := [(0, 6), (1, 4), (1, 5), (2, 3), (2, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0489_valid : lpqSparseCertificateCheck lpqK7Order9Cert0489 = true := by
  decide +kernel

def lpqK7Order9Cert0490 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1252,
  edges := [(0, 6), (1, 5), (1, 7), (1, 8), (2, 4), (2, 5), (3, 4), (3, 5), (3, 7), (3, 8), (4, 6), (6, 7), (6, 8)],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0490_valid : lpqSparseCertificateCheck lpqK7Order9Cert0490 = true := by
  decide +kernel

def lpqK7Order9Cert0491 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1253,
  edges := [(0, 6), (1, 5), (1, 7), (1, 8), (2, 4), (2, 5), (3, 4), (3, 5), (3, 7), (3, 8), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0491_valid : lpqSparseCertificateCheck lpqK7Order9Cert0491 = true := by
  decide +kernel

def lpqK7Order9Cert0492 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1254,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (2, 3), (2, 4), (3, 5), (3, 7), (3, 8), (4, 5), (4, 6)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0492_valid : lpqSparseCertificateCheck lpqK7Order9Cert0492 = true := by
  decide +kernel

def lpqK7Order9Cert0493 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1255,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4), (3, 6), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0493_valid : lpqSparseCertificateCheck lpqK7Order9Cert0493 = true := by
  decide +kernel

def lpqK7Order9Cert0494 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1258,
  edges := [(0, 7), (0, 8), (1, 6), (1, 8), (2, 3), (2, 8), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0494_valid : lpqSparseCertificateCheck lpqK7Order9Cert0494 = true := by
  decide +kernel

def lpqK7Order9Cert0495 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1259,
  edges := [(0, 6), (0, 8), (1, 5), (1, 8), (2, 3), (2, 8), (3, 7), (4, 5), (4, 6), (4, 8), (5, 7), (6, 7), (7, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0495_valid : lpqSparseCertificateCheck lpqK7Order9Cert0495 = true := by
  decide +kernel

def lpqK7Order9Cert0496 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1261,
  edges := [(0, 7), (1, 6), (1, 8), (2, 4), (2, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 6), (5, 8)],
  demands := [(0, 1), (0, 5)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0496_valid : lpqSparseCertificateCheck lpqK7Order9Cert0496 = true := by
  decide +kernel

def lpqK7Order9Cert0497 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1262,
  edges := [(0, 7), (0, 8), (1, 6), (1, 8), (2, 6), (2, 7), (3, 4), (3, 5), (4, 7), (4, 8), (5, 6), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0497_valid : lpqSparseCertificateCheck lpqK7Order9Cert0497 = true := by
  decide +kernel

def lpqK7Order9Cert0498 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1263,
  edges := [(0, 7), (0, 8), (1, 6), (1, 8), (2, 3), (2, 7), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 8)],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0498_valid : lpqSparseCertificateCheck lpqK7Order9Cert0498 = true := by
  decide +kernel

def lpqK7Order9Cert0499 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1264,
  edges := [(0, 7), (0, 8), (1, 6), (1, 8), (2, 4), (2, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 6), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0499_valid : lpqSparseCertificateCheck lpqK7Order9Cert0499 = true := by
  decide +kernel

def lpqK7Order9Cert0500 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1267,
  edges := [(0, 7), (0, 8), (1, 6), (1, 8), (2, 4), (2, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0500_valid : lpqSparseCertificateCheck lpqK7Order9Cert0500 = true := by
  decide +kernel

def lpqK7Order9Cert0501 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1268,
  edges := [(0, 7), (0, 8), (1, 5), (1, 8), (2, 4), (2, 6), (3, 5), (3, 7), (3, 8), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0501_valid : lpqSparseCertificateCheck lpqK7Order9Cert0501 = true := by
  decide +kernel

def lpqK7Order9Cert0502 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1270,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 3), (2, 6), (3, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0502_valid : lpqSparseCertificateCheck lpqK7Order9Cert0502 = true := by
  decide +kernel

def lpqK7Order9Cert0503 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1271,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 3), (2, 6), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0503_valid : lpqSparseCertificateCheck lpqK7Order9Cert0503 = true := by
  decide +kernel

end Erdos23
