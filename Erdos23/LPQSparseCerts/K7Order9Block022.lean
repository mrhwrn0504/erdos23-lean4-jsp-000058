module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0528 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1304,
  edges := [(0, 4), (0, 5), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8)],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0528_valid : lpqSparseCertificateCheck lpqK7Order9Cert0528 = true := by
  decide +kernel

def lpqK7Order9Cert0529 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1305,
  edges := [(0, 1), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8)],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(25, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0529_valid : lpqSparseCertificateCheck lpqK7Order9Cert0529 = true := by
  decide +kernel

def lpqK7Order9Cert0530 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1306,
  edges := [(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8)],
  demands := [(0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0530_valid : lpqSparseCertificateCheck lpqK7Order9Cert0530 = true := by
  decide +kernel

def lpqK7Order9Cert0531 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1307,
  edges := [(0, 6), (0, 7), (0, 8), (1, 3), (2, 3), (2, 4), (2, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 3), (1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0531_valid : lpqSparseCertificateCheck lpqK7Order9Cert0531 = true := by
  decide +kernel

def lpqK7Order9Cert0532 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1308,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0532_valid : lpqSparseCertificateCheck lpqK7Order9Cert0532 = true := by
  decide +kernel

def lpqK7Order9Cert0533 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1309,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 5), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0533_valid : lpqSparseCertificateCheck lpqK7Order9Cert0533 = true := by
  decide +kernel

def lpqK7Order9Cert0534 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1310,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0534_valid : lpqSparseCertificateCheck lpqK7Order9Cert0534 = true := by
  decide +kernel

def lpqK7Order9Cert0535 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1314,
  edges := [(0, 4), (0, 6), (1, 3), (1, 5), (2, 4), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0535_valid : lpqSparseCertificateCheck lpqK7Order9Cert0535 = true := by
  decide +kernel

def lpqK7Order9Cert0536 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1315,
  edges := [(0, 3), (0, 6), (0, 7), (0, 8), (1, 2), (1, 4), (1, 5), (2, 3), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0536_valid : lpqSparseCertificateCheck lpqK7Order9Cert0536 = true := by
  decide +kernel

def lpqK7Order9Cert0537 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1316,
  edges := [(0, 1), (0, 3), (1, 2), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0537_valid : lpqSparseCertificateCheck lpqK7Order9Cert0537 = true := by
  decide +kernel

def lpqK7Order9Cert0538 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1317,
  edges := [(0, 5), (0, 6), (1, 3), (1, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 5), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0538_valid : lpqSparseCertificateCheck lpqK7Order9Cert0538 = true := by
  decide +kernel

def lpqK7Order9Cert0539 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1318,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0539_valid : lpqSparseCertificateCheck lpqK7Order9Cert0539 = true := by
  decide +kernel

def lpqK7Order9Cert0540 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1319,
  edges := [(0, 3), (0, 6), (0, 7), (0, 8), (1, 2), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0540_valid : lpqSparseCertificateCheck lpqK7Order9Cert0540 = true := by
  decide +kernel

def lpqK7Order9Cert0541 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1320,
  edges := [(0, 1), (0, 2), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0541_valid : lpqSparseCertificateCheck lpqK7Order9Cert0541 = true := by
  decide +kernel

def lpqK7Order9Cert0542 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1337,
  edges := [(0, 4), (1, 3), (1, 7), (1, 8), (2, 3), (2, 4), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0542_valid : lpqSparseCertificateCheck lpqK7Order9Cert0542 = true := by
  decide +kernel

def lpqK7Order9Cert0543 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1362,
  edges := [(0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0543_valid : lpqSparseCertificateCheck lpqK7Order9Cert0543 = true := by
  decide +kernel

def lpqK7Order9Cert0544 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1363,
  edges := [(0, 1), (0, 2), (0, 6), (0, 7), (0, 8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0544_valid : lpqSparseCertificateCheck lpqK7Order9Cert0544 = true := by
  decide +kernel

def lpqK7Order9Cert0545 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1365,
  edges := [(0, 3), (1, 2), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0545_valid : lpqSparseCertificateCheck lpqK7Order9Cert0545 = true := by
  decide +kernel

def lpqK7Order9Cert0546 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1366,
  edges := [(0, 3), (1, 2), (1, 6), (1, 7), (1, 8), (2, 3), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0546_valid : lpqSparseCertificateCheck lpqK7Order9Cert0546 = true := by
  decide +kernel

def lpqK7Order9Cert0547 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1368,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0547_valid : lpqSparseCertificateCheck lpqK7Order9Cert0547 = true := by
  decide +kernel

def lpqK7Order9Cert0548 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1370,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0548_valid : lpqSparseCertificateCheck lpqK7Order9Cert0548 = true := by
  decide +kernel

def lpqK7Order9Cert0549 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1372,
  edges := [(0, 4), (1, 3), (2, 4), (2, 5), (2, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (1, 2)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0549_valid : lpqSparseCertificateCheck lpqK7Order9Cert0549 = true := by
  decide +kernel

def lpqK7Order9Cert0550 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1373,
  edges := [(0, 5), (0, 6), (1, 4), (2, 3), (2, 7), (2, 8), (3, 4), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0550_valid : lpqSparseCertificateCheck lpqK7Order9Cert0550 = true := by
  decide +kernel

def lpqK7Order9Cert0551 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1374,
  edges := [(0, 4), (1, 4), (1, 5), (1, 6), (2, 3), (2, 7), (2, 8), (3, 4), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0551_valid : lpqSparseCertificateCheck lpqK7Order9Cert0551 = true := by
  decide +kernel

end Erdos23
