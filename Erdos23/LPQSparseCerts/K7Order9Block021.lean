module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0504 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1273,
  edges := [(0, 7), (0, 8), (1, 4), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (3, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0504_valid : lpqSparseCertificateCheck lpqK7Order9Cert0504 = true := by
  decide +kernel

def lpqK7Order9Cert0505 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1274,
  edges := [(0, 5), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4), (3, 6), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0505_valid : lpqSparseCertificateCheck lpqK7Order9Cert0505 = true := by
  decide +kernel

def lpqK7Order9Cert0506 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1275,
  edges := [(0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (2, 3), (2, 7), (2, 8), (3, 4), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0506_valid : lpqSparseCertificateCheck lpqK7Order9Cert0506 = true := by
  decide +kernel

def lpqK7Order9Cert0507 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1279,
  edges := [(0, 7), (0, 8), (1, 2), (2, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0507_valid : lpqSparseCertificateCheck lpqK7Order9Cert0507 = true := by
  decide +kernel

def lpqK7Order9Cert0508 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1280,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5), (3, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0508_valid : lpqSparseCertificateCheck lpqK7Order9Cert0508 = true := by
  decide +kernel

def lpqK7Order9Cert0509 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1281,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 3), (2, 4), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0509_valid : lpqSparseCertificateCheck lpqK7Order9Cert0509 = true := by
  decide +kernel

def lpqK7Order9Cert0510 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1282,
  edges := [(0, 7), (0, 8), (1, 2), (1, 5), (1, 6), (2, 3), (2, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 2), (3, 7), (3, 8), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(14, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0510_valid : lpqSparseCertificateCheck lpqK7Order9Cert0510 = true := by
  decide +kernel

def lpqK7Order9Cert0511 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1283,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8), (4, 6), (5, 6)],
  demands := [(0, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0511_valid : lpqSparseCertificateCheck lpqK7Order9Cert0511 = true := by
  decide +kernel

def lpqK7Order9Cert0512 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1284,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5), (4, 7), (4, 8), (5, 6)],
  demands := [(0, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0512_valid : lpqSparseCertificateCheck lpqK7Order9Cert0512 = true := by
  decide +kernel

def lpqK7Order9Cert0513 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1285,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0513_valid : lpqSparseCertificateCheck lpqK7Order9Cert0513 = true := by
  decide +kernel

def lpqK7Order9Cert0514 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1286,
  edges := [(0, 6), (0, 7), (0, 8), (1, 2), (1, 5), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6)],
  demands := [(0, 1), (2, 7), (2, 8)],
  weights := [25, 25, 25],
  dualCuts := [(27, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0514_valid : lpqSparseCertificateCheck lpqK7Order9Cert0514 = true := by
  decide +kernel

def lpqK7Order9Cert0515 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1287,
  edges := [(0, 7), (0, 8), (1, 4), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0515_valid : lpqSparseCertificateCheck lpqK7Order9Cert0515 = true := by
  decide +kernel

def lpqK7Order9Cert0516 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1290,
  edges := [(0, 4), (1, 3), (2, 4), (2, 7), (2, 8), (3, 5), (3, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 5), (0, 6), (1, 2), (3, 4)],
  weights := [49, 25, 25, 25, 25],
  dualCuts := [(1, ((24 : ℚ) / (1 : ℚ))), (245, ((1 : ℚ) / (1 : ℚ))), (247, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0516_valid : lpqSparseCertificateCheck lpqK7Order9Cert0516 = true := by
  decide +kernel

def lpqK7Order9Cert0517 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1291,
  edges := [(0, 4), (1, 6), (1, 7), (1, 8), (2, 3), (2, 6), (3, 5), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 3), (0, 6), (2, 4)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0517_valid : lpqSparseCertificateCheck lpqK7Order9Cert0517 = true := by
  decide +kernel

def lpqK7Order9Cert0518 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1292,
  edges := [(0, 7), (0, 8), (1, 6), (1, 7), (2, 3), (2, 8), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 8)],
  demands := [(1, 2), (3, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0518_valid : lpqSparseCertificateCheck lpqK7Order9Cert0518 = true := by
  decide +kernel

def lpqK7Order9Cert0519 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1293,
  edges := [(0, 4), (1, 6), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 5), (4, 6), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 3), (0, 7), (0, 8), (2, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(247, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0519_valid : lpqSparseCertificateCheck lpqK7Order9Cert0519 = true := by
  decide +kernel

def lpqK7Order9Cert0520 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1294,
  edges := [(0, 5), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 7), (2, 8), (3, 6), (4, 5), (6, 7), (6, 8)],
  demands := [(2, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0520_valid : lpqSparseCertificateCheck lpqK7Order9Cert0520 = true := by
  decide +kernel

def lpqK7Order9Cert0521 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1295,
  edges := [(0, 5), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 7), (2, 8), (3, 6), (4, 5), (5, 6), (6, 7), (6, 8)],
  demands := [(2, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0521_valid : lpqSparseCertificateCheck lpqK7Order9Cert0521 = true := by
  decide +kernel

def lpqK7Order9Cert0522 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1297,
  edges := [(0, 7), (0, 8), (1, 2), (2, 5), (2, 6), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 2), (1, 7), (1, 8)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0522_valid : lpqSparseCertificateCheck lpqK7Order9Cert0522 = true := by
  decide +kernel

def lpqK7Order9Cert0523 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1298,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5), (3, 6), (4, 7), (4, 8), (5, 7), (5, 8)],
  demands := [(0, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0523_valid : lpqSparseCertificateCheck lpqK7Order9Cert0523 = true := by
  decide +kernel

def lpqK7Order9Cert0524 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1299,
  edges := [(0, 3), (0, 7), (0, 8), (1, 2), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 1), (2, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0524_valid : lpqSparseCertificateCheck lpqK7Order9Cert0524 = true := by
  decide +kernel

def lpqK7Order9Cert0525 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1300,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0525_valid : lpqSparseCertificateCheck lpqK7Order9Cert0525 = true := by
  decide +kernel

def lpqK7Order9Cert0526 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1301,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 3), (2, 4), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6)],
  demands := [(0, 5), (0, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(61, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0526_valid : lpqSparseCertificateCheck lpqK7Order9Cert0526 = true := by
  decide +kernel

def lpqK7Order9Cert0527 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1303,
  edges := [(0, 3), (1, 2), (1, 6), (1, 7), (1, 8), (2, 3), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 6), (0, 7), (0, 8), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(251, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0527_valid : lpqSparseCertificateCheck lpqK7Order9Cert0527 = true := by
  decide +kernel

end Erdos23
