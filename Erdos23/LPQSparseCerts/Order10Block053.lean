module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1272 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3558,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1272_valid : lpqSparseCertificateCheck lpqOrder10Cert1272 = true := by
  decide +kernel

def lpqOrder10Cert1273 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3559,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1273_valid : lpqSparseCertificateCheck lpqOrder10Cert1273 = true := by
  decide +kernel

def lpqOrder10Cert1274 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3560,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1274_valid : lpqSparseCertificateCheck lpqOrder10Cert1274 = true := by
  decide +kernel

def lpqOrder10Cert1275 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3561,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1275_valid : lpqSparseCertificateCheck lpqOrder10Cert1275 = true := by
  decide +kernel

def lpqOrder10Cert1276 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3562,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1276_valid : lpqSparseCertificateCheck lpqOrder10Cert1276 = true := by
  decide +kernel

def lpqOrder10Cert1277 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3563,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1277_valid : lpqSparseCertificateCheck lpqOrder10Cert1277 = true := by
  decide +kernel

def lpqOrder10Cert1278 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3567,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(0, 7), (1, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1278_valid : lpqSparseCertificateCheck lpqOrder10Cert1278 = true := by
  decide +kernel

def lpqOrder10Cert1279 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3569,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1279_valid : lpqSparseCertificateCheck lpqOrder10Cert1279 = true := by
  decide +kernel

def lpqOrder10Cert1280 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3572,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1280_valid : lpqSparseCertificateCheck lpqOrder10Cert1280 = true := by
  decide +kernel

def lpqOrder10Cert1281 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3573,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1281_valid : lpqSparseCertificateCheck lpqOrder10Cert1281 = true := by
  decide +kernel

def lpqOrder10Cert1282 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3574,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1282_valid : lpqSparseCertificateCheck lpqOrder10Cert1282 = true := by
  decide +kernel

def lpqOrder10Cert1283 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3575,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1283_valid : lpqSparseCertificateCheck lpqOrder10Cert1283 = true := by
  decide +kernel

def lpqOrder10Cert1284 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3583,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1284_valid : lpqSparseCertificateCheck lpqOrder10Cert1284 = true := by
  decide +kernel

def lpqOrder10Cert1285 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3584,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1285_valid : lpqSparseCertificateCheck lpqOrder10Cert1285 = true := by
  decide +kernel

def lpqOrder10Cert1286 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3585,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1286_valid : lpqSparseCertificateCheck lpqOrder10Cert1286 = true := by
  decide +kernel

def lpqOrder10Cert1287 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3586,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1287_valid : lpqSparseCertificateCheck lpqOrder10Cert1287 = true := by
  decide +kernel

def lpqOrder10Cert1288 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3587,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1288_valid : lpqSparseCertificateCheck lpqOrder10Cert1288 = true := by
  decide +kernel

def lpqOrder10Cert1289 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3588,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1289_valid : lpqSparseCertificateCheck lpqOrder10Cert1289 = true := by
  decide +kernel

def lpqOrder10Cert1290 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3589,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 5), (2, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1290_valid : lpqSparseCertificateCheck lpqOrder10Cert1290 = true := by
  decide +kernel

def lpqOrder10Cert1291 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3590,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(0, 5), (1, 3), (1, 4), (1, 5), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1291_valid : lpqSparseCertificateCheck lpqOrder10Cert1291 = true := by
  decide +kernel

def lpqOrder10Cert1292 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3591,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1292_valid : lpqSparseCertificateCheck lpqOrder10Cert1292 = true := by
  decide +kernel

def lpqOrder10Cert1293 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3592,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1293_valid : lpqSparseCertificateCheck lpqOrder10Cert1293 = true := by
  decide +kernel

def lpqOrder10Cert1294 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3593,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1294_valid : lpqSparseCertificateCheck lpqOrder10Cert1294 = true := by
  decide +kernel

def lpqOrder10Cert1295 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3602,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1295_valid : lpqSparseCertificateCheck lpqOrder10Cert1295 = true := by
  decide +kernel

end Erdos23
