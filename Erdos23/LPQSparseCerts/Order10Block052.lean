module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1248 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3494,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(0, 7), (1, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1248_valid : lpqSparseCertificateCheck lpqOrder10Cert1248 = true := by
  decide +kernel

def lpqOrder10Cert1249 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3502,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(0, 7), (1, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1249_valid : lpqSparseCertificateCheck lpqOrder10Cert1249 = true := by
  decide +kernel

def lpqOrder10Cert1250 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3504,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(4, 8), (5, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1250_valid : lpqSparseCertificateCheck lpqOrder10Cert1250 = true := by
  decide +kernel

def lpqOrder10Cert1251 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3512,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(6, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1251_valid : lpqSparseCertificateCheck lpqOrder10Cert1251 = true := by
  decide +kernel

def lpqOrder10Cert1252 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3513,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1252_valid : lpqSparseCertificateCheck lpqOrder10Cert1252 = true := by
  decide +kernel

def lpqOrder10Cert1253 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3517,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 3), (1, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1253_valid : lpqSparseCertificateCheck lpqOrder10Cert1253 = true := by
  decide +kernel

def lpqOrder10Cert1254 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3518,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(1, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1254_valid : lpqSparseCertificateCheck lpqOrder10Cert1254 = true := by
  decide +kernel

def lpqOrder10Cert1255 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3519,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1255_valid : lpqSparseCertificateCheck lpqOrder10Cert1255 = true := by
  decide +kernel

def lpqOrder10Cert1256 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3520,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1256_valid : lpqSparseCertificateCheck lpqOrder10Cert1256 = true := by
  decide +kernel

def lpqOrder10Cert1257 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3521,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(156, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1257_valid : lpqSparseCertificateCheck lpqOrder10Cert1257 = true := by
  decide +kernel

def lpqOrder10Cert1258 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3522,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1258_valid : lpqSparseCertificateCheck lpqOrder10Cert1258 = true := by
  decide +kernel

def lpqOrder10Cert1259 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3523,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1259_valid : lpqSparseCertificateCheck lpqOrder10Cert1259 = true := by
  decide +kernel

def lpqOrder10Cert1260 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3524,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1260_valid : lpqSparseCertificateCheck lpqOrder10Cert1260 = true := by
  decide +kernel

def lpqOrder10Cert1261 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3530,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9), (6, 8), (8, 9)],
  demands := [(1, 5), (3, 7), (4, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1261_valid : lpqSparseCertificateCheck lpqOrder10Cert1261 = true := by
  decide +kernel

def lpqOrder10Cert1262 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3532,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9), (6, 8), (6, 9)],
  demands := [(0, 7), (1, 7), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1262_valid : lpqSparseCertificateCheck lpqOrder10Cert1262 = true := by
  decide +kernel

def lpqOrder10Cert1263 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3534,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9), (6, 7), (6, 8), (6, 9)],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1263_valid : lpqSparseCertificateCheck lpqOrder10Cert1263 = true := by
  decide +kernel

def lpqOrder10Cert1264 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3538,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8)],
  demands := [(0, 4), (0, 5), (1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(153, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1264_valid : lpqSparseCertificateCheck lpqOrder10Cert1264 = true := by
  decide +kernel

def lpqOrder10Cert1265 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3539,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8)],
  demands := [(1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1265_valid : lpqSparseCertificateCheck lpqOrder10Cert1265 = true := by
  decide +kernel

def lpqOrder10Cert1266 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3540,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 8)],
  weights := [25, 25, 25, 25, 49, 49, 25],
  dualCuts := [(1, ((24 : ℚ) / (1 : ℚ))), (478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1266_valid : lpqSparseCertificateCheck lpqOrder10Cert1266 = true := by
  decide +kernel

def lpqOrder10Cert1267 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3541,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1267_valid : lpqSparseCertificateCheck lpqOrder10Cert1267 = true := by
  decide +kernel

def lpqOrder10Cert1268 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3542,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(0, 4), (0, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1268_valid : lpqSparseCertificateCheck lpqOrder10Cert1268 = true := by
  decide +kernel

def lpqOrder10Cert1269 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3543,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1269_valid : lpqSparseCertificateCheck lpqOrder10Cert1269 = true := by
  decide +kernel

def lpqOrder10Cert1270 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3548,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(0, 7), (1, 7), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1270_valid : lpqSparseCertificateCheck lpqOrder10Cert1270 = true := by
  decide +kernel

def lpqOrder10Cert1271 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3551,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9)],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1271_valid : lpqSparseCertificateCheck lpqOrder10Cert1271 = true := by
  decide +kernel

end Erdos23
