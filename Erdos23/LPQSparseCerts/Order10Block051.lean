module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1224 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3409,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1224_valid : lpqSparseCertificateCheck lpqOrder10Cert1224 = true := by
  decide +kernel

def lpqOrder10Cert1225 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3411,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1225_valid : lpqSparseCertificateCheck lpqOrder10Cert1225 = true := by
  decide +kernel

def lpqOrder10Cert1226 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3414,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(1, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1226_valid : lpqSparseCertificateCheck lpqOrder10Cert1226 = true := by
  decide +kernel

def lpqOrder10Cert1227 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3415,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1227_valid : lpqSparseCertificateCheck lpqOrder10Cert1227 = true := by
  decide +kernel

def lpqOrder10Cert1228 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3430,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1228_valid : lpqSparseCertificateCheck lpqOrder10Cert1228 = true := by
  decide +kernel

def lpqOrder10Cert1229 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3434,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(0, 7), (1, 7), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(342, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1229_valid : lpqSparseCertificateCheck lpqOrder10Cert1229 = true := by
  decide +kernel

def lpqOrder10Cert1230 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3435,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9), (6, 8), (6, 9)],
  demands := [(0, 7), (1, 7), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1230_valid : lpqSparseCertificateCheck lpqOrder10Cert1230 = true := by
  decide +kernel

def lpqOrder10Cert1231 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3436,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(0, 3), (4, 7), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(447, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1231_valid : lpqSparseCertificateCheck lpqOrder10Cert1231 = true := by
  decide +kernel

def lpqOrder10Cert1232 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3437,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(4, 7), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1232_valid : lpqSparseCertificateCheck lpqOrder10Cert1232 = true := by
  decide +kernel

def lpqOrder10Cert1233 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3439,
  edges := [(0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (3, 7), (4, 8), (5, 9), (6, 8), (7, 9)],
  demands := [(1, 5), (1, 7), (3, 4), (3, 6), (4, 9), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(169, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1233_valid : lpqSparseCertificateCheck lpqOrder10Cert1233 = true := by
  decide +kernel

def lpqOrder10Cert1234 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3440,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 9)],
  demands := [(1, 2), (1, 9), (2, 8), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (412, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1234_valid : lpqSparseCertificateCheck lpqOrder10Cert1234 = true := by
  decide +kernel

def lpqOrder10Cert1235 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3445,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (6, 9)],
  demands := [(1, 2), (2, 8), (2, 9), (3, 7), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1235_valid : lpqSparseCertificateCheck lpqOrder10Cert1235 = true := by
  decide +kernel

def lpqOrder10Cert1236 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3449,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9), (6, 8), (6, 9), (7, 8)],
  demands := [(1, 2), (2, 9), (4, 5), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(18, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1236_valid : lpqSparseCertificateCheck lpqOrder10Cert1236 = true := by
  decide +kernel

def lpqOrder10Cert1237 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3450,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (6, 9), (7, 8)],
  demands := [(1, 2), (2, 9)],
  weights := [25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1237_valid : lpqSparseCertificateCheck lpqOrder10Cert1237 = true := by
  decide +kernel

def lpqOrder10Cert1238 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3461,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (7, 9), (8, 9)],
  demands := [(4, 6), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1238_valid : lpqSparseCertificateCheck lpqOrder10Cert1238 = true := by
  decide +kernel

def lpqOrder10Cert1239 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3463,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 9)],
  demands := [(2, 8), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1239_valid : lpqSparseCertificateCheck lpqOrder10Cert1239 = true := by
  decide +kernel

def lpqOrder10Cert1240 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3465,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1240_valid : lpqSparseCertificateCheck lpqOrder10Cert1240 = true := by
  decide +kernel

def lpqOrder10Cert1241 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3466,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(198, ((25 : ℚ) / (1 : ℚ))), (280, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1241_valid : lpqSparseCertificateCheck lpqOrder10Cert1241 = true := by
  decide +kernel

def lpqOrder10Cert1242 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3473,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 9), (5, 9), (7, 9), (8, 9)],
  demands := [(0, 3), (1, 3), (4, 6), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(348, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1242_valid : lpqSparseCertificateCheck lpqOrder10Cert1242 = true := by
  decide +kernel

def lpqOrder10Cert1243 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3474,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(0, 3), (1, 3), (3, 9), (4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1243_valid : lpqSparseCertificateCheck lpqOrder10Cert1243 = true := by
  decide +kernel

def lpqOrder10Cert1244 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3475,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1244_valid : lpqSparseCertificateCheck lpqOrder10Cert1244 = true := by
  decide +kernel

def lpqOrder10Cert1245 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3476,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 8), (7, 9)],
  demands := [(0, 4), (0, 5), (0, 7), (1, 4), (1, 5), (1, 7), (4, 8), (5, 8), (6, 9)],
  weights := [49, 49, 25, 49, 49, 25, 25, 25, 25],
  dualCuts := [(280, ((24 : ℚ) / (1 : ℚ))), (344, ((1 : ℚ) / (1 : ℚ))), (478, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1245_valid : lpqSparseCertificateCheck lpqOrder10Cert1245 = true := by
  decide +kernel

def lpqOrder10Cert1246 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3480,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1246_valid : lpqSparseCertificateCheck lpqOrder10Cert1246 = true := by
  decide +kernel

def lpqOrder10Cert1247 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3491,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (7, 9)],
  demands := [(1, 7), (2, 6), (2, 8), (3, 6), (3, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1247_valid : lpqSparseCertificateCheck lpqOrder10Cert1247 = true := by
  decide +kernel

end Erdos23
