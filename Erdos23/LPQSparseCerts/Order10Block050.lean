module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1200 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3369,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7), (7, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1200_valid : lpqSparseCertificateCheck lpqOrder10Cert1200 = true := by
  decide +kernel

def lpqOrder10Cert1201 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3372,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (7, 9)],
  demands := [(3, 9), (4, 6), (4, 8), (5, 6), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1201_valid : lpqSparseCertificateCheck lpqOrder10Cert1201 = true := by
  decide +kernel

def lpqOrder10Cert1202 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3373,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (7, 9)],
  demands := [(2, 6), (2, 8), (3, 6), (3, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1202_valid : lpqSparseCertificateCheck lpqOrder10Cert1202 = true := by
  decide +kernel

def lpqOrder10Cert1203 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3374,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1203_valid : lpqSparseCertificateCheck lpqOrder10Cert1203 = true := by
  decide +kernel

def lpqOrder10Cert1204 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3375,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (1, 3), (1, 5), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1204_valid : lpqSparseCertificateCheck lpqOrder10Cert1204 = true := by
  decide +kernel

def lpqOrder10Cert1205 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3376,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 3), (1, 5), (2, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (33, ((25 : ℚ) / (2 : ℚ))), (70, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1205_valid : lpqSparseCertificateCheck lpqOrder10Cert1205 = true := by
  decide +kernel

def lpqOrder10Cert1206 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3377,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (3, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1206_valid : lpqSparseCertificateCheck lpqOrder10Cert1206 = true := by
  decide +kernel

def lpqOrder10Cert1207 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3378,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 49, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((49 : ℚ) / (2 : ℚ))), (37, ((1 : ℚ) / (2 : ℚ))), (68, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1207_valid : lpqSparseCertificateCheck lpqOrder10Cert1207 = true := by
  decide +kernel

def lpqOrder10Cert1208 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3379,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (1, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1208_valid : lpqSparseCertificateCheck lpqOrder10Cert1208 = true := by
  decide +kernel

def lpqOrder10Cert1209 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3380,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (1, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1209_valid : lpqSparseCertificateCheck lpqOrder10Cert1209 = true := by
  decide +kernel

def lpqOrder10Cert1210 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3381,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (1, 2), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1210_valid : lpqSparseCertificateCheck lpqOrder10Cert1210 = true := by
  decide +kernel

def lpqOrder10Cert1211 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3382,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1211_valid : lpqSparseCertificateCheck lpqOrder10Cert1211 = true := by
  decide +kernel

def lpqOrder10Cert1212 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3383,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1212_valid : lpqSparseCertificateCheck lpqOrder10Cert1212 = true := by
  decide +kernel

def lpqOrder10Cert1213 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3386,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(3, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1213_valid : lpqSparseCertificateCheck lpqOrder10Cert1213 = true := by
  decide +kernel

def lpqOrder10Cert1214 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3387,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (1, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1214_valid : lpqSparseCertificateCheck lpqOrder10Cert1214 = true := by
  decide +kernel

def lpqOrder10Cert1215 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3388,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1215_valid : lpqSparseCertificateCheck lpqOrder10Cert1215 = true := by
  decide +kernel

def lpqOrder10Cert1216 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3389,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1216_valid : lpqSparseCertificateCheck lpqOrder10Cert1216 = true := by
  decide +kernel

def lpqOrder10Cert1217 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3390,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1217_valid : lpqSparseCertificateCheck lpqOrder10Cert1217 = true := by
  decide +kernel

def lpqOrder10Cert1218 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3391,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1218_valid : lpqSparseCertificateCheck lpqOrder10Cert1218 = true := by
  decide +kernel

def lpqOrder10Cert1219 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3396,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(414, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1219_valid : lpqSparseCertificateCheck lpqOrder10Cert1219 = true := by
  decide +kernel

def lpqOrder10Cert1220 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3399,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1220_valid : lpqSparseCertificateCheck lpqOrder10Cert1220 = true := by
  decide +kernel

def lpqOrder10Cert1221 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3403,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9), (6, 8), (6, 9)],
  demands := [(0, 7), (1, 7), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(198, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1221_valid : lpqSparseCertificateCheck lpqOrder10Cert1221 = true := by
  decide +kernel

def lpqOrder10Cert1222 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3404,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(4, 7), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1222_valid : lpqSparseCertificateCheck lpqOrder10Cert1222 = true := by
  decide +kernel

def lpqOrder10Cert1223 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3408,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 3), (1, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (414, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1223_valid : lpqSparseCertificateCheck lpqOrder10Cert1223 = true := by
  decide +kernel

end Erdos23
