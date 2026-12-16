module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1296 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3608,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 3), (1, 5), (2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1296_valid : lpqSparseCertificateCheck lpqOrder10Cert1296 = true := by
  decide +kernel

def lpqOrder10Cert1297 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3609,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 4), (1, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1297_valid : lpqSparseCertificateCheck lpqOrder10Cert1297 = true := by
  decide +kernel

def lpqOrder10Cert1298 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3610,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (5, 9)],
  demands := [(1, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1298_valid : lpqSparseCertificateCheck lpqOrder10Cert1298 = true := by
  decide +kernel

def lpqOrder10Cert1299 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3611,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1299_valid : lpqSparseCertificateCheck lpqOrder10Cert1299 = true := by
  decide +kernel

def lpqOrder10Cert1300 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3612,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(0, 5), (1, 3), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1300_valid : lpqSparseCertificateCheck lpqOrder10Cert1300 = true := by
  decide +kernel

def lpqOrder10Cert1301 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3613,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 3), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1301_valid : lpqSparseCertificateCheck lpqOrder10Cert1301 = true := by
  decide +kernel

def lpqOrder10Cert1302 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3614,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8)],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 8)],
  weights := [25, 25, 25, 25, 49, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1302_valid : lpqSparseCertificateCheck lpqOrder10Cert1302 = true := by
  decide +kernel

def lpqOrder10Cert1303 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3615,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1303_valid : lpqSparseCertificateCheck lpqOrder10Cert1303 = true := by
  decide +kernel

def lpqOrder10Cert1304 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3616,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8)],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1304_valid : lpqSparseCertificateCheck lpqOrder10Cert1304 = true := by
  decide +kernel

def lpqOrder10Cert1305 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3617,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1305_valid : lpqSparseCertificateCheck lpqOrder10Cert1305 = true := by
  decide +kernel

def lpqOrder10Cert1306 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3625,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1306_valid : lpqSparseCertificateCheck lpqOrder10Cert1306 = true := by
  decide +kernel

def lpqOrder10Cert1307 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3630,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  demands := [(0, 4), (1, 3), (3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1307_valid : lpqSparseCertificateCheck lpqOrder10Cert1307 = true := by
  decide +kernel

def lpqOrder10Cert1308 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3631,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1308_valid : lpqSparseCertificateCheck lpqOrder10Cert1308 = true := by
  decide +kernel

def lpqOrder10Cert1309 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3632,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (1, 3), (1, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(137, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1309_valid : lpqSparseCertificateCheck lpqOrder10Cert1309 = true := by
  decide +kernel

def lpqOrder10Cert1310 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3633,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (0, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1310_valid : lpqSparseCertificateCheck lpqOrder10Cert1310 = true := by
  decide +kernel

def lpqOrder10Cert1311 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3634,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (3, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1311_valid : lpqSparseCertificateCheck lpqOrder10Cert1311 = true := by
  decide +kernel

def lpqOrder10Cert1312 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3635,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 3), (1, 5), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1312_valid : lpqSparseCertificateCheck lpqOrder10Cert1312 = true := by
  decide +kernel

def lpqOrder10Cert1313 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3636,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1313_valid : lpqSparseCertificateCheck lpqOrder10Cert1313 = true := by
  decide +kernel

def lpqOrder10Cert1314 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3637,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 3), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1314_valid : lpqSparseCertificateCheck lpqOrder10Cert1314 = true := by
  decide +kernel

def lpqOrder10Cert1315 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3638,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 3), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1315_valid : lpqSparseCertificateCheck lpqOrder10Cert1315 = true := by
  decide +kernel

def lpqOrder10Cert1316 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3639,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1316_valid : lpqSparseCertificateCheck lpqOrder10Cert1316 = true := by
  decide +kernel

def lpqOrder10Cert1317 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3645,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 5), (2, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1317_valid : lpqSparseCertificateCheck lpqOrder10Cert1317 = true := by
  decide +kernel

def lpqOrder10Cert1318 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3648,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1318_valid : lpqSparseCertificateCheck lpqOrder10Cert1318 = true := by
  decide +kernel

def lpqOrder10Cert1319 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3649,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(3, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1319_valid : lpqSparseCertificateCheck lpqOrder10Cert1319 = true := by
  decide +kernel

end Erdos23
