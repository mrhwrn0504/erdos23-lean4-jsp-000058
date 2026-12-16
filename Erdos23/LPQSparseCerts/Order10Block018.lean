module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0432 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1246,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 3), (2, 4), (2, 5), (3, 4), (3, 5), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(134, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0432_valid : lpqSparseCertificateCheck lpqOrder10Cert0432 = true := by
  decide +kernel

def lpqOrder10Cert0433 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1247,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (1, 4), (1, 5), (3, 4), (3, 5), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(133, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0433_valid : lpqSparseCertificateCheck lpqOrder10Cert0433 = true := by
  decide +kernel

def lpqOrder10Cert0434 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1248,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (3, 4), (3, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (411, ((25 : ℚ) / (2 : ℚ))), (415, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0434_valid : lpqSparseCertificateCheck lpqOrder10Cert0434 = true := by
  decide +kernel

def lpqOrder10Cert0435 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1249,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (3, 4), (3, 5), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0435_valid : lpqSparseCertificateCheck lpqOrder10Cert0435 = true := by
  decide +kernel

def lpqOrder10Cert0436 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1250,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (6, 8), (6, 9), (7, 9)],
  weights := [25, 25, 49, 49, 25, 25, 25, 49, 25],
  dualCuts := [(414, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0436_valid : lpqSparseCertificateCheck lpqOrder10Cert0436 = true := by
  decide +kernel

def lpqOrder10Cert0437 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1251,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0437_valid : lpqSparseCertificateCheck lpqOrder10Cert0437 = true := by
  decide +kernel

def lpqOrder10Cert0438 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1252,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(415, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0438_valid : lpqSparseCertificateCheck lpqOrder10Cert0438 = true := by
  decide +kernel

def lpqOrder10Cert0439 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1253,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(6, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0439_valid : lpqSparseCertificateCheck lpqOrder10Cert0439 = true := by
  decide +kernel

def lpqOrder10Cert0440 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1260,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 2), (0, 3), (1, 9), (2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8)],
  weights := [25, 25, 25, 49, 49, 25, 49, 25, 49, 25],
  dualCuts := [(199, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0440_valid : lpqSparseCertificateCheck lpqOrder10Cert0440 = true := by
  decide +kernel

def lpqOrder10Cert0441 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1274,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(0, 2), (0, 3), (2, 9), (3, 9), (4, 8), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(134, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0441_valid : lpqSparseCertificateCheck lpqOrder10Cert0441 = true := by
  decide +kernel

def lpqOrder10Cert0442 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1277,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(0, 2), (0, 3), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(447, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0442_valid : lpqSparseCertificateCheck lpqOrder10Cert0442 = true := by
  decide +kernel

def lpqOrder10Cert0443 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1279,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0443_valid : lpqSparseCertificateCheck lpqOrder10Cert0443 = true := by
  decide +kernel

def lpqOrder10Cert0444 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1281,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0444_valid : lpqSparseCertificateCheck lpqOrder10Cert0444 = true := by
  decide +kernel

def lpqOrder10Cert0445 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1282,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0445_valid : lpqSparseCertificateCheck lpqOrder10Cert0445 = true := by
  decide +kernel

def lpqOrder10Cert0446 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1283,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0446_valid : lpqSparseCertificateCheck lpqOrder10Cert0446 = true := by
  decide +kernel

def lpqOrder10Cert0447 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1284,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0447_valid : lpqSparseCertificateCheck lpqOrder10Cert0447 = true := by
  decide +kernel

def lpqOrder10Cert0448 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1296,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(2, 9), (3, 9), (4, 8), (5, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0448_valid : lpqSparseCertificateCheck lpqOrder10Cert0448 = true := by
  decide +kernel

def lpqOrder10Cert0449 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1299,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0449_valid : lpqSparseCertificateCheck lpqOrder10Cert0449 = true := by
  decide +kernel

def lpqOrder10Cert0450 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1307,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (3, 4), (3, 5), (6, 8), (6, 9), (7, 9)],
  weights := [25, 25, 49, 49, 25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(4, ((1 : ℚ) / (2 : ℚ))), (282, ((24 : ℚ) / (1 : ℚ))), (410, ((1 : ℚ) / (2 : ℚ))), (414, ((1 : ℚ) / (2 : ℚ))), (479, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0450_valid : lpqSparseCertificateCheck lpqOrder10Cert0450 = true := by
  decide +kernel

def lpqOrder10Cert0451 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1308,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (3, 4), (3, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0451_valid : lpqSparseCertificateCheck lpqOrder10Cert0451 = true := by
  decide +kernel

def lpqOrder10Cert0452 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1310,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (4, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(8, ((24 : ℚ) / (1 : ℚ))), (414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0452_valid : lpqSparseCertificateCheck lpqOrder10Cert0452 = true := by
  decide +kernel

def lpqOrder10Cert0453 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1311,
  edges := [(0, 6), (0, 7), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (4, 5), (6, 8), (6, 9), (7, 8)],
  weights := [25, 25, 49, 25, 25, 25, 49, 25, 25],
  dualCuts := [(414, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0453_valid : lpqSparseCertificateCheck lpqOrder10Cert0453 = true := by
  decide +kernel

def lpqOrder10Cert0454 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1312,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (1, 4), (4, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(136, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0454_valid : lpqSparseCertificateCheck lpqOrder10Cert0454 = true := by
  decide +kernel

def lpqOrder10Cert0455 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1314,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0455_valid : lpqSparseCertificateCheck lpqOrder10Cert0455 = true := by
  decide +kernel

end Erdos23
