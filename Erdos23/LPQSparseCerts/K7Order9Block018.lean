module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0432 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1139,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 3), (2, 4), (2, 7), (2, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(1, 3), (1, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0432_valid : lpqSparseCertificateCheck lpqK7Order9Cert0432 = true := by
  decide +kernel

def lpqK7Order9Cert0433 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1140,
  edges := [(0, 4), (0, 7), (0, 8), (1, 2), (1, 7), (1, 8), (2, 3), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6)],
  demands := [(1, 5), (1, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0433_valid : lpqSparseCertificateCheck lpqK7Order9Cert0433 = true := by
  decide +kernel

def lpqK7Order9Cert0434 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1141,
  edges := [(0, 7), (0, 8), (1, 2), (1, 5), (1, 6), (2, 3), (2, 4), (2, 7), (2, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0434_valid : lpqSparseCertificateCheck lpqK7Order9Cert0434 = true := by
  decide +kernel

def lpqK7Order9Cert0435 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1144,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (3, 7), (3, 8), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(1, 2), (2, 4)],
  weights := [25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0435_valid : lpqSparseCertificateCheck lpqK7Order9Cert0435 = true := by
  decide +kernel

def lpqK7Order9Cert0436 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1145,
  edges := [(0, 8), (1, 6), (1, 7), (2, 5), (2, 8), (3, 4), (3, 8), (4, 6), (4, 7), (5, 6), (5, 7), (7, 8)],
  demands := [(0, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0436_valid : lpqSparseCertificateCheck lpqK7Order9Cert0436 = true := by
  decide +kernel

def lpqK7Order9Cert0437 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1146,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0437_valid : lpqSparseCertificateCheck lpqK7Order9Cert0437 = true := by
  decide +kernel

def lpqK7Order9Cert0438 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1148,
  edges := [(0, 6), (1, 5), (2, 4), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0438_valid : lpqSparseCertificateCheck lpqK7Order9Cert0438 = true := by
  decide +kernel

def lpqK7Order9Cert0439 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1150,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0439_valid : lpqSparseCertificateCheck lpqK7Order9Cert0439 = true := by
  decide +kernel

def lpqK7Order9Cert0440 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1151,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0440_valid : lpqSparseCertificateCheck lpqK7Order9Cert0440 = true := by
  decide +kernel

def lpqK7Order9Cert0441 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1152,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(1, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0441_valid : lpqSparseCertificateCheck lpqK7Order9Cert0441 = true := by
  decide +kernel

def lpqK7Order9Cert0442 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1153,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0442_valid : lpqSparseCertificateCheck lpqK7Order9Cert0442 = true := by
  decide +kernel

def lpqK7Order9Cert0443 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1154,
  edges := [(0, 5), (0, 6), (1, 4), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0443_valid : lpqSparseCertificateCheck lpqK7Order9Cert0443 = true := by
  decide +kernel

def lpqK7Order9Cert0444 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1155,
  edges := [(0, 4), (0, 6), (1, 3), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 6), (3, 5), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0444_valid : lpqSparseCertificateCheck lpqK7Order9Cert0444 = true := by
  decide +kernel

def lpqK7Order9Cert0445 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1156,
  edges := [(0, 7), (0, 8), (1, 2), (1, 7), (1, 8), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0445_valid : lpqSparseCertificateCheck lpqK7Order9Cert0445 = true := by
  decide +kernel

def lpqK7Order9Cert0446 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1166,
  edges := [(0, 7), (0, 8), (1, 6), (2, 4), (3, 5), (3, 7), (3, 8), (4, 5), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 4), (1, 2), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(10, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0446_valid : lpqSparseCertificateCheck lpqK7Order9Cert0446 = true := by
  decide +kernel

def lpqK7Order9Cert0447 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1167,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5), (6, 7), (6, 8)],
  demands := [(0, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0447_valid : lpqSparseCertificateCheck lpqK7Order9Cert0447 = true := by
  decide +kernel

def lpqK7Order9Cert0448 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1168,
  edges := [(0, 8), (1, 4), (1, 8), (2, 3), (2, 7), (3, 6), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 2), (1, 2), (3, 4)],
  weights := [25, 25, 25],
  dualCuts := [(102, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0448_valid : lpqSparseCertificateCheck lpqK7Order9Cert0448 = true := by
  decide +kernel

def lpqK7Order9Cert0449 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1169,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0449_valid : lpqSparseCertificateCheck lpqK7Order9Cert0449 = true := by
  decide +kernel

def lpqK7Order9Cert0450 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1175,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8), (4, 5), (5, 6)],
  demands := [(0, 3), (1, 7), (1, 8)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0450_valid : lpqSparseCertificateCheck lpqK7Order9Cert0450 = true := by
  decide +kernel

def lpqK7Order9Cert0451 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1177,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0451_valid : lpqSparseCertificateCheck lpqK7Order9Cert0451 = true := by
  decide +kernel

def lpqK7Order9Cert0452 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1178,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (3, 7), (3, 8), (4, 6), (5, 7), (5, 8)],
  demands := [(0, 6), (1, 2), (1, 7), (1, 8), (2, 4), (5, 6)],
  weights := [25, 49, 25, 25, 25, 25],
  dualCuts := [(41, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0452_valid : lpqSparseCertificateCheck lpqK7Order9Cert0452 = true := by
  decide +kernel

def lpqK7Order9Cert0453 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1179,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8)],
  demands := [(0, 1), (1, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(49, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0453_valid : lpqSparseCertificateCheck lpqK7Order9Cert0453 = true := by
  decide +kernel

def lpqK7Order9Cert0454 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1181,
  edges := [(0, 7), (0, 8), (1, 5), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 6), (6, 7), (6, 8)],
  demands := [(0, 5), (1, 4), (1, 7), (1, 8), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(19, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0454_valid : lpqSparseCertificateCheck lpqK7Order9Cert0454 = true := by
  decide +kernel

def lpqK7Order9Cert0455 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1182,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6)],
  demands := [(0, 1), (0, 3), (1, 2), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [49, 25, 25, 25, 25, 25, 25],
  dualCuts := [(53, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0455_valid : lpqSparseCertificateCheck lpqK7Order9Cert0455 = true := by
  decide +kernel

end Erdos23
