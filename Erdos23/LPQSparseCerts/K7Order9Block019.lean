module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0456 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1183,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 3), (2, 6), (3, 4), (4, 5), (4, 6), (5, 7), (5, 8)],
  demands := [(0, 3), (0, 6), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(46, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0456_valid : lpqSparseCertificateCheck lpqK7Order9Cert0456 = true := by
  decide +kernel

def lpqK7Order9Cert0457 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1184,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 3), (2, 7), (2, 8), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 1), (1, 2)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0457_valid : lpqSparseCertificateCheck lpqK7Order9Cert0457 = true := by
  decide +kernel

def lpqK7Order9Cert0458 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1185,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6)],
  demands := [(0, 1), (0, 5), (0, 6), (1, 2), (4, 7), (4, 8)],
  weights := [49, 25, 25, 25, 25, 25],
  dualCuts := [(61, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0458_valid : lpqSparseCertificateCheck lpqK7Order9Cert0458 = true := by
  decide +kernel

def lpqK7Order9Cert0459 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1188,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (2, 7), (2, 8), (3, 5), (3, 6), (4, 7), (4, 8)],
  demands := [(0, 5), (0, 6), (1, 3), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(52, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0459_valid : lpqSparseCertificateCheck lpqK7Order9Cert0459 = true := by
  decide +kernel

def lpqK7Order9Cert0460 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1189,
  edges := [(0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (2, 3), (2, 7), (2, 8), (3, 4), (4, 7), (4, 8)],
  demands := [(0, 5), (0, 6), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(49, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0460_valid : lpqSparseCertificateCheck lpqK7Order9Cert0460 = true := by
  decide +kernel

def lpqK7Order9Cert0461 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1191,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6)],
  demands := [(0, 1), (0, 5), (0, 6)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0461_valid : lpqSparseCertificateCheck lpqK7Order9Cert0461 = true := by
  decide +kernel

def lpqK7Order9Cert0462 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1192,
  edges := [(0, 8), (1, 4), (2, 3), (2, 7), (3, 6), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 2), (1, 2), (1, 6), (3, 4)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0462_valid : lpqSparseCertificateCheck lpqK7Order9Cert0462 = true := by
  decide +kernel

def lpqK7Order9Cert0463 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1193,
  edges := [(0, 7), (1, 4), (1, 8), (2, 3), (2, 8), (3, 6), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 2), (3, 4)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0463_valid : lpqSparseCertificateCheck lpqK7Order9Cert0463 = true := by
  decide +kernel

def lpqK7Order9Cert0464 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1194,
  edges := [(0, 4), (1, 7), (1, 8), (2, 3), (2, 8), (3, 6), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 2), (0, 6), (3, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(247, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0464_valid : lpqSparseCertificateCheck lpqK7Order9Cert0464 = true := by
  decide +kernel

def lpqK7Order9Cert0465 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1195,
  edges := [(0, 7), (0, 8), (1, 6), (1, 8), (2, 6), (2, 7), (3, 5), (3, 8), (4, 5), (4, 7)],
  demands := [(1, 4), (2, 3), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(35, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0465_valid : lpqSparseCertificateCheck lpqK7Order9Cert0465 = true := by
  decide +kernel

def lpqK7Order9Cert0466 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1196,
  edges := [(0, 7), (0, 8), (1, 5), (1, 8), (2, 5), (2, 7), (3, 4), (3, 8), (4, 6), (6, 7), (6, 8)],
  demands := [(2, 3), (4, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0466_valid : lpqSparseCertificateCheck lpqK7Order9Cert0466 = true := by
  decide +kernel

def lpqK7Order9Cert0467 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1197,
  edges := [(0, 7), (0, 8), (1, 4), (1, 8), (2, 3), (2, 8), (3, 6), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(3, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0467_valid : lpqSparseCertificateCheck lpqK7Order9Cert0467 = true := by
  decide +kernel

def lpqK7Order9Cert0468 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1202,
  edges := [(0, 7), (0, 8), (1, 6), (2, 3), (2, 5), (3, 4), (4, 5), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 2), (1, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0468_valid : lpqSparseCertificateCheck lpqK7Order9Cert0468 = true := by
  decide +kernel

def lpqK7Order9Cert0469 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1203,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (3, 4), (3, 7), (3, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 2), (1, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(10, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0469_valid : lpqSparseCertificateCheck lpqK7Order9Cert0469 = true := by
  decide +kernel

def lpqK7Order9Cert0470 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1204,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0470_valid : lpqSparseCertificateCheck lpqK7Order9Cert0470 = true := by
  decide +kernel

def lpqK7Order9Cert0471 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1205,
  edges := [(0, 7), (0, 8), (1, 4), (1, 8), (2, 3), (2, 7), (3, 6), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(1, 2), (3, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0471_valid : lpqSparseCertificateCheck lpqK7Order9Cert0471 = true := by
  decide +kernel

def lpqK7Order9Cert0472 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1206,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 3), (2, 6), (3, 4), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0472_valid : lpqSparseCertificateCheck lpqK7Order9Cert0472 = true := by
  decide +kernel

def lpqK7Order9Cert0473 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1207,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 3), (2, 4), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0473_valid : lpqSparseCertificateCheck lpqK7Order9Cert0473 = true := by
  decide +kernel

def lpqK7Order9Cert0474 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1212,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (4, 7), (4, 8)],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0474_valid : lpqSparseCertificateCheck lpqK7Order9Cert0474 = true := by
  decide +kernel

def lpqK7Order9Cert0475 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1214,
  edges := [(0, 4), (1, 4), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0475_valid : lpqSparseCertificateCheck lpqK7Order9Cert0475 = true := by
  decide +kernel

def lpqK7Order9Cert0476 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1216,
  edges := [(0, 4), (1, 4), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0476_valid : lpqSparseCertificateCheck lpqK7Order9Cert0476 = true := by
  decide +kernel

def lpqK7Order9Cert0477 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1222,
  edges := [(0, 5), (0, 6), (1, 2), (1, 6), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6)],
  demands := [(2, 7), (2, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0477_valid : lpqSparseCertificateCheck lpqK7Order9Cert0477 = true := by
  decide +kernel

def lpqK7Order9Cert0478 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1223,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 7), (3, 8), (4, 5), (4, 6)],
  demands := [(0, 1), (0, 3), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0478_valid : lpqSparseCertificateCheck lpqK7Order9Cert0478 = true := by
  decide +kernel

def lpqK7Order9Cert0479 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1227,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 1), (1, 2)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0479_valid : lpqSparseCertificateCheck lpqK7Order9Cert0479 = true := by
  decide +kernel

end Erdos23
