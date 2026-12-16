module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0456 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1315,
  edges := [(0, 6), (0, 7), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (6, 8), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0456_valid : lpqSparseCertificateCheck lpqOrder10Cert0456 = true := by
  decide +kernel

def lpqOrder10Cert0457 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1316,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 8), (7, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0457_valid : lpqSparseCertificateCheck lpqOrder10Cert0457 = true := by
  decide +kernel

def lpqOrder10Cert0458 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1324,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0458_valid : lpqSparseCertificateCheck lpqOrder10Cert0458 = true := by
  decide +kernel

def lpqOrder10Cert0459 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1328,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 4), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (414, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0459_valid : lpqSparseCertificateCheck lpqOrder10Cert0459 = true := by
  decide +kernel

def lpqOrder10Cert0460 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1329,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0460_valid : lpqSparseCertificateCheck lpqOrder10Cert0460 = true := by
  decide +kernel

def lpqOrder10Cert0461 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1330,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0461_valid : lpqSparseCertificateCheck lpqOrder10Cert0461 = true := by
  decide +kernel

def lpqOrder10Cert0462 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1331,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0462_valid : lpqSparseCertificateCheck lpqOrder10Cert0462 = true := by
  decide +kernel

def lpqOrder10Cert0463 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1332,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0463_valid : lpqSparseCertificateCheck lpqOrder10Cert0463 = true := by
  decide +kernel

def lpqOrder10Cert0464 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1352,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0464_valid : lpqSparseCertificateCheck lpqOrder10Cert0464 = true := by
  decide +kernel

def lpqOrder10Cert0465 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1353,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (4, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(415, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0465_valid : lpqSparseCertificateCheck lpqOrder10Cert0465 = true := by
  decide +kernel

def lpqOrder10Cert0466 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1354,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (4, 5), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0466_valid : lpqSparseCertificateCheck lpqOrder10Cert0466 = true := by
  decide +kernel

def lpqOrder10Cert0467 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1355,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (6, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0467_valid : lpqSparseCertificateCheck lpqOrder10Cert0467 = true := by
  decide +kernel

def lpqOrder10Cert0468 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1356,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(415, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0468_valid : lpqSparseCertificateCheck lpqOrder10Cert0468 = true := by
  decide +kernel

def lpqOrder10Cert0469 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1357,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0469_valid : lpqSparseCertificateCheck lpqOrder10Cert0469 = true := by
  decide +kernel

def lpqOrder10Cert0470 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1373,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0470_valid : lpqSparseCertificateCheck lpqOrder10Cert0470 = true := by
  decide +kernel

def lpqOrder10Cert0471 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1374,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0471_valid : lpqSparseCertificateCheck lpqOrder10Cert0471 = true := by
  decide +kernel

def lpqOrder10Cert0472 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1381,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0472_valid : lpqSparseCertificateCheck lpqOrder10Cert0472 = true := by
  decide +kernel

def lpqOrder10Cert0473 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1382,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0473_valid : lpqSparseCertificateCheck lpqOrder10Cert0473 = true := by
  decide +kernel

def lpqOrder10Cert0474 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1383,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (1, 5), (6, 8), (6, 9), (7, 9)],
  weights := [25, 25, 25, 49, 25, 25, 49, 25],
  dualCuts := [(414, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0474_valid : lpqSparseCertificateCheck lpqOrder10Cert0474 = true := by
  decide +kernel

def lpqOrder10Cert0475 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1384,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0475_valid : lpqSparseCertificateCheck lpqOrder10Cert0475 = true := by
  decide +kernel

def lpqOrder10Cert0476 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1386,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0476_valid : lpqSparseCertificateCheck lpqOrder10Cert0476 = true := by
  decide +kernel

def lpqOrder10Cert0477 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1387,
  edges := [(0, 6), (0, 7), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (6, 8), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0477_valid : lpqSparseCertificateCheck lpqOrder10Cert0477 = true := by
  decide +kernel

def lpqOrder10Cert0478 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1388,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 8), (7, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0478_valid : lpqSparseCertificateCheck lpqOrder10Cert0478 = true := by
  decide +kernel

def lpqOrder10Cert0479 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1392,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0479_valid : lpqSparseCertificateCheck lpqOrder10Cert0479 = true := by
  decide +kernel

end Erdos23
