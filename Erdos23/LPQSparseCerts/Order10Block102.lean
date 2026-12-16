module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2448 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6293,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (5, 9), (7, 8)],
  demands := [(0, 4), (0, 7), (1, 9), (2, 6), (3, 5), (3, 6), (4, 9), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(207, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2448_valid : lpqSparseCertificateCheck lpqOrder10Cert2448 = true := by
  decide +kernel

def lpqOrder10Cert2449 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6294,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 3), (1, 4), (2, 4), (5, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2449_valid : lpqSparseCertificateCheck lpqOrder10Cert2449 = true := by
  decide +kernel

def lpqOrder10Cert2450 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6295,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  demands := [(1, 3), (1, 4), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2450_valid : lpqSparseCertificateCheck lpqOrder10Cert2450 = true := by
  decide +kernel

def lpqOrder10Cert2451 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6296,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 9), (2, 9), (3, 9), (4, 6), (4, 7), (4, 8), (5, 7)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2451_valid : lpqSparseCertificateCheck lpqOrder10Cert2451 = true := by
  decide +kernel

def lpqOrder10Cert2452 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6297,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (8, 9)],
  demands := [(4, 6), (4, 7), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2452_valid : lpqSparseCertificateCheck lpqOrder10Cert2452 = true := by
  decide +kernel

def lpqOrder10Cert2453 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6320,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(2, 4), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2453_valid : lpqSparseCertificateCheck lpqOrder10Cert2453 = true := by
  decide +kernel

def lpqOrder10Cert2454 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6321,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 3), (1, 4), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(97, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2454_valid : lpqSparseCertificateCheck lpqOrder10Cert2454 = true := by
  decide +kernel

def lpqOrder10Cert2455 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6322,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2455_valid : lpqSparseCertificateCheck lpqOrder10Cert2455 = true := by
  decide +kernel

def lpqOrder10Cert2456 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6323,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2456_valid : lpqSparseCertificateCheck lpqOrder10Cert2456 = true := by
  decide +kernel

def lpqOrder10Cert2457 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6334,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2457_valid : lpqSparseCertificateCheck lpqOrder10Cert2457 = true := by
  decide +kernel

def lpqOrder10Cert2458 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6341,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(3, 9), (4, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2458_valid : lpqSparseCertificateCheck lpqOrder10Cert2458 = true := by
  decide +kernel

def lpqOrder10Cert2459 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6343,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2459_valid : lpqSparseCertificateCheck lpqOrder10Cert2459 = true := by
  decide +kernel

def lpqOrder10Cert2460 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6345,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 1), (0, 3), (0, 4), (1, 4), (5, 6), (5, 8), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ))), (431, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2460_valid : lpqSparseCertificateCheck lpqOrder10Cert2460 = true := by
  decide +kernel

def lpqOrder10Cert2461 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6346,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 3), (1, 4), (2, 4), (5, 7), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 49, 25, 25, 25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ))), (4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2461_valid : lpqSparseCertificateCheck lpqOrder10Cert2461 = true := by
  decide +kernel

def lpqOrder10Cert2462 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6347,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 9), (5, 9)],
  demands := [(0, 3), (1, 3), (1, 9), (2, 9), (3, 9), (4, 6), (4, 7), (4, 8), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 49, 25, 49, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ))), (264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2462_valid : lpqSparseCertificateCheck lpqOrder10Cert2462 = true := by
  decide +kernel

def lpqOrder10Cert2463 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6348,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (2, 4), (5, 7), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2463_valid : lpqSparseCertificateCheck lpqOrder10Cert2463 = true := by
  decide +kernel

def lpqOrder10Cert2464 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6349,
  edges := [(0, 5), (0, 6), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (1, 3), (3, 4), (5, 7), (5, 8), (5, 9), (6, 7), (6, 8)],
  weights := [25, 49, 25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(198, ((24 : ℚ) / (1 : ℚ))), (462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2464_valid : lpqSparseCertificateCheck lpqOrder10Cert2464 = true := by
  decide +kernel

def lpqOrder10Cert2465 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6350,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 9), (2, 9), (3, 9), (4, 6), (4, 7), (4, 8), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(33, ((1 : ℚ) / (2 : ℚ))), (198, ((49 : ℚ) / (2 : ℚ))), (280, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2465_valid : lpqSparseCertificateCheck lpqOrder10Cert2465 = true := by
  decide +kernel

def lpqOrder10Cert2466 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6351,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (5, 7), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (2 : ℚ))), (268, ((25 : ℚ) / (2 : ℚ))), (463, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2466_valid : lpqSparseCertificateCheck lpqOrder10Cert2466 = true := by
  decide +kernel

def lpqOrder10Cert2467 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6352,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (5, 7), (5, 8), (5, 9), (6, 8), (6, 9), (7, 9)],
  weights := [25, 49, 49, 25, 25, 25, 49, 81, 25, 49, 25],
  dualCuts := [(396, ((25 : ℚ) / (1 : ℚ))), (462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((31 : ℚ) / (1 : ℚ)))],
  recordedValue := ((81 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2467_valid : lpqSparseCertificateCheck lpqOrder10Cert2467 = true := by
  decide +kernel

def lpqOrder10Cert2468 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6353,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 3), (1, 4), (5, 7), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (97, ((25 : ℚ) / (2 : ℚ))), (268, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2468_valid : lpqSparseCertificateCheck lpqOrder10Cert2468 = true := by
  decide +kernel

def lpqOrder10Cert2469 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6354,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((24 : ℚ) / (1 : ℚ))), (7, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2469_valid : lpqSparseCertificateCheck lpqOrder10Cert2469 = true := by
  decide +kernel

def lpqOrder10Cert2470 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6355,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(256, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2470_valid : lpqSparseCertificateCheck lpqOrder10Cert2470 = true := by
  decide +kernel

def lpqOrder10Cert2471 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6366,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ))), (479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2471_valid : lpqSparseCertificateCheck lpqOrder10Cert2471 = true := by
  decide +kernel

end Erdos23
