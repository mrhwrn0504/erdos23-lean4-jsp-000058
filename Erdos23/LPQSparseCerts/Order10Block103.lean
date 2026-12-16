module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2472 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6367,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (2, 4), (2, 5), (3, 4), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2472_valid : lpqSparseCertificateCheck lpqOrder10Cert2472 = true := by
  decide +kernel

def lpqOrder10Cert2473 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6368,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 9), (5, 9)],
  demands := [(0, 3), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ))), (280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2473_valid : lpqSparseCertificateCheck lpqOrder10Cert2473 = true := by
  decide +kernel

def lpqOrder10Cert2474 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6369,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (8, 9)],
  demands := [(3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2474_valid : lpqSparseCertificateCheck lpqOrder10Cert2474 = true := by
  decide +kernel

def lpqOrder10Cert2475 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6374,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(2, 4), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2475_valid : lpqSparseCertificateCheck lpqOrder10Cert2475 = true := by
  decide +kernel

def lpqOrder10Cert2476 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6375,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2476_valid : lpqSparseCertificateCheck lpqOrder10Cert2476 = true := by
  decide +kernel

def lpqOrder10Cert2477 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6386,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9), (6, 8)],
  demands := [(1, 5), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(140, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2477_valid : lpqSparseCertificateCheck lpqOrder10Cert2477 = true := by
  decide +kernel

def lpqOrder10Cert2478 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6387,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (4, 9), (5, 8), (6, 8)],
  demands := [(1, 4), (2, 8), (3, 7), (3, 9), (4, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(165, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2478_valid : lpqSparseCertificateCheck lpqOrder10Cert2478 = true := by
  decide +kernel

def lpqOrder10Cert2479 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6388,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  demands := [(0, 2), (0, 3), (0, 4), (1, 4), (5, 7), (5, 8), (5, 9), (6, 8)],
  weights := [25, 25, 49, 25, 25, 49, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ))), (463, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2479_valid : lpqSparseCertificateCheck lpqOrder10Cert2479 = true := by
  decide +kernel

def lpqOrder10Cert2480 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6389,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2480_valid : lpqSparseCertificateCheck lpqOrder10Cert2480 = true := by
  decide +kernel

def lpqOrder10Cert2481 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6390,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2481_valid : lpqSparseCertificateCheck lpqOrder10Cert2481 = true := by
  decide +kernel

def lpqOrder10Cert2482 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6391,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 3), (1, 4), (5, 7), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2482_valid : lpqSparseCertificateCheck lpqOrder10Cert2482 = true := by
  decide +kernel

def lpqOrder10Cert2483 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6392,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2483_valid : lpqSparseCertificateCheck lpqOrder10Cert2483 = true := by
  decide +kernel

def lpqOrder10Cert2484 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6393,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 8), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2484_valid : lpqSparseCertificateCheck lpqOrder10Cert2484 = true := by
  decide +kernel

def lpqOrder10Cert2485 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6411,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (4, 7), (5, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (3, 5), (4, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25, 25],
  dualCuts := [(78, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2485_valid : lpqSparseCertificateCheck lpqOrder10Cert2485 = true := by
  decide +kernel

def lpqOrder10Cert2486 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6414,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(1, 3), (1, 4), (1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(156, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2486_valid : lpqSparseCertificateCheck lpqOrder10Cert2486 = true := by
  decide +kernel

def lpqOrder10Cert2487 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6415,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2487_valid : lpqSparseCertificateCheck lpqOrder10Cert2487 = true := by
  decide +kernel

def lpqOrder10Cert2488 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6416,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2488_valid : lpqSparseCertificateCheck lpqOrder10Cert2488 = true := by
  decide +kernel

def lpqOrder10Cert2489 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6428,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 8)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2489_valid : lpqSparseCertificateCheck lpqOrder10Cert2489 = true := by
  decide +kernel

def lpqOrder10Cert2490 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6437,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2490_valid : lpqSparseCertificateCheck lpqOrder10Cert2490 = true := by
  decide +kernel

def lpqOrder10Cert2491 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6503,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 4), (5, 6), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2491_valid : lpqSparseCertificateCheck lpqOrder10Cert2491 = true := by
  decide +kernel

def lpqOrder10Cert2492 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6504,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 4), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2492_valid : lpqSparseCertificateCheck lpqOrder10Cert2492 = true := by
  decide +kernel

def lpqOrder10Cert2493 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6505,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 9)],
  demands := [(1, 4), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2493_valid : lpqSparseCertificateCheck lpqOrder10Cert2493 = true := by
  decide +kernel

def lpqOrder10Cert2494 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6506,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2494_valid : lpqSparseCertificateCheck lpqOrder10Cert2494 = true := by
  decide +kernel

def lpqOrder10Cert2495 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6507,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2495_valid : lpqSparseCertificateCheck lpqOrder10Cert2495 = true := by
  decide +kernel

end Erdos23
