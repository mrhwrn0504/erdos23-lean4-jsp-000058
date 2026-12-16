module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2496 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6516,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2496_valid : lpqSparseCertificateCheck lpqOrder10Cert2496 = true := by
  decide +kernel

def lpqOrder10Cert2497 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6519,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2497_valid : lpqSparseCertificateCheck lpqOrder10Cert2497 = true := by
  decide +kernel

def lpqOrder10Cert2498 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6520,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 8), (7, 8)],
  demands := [(0, 2), (0, 3), (4, 9), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(327, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2498_valid : lpqSparseCertificateCheck lpqOrder10Cert2498 = true := by
  decide +kernel

def lpqOrder10Cert2499 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6521,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (5, 8), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(398, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2499_valid : lpqSparseCertificateCheck lpqOrder10Cert2499 = true := by
  decide +kernel

def lpqOrder10Cert2500 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6522,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 9), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2500_valid : lpqSparseCertificateCheck lpqOrder10Cert2500 = true := by
  decide +kernel

def lpqOrder10Cert2501 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6533,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2501_valid : lpqSparseCertificateCheck lpqOrder10Cert2501 = true := by
  decide +kernel

def lpqOrder10Cert2502 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6534,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2502_valid : lpqSparseCertificateCheck lpqOrder10Cert2502 = true := by
  decide +kernel

def lpqOrder10Cert2503 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6535,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2503_valid : lpqSparseCertificateCheck lpqOrder10Cert2503 = true := by
  decide +kernel

def lpqOrder10Cert2504 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6592,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 9)],
  demands := [(1, 3), (1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(334, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2504_valid : lpqSparseCertificateCheck lpqOrder10Cert2504 = true := by
  decide +kernel

def lpqOrder10Cert2505 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6593,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 9), (3, 9), (4, 7), (4, 8), (5, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2505_valid : lpqSparseCertificateCheck lpqOrder10Cert2505 = true := by
  decide +kernel

def lpqOrder10Cert2506 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6594,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(4, 7), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2506_valid : lpqSparseCertificateCheck lpqOrder10Cert2506 = true := by
  decide +kernel

def lpqOrder10Cert2507 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6607,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8)],
  demands := [(0, 4), (3, 4), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(169, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2507_valid : lpqSparseCertificateCheck lpqOrder10Cert2507 = true := by
  decide +kernel

def lpqOrder10Cert2508 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6609,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  demands := [(1, 4), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2508_valid : lpqSparseCertificateCheck lpqOrder10Cert2508 = true := by
  decide +kernel

def lpqOrder10Cert2509 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6612,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  demands := [(5, 7), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2509_valid : lpqSparseCertificateCheck lpqOrder10Cert2509 = true := by
  decide +kernel

def lpqOrder10Cert2510 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6614,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(1, 3), (3, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(198, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2510_valid : lpqSparseCertificateCheck lpqOrder10Cert2510 = true := by
  decide +kernel

def lpqOrder10Cert2511 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6615,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2511_valid : lpqSparseCertificateCheck lpqOrder10Cert2511 = true := by
  decide +kernel

def lpqOrder10Cert2512 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6616,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2512_valid : lpqSparseCertificateCheck lpqOrder10Cert2512 = true := by
  decide +kernel

def lpqOrder10Cert2513 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6630,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9)],
  demands := [(2, 4), (3, 4), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (198, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2513_valid : lpqSparseCertificateCheck lpqOrder10Cert2513 = true := by
  decide +kernel

def lpqOrder10Cert2514 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6632,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(1, 2), (1, 3), (4, 8)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2514_valid : lpqSparseCertificateCheck lpqOrder10Cert2514 = true := by
  decide +kernel

def lpqOrder10Cert2515 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6634,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [(1, 2), (1, 3)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2515_valid : lpqSparseCertificateCheck lpqOrder10Cert2515 = true := by
  decide +kernel

def lpqOrder10Cert2516 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6639,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 3), (3, 4), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(198, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2516_valid : lpqSparseCertificateCheck lpqOrder10Cert2516 = true := by
  decide +kernel

def lpqOrder10Cert2517 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6640,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 4), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2517_valid : lpqSparseCertificateCheck lpqOrder10Cert2517 = true := by
  decide +kernel

def lpqOrder10Cert2518 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6641,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2518_valid : lpqSparseCertificateCheck lpqOrder10Cert2518 = true := by
  decide +kernel

def lpqOrder10Cert2519 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6642,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2519_valid : lpqSparseCertificateCheck lpqOrder10Cert2519 = true := by
  decide +kernel

end Erdos23
