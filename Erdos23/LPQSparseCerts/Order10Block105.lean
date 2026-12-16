module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2520 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6658,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (1, 3), (1, 4), (5, 7), (5, 8), (6, 8), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (99, ((25 : ℚ) / (2 : ℚ))), (398, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2520_valid : lpqSparseCertificateCheck lpqOrder10Cert2520 = true := by
  decide +kernel

def lpqOrder10Cert2521 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6660,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9)],
  demands := [(1, 3), (1, 4), (5, 6), (5, 7), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2521_valid : lpqSparseCertificateCheck lpqOrder10Cert2521 = true := by
  decide +kernel

def lpqOrder10Cert2522 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6662,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(0, 2), (0, 3), (4, 8), (5, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(198, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2522_valid : lpqSparseCertificateCheck lpqOrder10Cert2522 = true := by
  decide +kernel

def lpqOrder10Cert2523 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6663,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2523_valid : lpqSparseCertificateCheck lpqOrder10Cert2523 = true := by
  decide +kernel

def lpqOrder10Cert2524 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6664,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2524_valid : lpqSparseCertificateCheck lpqOrder10Cert2524 = true := by
  decide +kernel

def lpqOrder10Cert2525 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6669,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(1, 2), (1, 3), (4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2525_valid : lpqSparseCertificateCheck lpqOrder10Cert2525 = true := by
  decide +kernel

def lpqOrder10Cert2526 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6670,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2526_valid : lpqSparseCertificateCheck lpqOrder10Cert2526 = true := by
  decide +kernel

def lpqOrder10Cert2527 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6671,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(0, 2), (0, 3), (4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2527_valid : lpqSparseCertificateCheck lpqOrder10Cert2527 = true := by
  decide +kernel

def lpqOrder10Cert2528 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6672,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (5, 8), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 49, 25, 25],
  dualCuts := [(396, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2528_valid : lpqSparseCertificateCheck lpqOrder10Cert2528 = true := by
  decide +kernel

def lpqOrder10Cert2529 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6673,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2529_valid : lpqSparseCertificateCheck lpqOrder10Cert2529 = true := by
  decide +kernel

def lpqOrder10Cert2530 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6680,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7)],
  demands := [(0, 4), (1, 3), (1, 4), (5, 6), (5, 7), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (334, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2530_valid : lpqSparseCertificateCheck lpqOrder10Cert2530 = true := by
  decide +kernel

def lpqOrder10Cert2531 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6681,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 3), (1, 4), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2531_valid : lpqSparseCertificateCheck lpqOrder10Cert2531 = true := by
  decide +kernel

def lpqOrder10Cert2532 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6682,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 4), (1, 3), (3, 4), (5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (3 : ℚ))), (68, ((25 : ℚ) / (3 : ℚ))), (297, ((25 : ℚ) / (3 : ℚ))), (462, ((25 : ℚ) / (3 : ℚ)))],
  dualUpper := [],
  recordedValue := ((200 : ℚ) / (3 : ℚ))
}
theorem lpqOrder10Cert2532_valid : lpqSparseCertificateCheck lpqOrder10Cert2532 = true := by
  decide +kernel

def lpqOrder10Cert2533 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6683,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (3, 4), (5, 7), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ))), (4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2533_valid : lpqSparseCertificateCheck lpqOrder10Cert2533 = true := by
  decide +kernel

def lpqOrder10Cert2534 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6684,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 4), (3, 4), (5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2534_valid : lpqSparseCertificateCheck lpqOrder10Cert2534 = true := by
  decide +kernel

def lpqOrder10Cert2535 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6685,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (1, 3), (3, 4), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2535_valid : lpqSparseCertificateCheck lpqOrder10Cert2535 = true := by
  decide +kernel

def lpqOrder10Cert2536 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6686,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2536_valid : lpqSparseCertificateCheck lpqOrder10Cert2536 = true := by
  decide +kernel

def lpqOrder10Cert2537 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6687,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 3), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2537_valid : lpqSparseCertificateCheck lpqOrder10Cert2537 = true := by
  decide +kernel

def lpqOrder10Cert2538 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6688,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2538_valid : lpqSparseCertificateCheck lpqOrder10Cert2538 = true := by
  decide +kernel

def lpqOrder10Cert2539 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6689,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2539_valid : lpqSparseCertificateCheck lpqOrder10Cert2539 = true := by
  decide +kernel

def lpqOrder10Cert2540 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6712,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (5, 9)],
  demands := [(0, 4), (1, 3), (1, 4), (1, 5), (2, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (78, ((25 : ℚ) / (2 : ℚ))), (348, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2540_valid : lpqSparseCertificateCheck lpqOrder10Cert2540 = true := by
  decide +kernel

def lpqOrder10Cert2541 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6715,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2541_valid : lpqSparseCertificateCheck lpqOrder10Cert2541 = true := by
  decide +kernel

def lpqOrder10Cert2542 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6716,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2542_valid : lpqSparseCertificateCheck lpqOrder10Cert2542 = true := by
  decide +kernel

def lpqOrder10Cert2543 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6726,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 9)],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(334, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2543_valid : lpqSparseCertificateCheck lpqOrder10Cert2543 = true := by
  decide +kernel

end Erdos23
