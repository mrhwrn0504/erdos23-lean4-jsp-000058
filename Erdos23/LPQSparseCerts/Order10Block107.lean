module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2568 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6851,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2568_valid : lpqSparseCertificateCheck lpqOrder10Cert2568 = true := by
  decide +kernel

def lpqOrder10Cert2569 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6873,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  demands := [(1, 4), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2569_valid : lpqSparseCertificateCheck lpqOrder10Cert2569 = true := by
  decide +kernel

def lpqOrder10Cert2570 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6874,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  demands := [(5, 7), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2570_valid : lpqSparseCertificateCheck lpqOrder10Cert2570 = true := by
  decide +kernel

def lpqOrder10Cert2571 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6883,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 3), (1, 4), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(97, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2571_valid : lpqSparseCertificateCheck lpqOrder10Cert2571 = true := by
  decide +kernel

def lpqOrder10Cert2572 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6884,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 3), (1, 4), (5, 6), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2572_valid : lpqSparseCertificateCheck lpqOrder10Cert2572 = true := by
  decide +kernel

def lpqOrder10Cert2573 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6886,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 8), (7, 8), (8, 9)],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2573_valid : lpqSparseCertificateCheck lpqOrder10Cert2573 = true := by
  decide +kernel

def lpqOrder10Cert2574 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6888,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2574_valid : lpqSparseCertificateCheck lpqOrder10Cert2574 = true := by
  decide +kernel

def lpqOrder10Cert2575 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6895,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2575_valid : lpqSparseCertificateCheck lpqOrder10Cert2575 = true := by
  decide +kernel

def lpqOrder10Cert2576 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6896,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2576_valid : lpqSparseCertificateCheck lpqOrder10Cert2576 = true := by
  decide +kernel

def lpqOrder10Cert2577 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6897,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2577_valid : lpqSparseCertificateCheck lpqOrder10Cert2577 = true := by
  decide +kernel

def lpqOrder10Cert2578 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6905,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2578_valid : lpqSparseCertificateCheck lpqOrder10Cert2578 = true := by
  decide +kernel

def lpqOrder10Cert2579 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6906,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(3, 4), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2579_valid : lpqSparseCertificateCheck lpqOrder10Cert2579 = true := by
  decide +kernel

def lpqOrder10Cert2580 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6907,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (3, 4), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2580_valid : lpqSparseCertificateCheck lpqOrder10Cert2580 = true := by
  decide +kernel

def lpqOrder10Cert2581 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6908,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2581_valid : lpqSparseCertificateCheck lpqOrder10Cert2581 = true := by
  decide +kernel

def lpqOrder10Cert2582 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6909,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2582_valid : lpqSparseCertificateCheck lpqOrder10Cert2582 = true := by
  decide +kernel

def lpqOrder10Cert2583 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6918,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2583_valid : lpqSparseCertificateCheck lpqOrder10Cert2583 = true := by
  decide +kernel

def lpqOrder10Cert2584 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6919,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2584_valid : lpqSparseCertificateCheck lpqOrder10Cert2584 = true := by
  decide +kernel

def lpqOrder10Cert2585 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6929,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 8)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2585_valid : lpqSparseCertificateCheck lpqOrder10Cert2585 = true := by
  decide +kernel

def lpqOrder10Cert2586 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6936,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2586_valid : lpqSparseCertificateCheck lpqOrder10Cert2586 = true := by
  decide +kernel

def lpqOrder10Cert2587 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7031,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2587_valid : lpqSparseCertificateCheck lpqOrder10Cert2587 = true := by
  decide +kernel

def lpqOrder10Cert2588 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7032,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2588_valid : lpqSparseCertificateCheck lpqOrder10Cert2588 = true := by
  decide +kernel

def lpqOrder10Cert2589 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7035,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2589_valid : lpqSparseCertificateCheck lpqOrder10Cert2589 = true := by
  decide +kernel

def lpqOrder10Cert2590 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7036,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2590_valid : lpqSparseCertificateCheck lpqOrder10Cert2590 = true := by
  decide +kernel

def lpqOrder10Cert2591 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7058,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 9)],
  demands := [(0, 3), (0, 4), (1, 4), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(334, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2591_valid : lpqSparseCertificateCheck lpqOrder10Cert2591 = true := by
  decide +kernel

end Erdos23
