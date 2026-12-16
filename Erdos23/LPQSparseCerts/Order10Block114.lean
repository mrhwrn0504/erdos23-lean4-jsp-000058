module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2736 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7664,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(3, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2736_valid : lpqSparseCertificateCheck lpqOrder10Cert2736 = true := by
  decide +kernel

def lpqOrder10Cert2737 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7665,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (3, 4), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2737_valid : lpqSparseCertificateCheck lpqOrder10Cert2737 = true := by
  decide +kernel

def lpqOrder10Cert2738 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7666,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2738_valid : lpqSparseCertificateCheck lpqOrder10Cert2738 = true := by
  decide +kernel

def lpqOrder10Cert2739 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7674,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8)],
  demands := [(3, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2739_valid : lpqSparseCertificateCheck lpqOrder10Cert2739 = true := by
  decide +kernel

def lpqOrder10Cert2740 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7675,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  demands := [(2, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2740_valid : lpqSparseCertificateCheck lpqOrder10Cert2740 = true := by
  decide +kernel

def lpqOrder10Cert2741 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7676,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  demands := [(0, 4), (5, 6), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2741_valid : lpqSparseCertificateCheck lpqOrder10Cert2741 = true := by
  decide +kernel

def lpqOrder10Cert2742 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7677,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2742_valid : lpqSparseCertificateCheck lpqOrder10Cert2742 = true := by
  decide +kernel

def lpqOrder10Cert2743 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7684,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2743_valid : lpqSparseCertificateCheck lpqOrder10Cert2743 = true := by
  decide +kernel

def lpqOrder10Cert2744 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7685,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2744_valid : lpqSparseCertificateCheck lpqOrder10Cert2744 = true := by
  decide +kernel

def lpqOrder10Cert2745 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7687,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 7), (7, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2745_valid : lpqSparseCertificateCheck lpqOrder10Cert2745 = true := by
  decide +kernel

def lpqOrder10Cert2746 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7688,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2746_valid : lpqSparseCertificateCheck lpqOrder10Cert2746 = true := by
  decide +kernel

def lpqOrder10Cert2747 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7692,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (4, 9), (6, 9), (7, 9)],
  demands := [(0, 3), (2, 3), (4, 5), (4, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2747_valid : lpqSparseCertificateCheck lpqOrder10Cert2747 = true := by
  decide +kernel

def lpqOrder10Cert2748 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7693,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(1, 4), (3, 4), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2748_valid : lpqSparseCertificateCheck lpqOrder10Cert2748 = true := by
  decide +kernel

def lpqOrder10Cert2749 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7694,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(2, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2749_valid : lpqSparseCertificateCheck lpqOrder10Cert2749 = true := by
  decide +kernel

def lpqOrder10Cert2750 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7695,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 8)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2750_valid : lpqSparseCertificateCheck lpqOrder10Cert2750 = true := by
  decide +kernel

def lpqOrder10Cert2751 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7696,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2751_valid : lpqSparseCertificateCheck lpqOrder10Cert2751 = true := by
  decide +kernel

def lpqOrder10Cert2752 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7705,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2752_valid : lpqSparseCertificateCheck lpqOrder10Cert2752 = true := by
  decide +kernel

def lpqOrder10Cert2753 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7706,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(3, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2753_valid : lpqSparseCertificateCheck lpqOrder10Cert2753 = true := by
  decide +kernel

def lpqOrder10Cert2754 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7707,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2754_valid : lpqSparseCertificateCheck lpqOrder10Cert2754 = true := by
  decide +kernel

def lpqOrder10Cert2755 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7712,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(2, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2755_valid : lpqSparseCertificateCheck lpqOrder10Cert2755 = true := by
  decide +kernel

def lpqOrder10Cert2756 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7713,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2756_valid : lpqSparseCertificateCheck lpqOrder10Cert2756 = true := by
  decide +kernel

def lpqOrder10Cert2757 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7717,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2757_valid : lpqSparseCertificateCheck lpqOrder10Cert2757 = true := by
  decide +kernel

def lpqOrder10Cert2758 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7722,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2758_valid : lpqSparseCertificateCheck lpqOrder10Cert2758 = true := by
  decide +kernel

def lpqOrder10Cert2759 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7723,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 8)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2759_valid : lpqSparseCertificateCheck lpqOrder10Cert2759 = true := by
  decide +kernel

end Erdos23
