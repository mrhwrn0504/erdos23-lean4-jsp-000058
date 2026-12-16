module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2760 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7728,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2760_valid : lpqSparseCertificateCheck lpqOrder10Cert2760 = true := by
  decide +kernel

def lpqOrder10Cert2761 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7811,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  demands := [(1, 3), (3, 4), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(36, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2761_valid : lpqSparseCertificateCheck lpqOrder10Cert2761 = true := by
  decide +kernel

def lpqOrder10Cert2762 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7812,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(1, 4), (3, 4), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2762_valid : lpqSparseCertificateCheck lpqOrder10Cert2762 = true := by
  decide +kernel

def lpqOrder10Cert2763 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7813,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (1, 3), (3, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2763_valid : lpqSparseCertificateCheck lpqOrder10Cert2763 = true := by
  decide +kernel

def lpqOrder10Cert2764 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7814,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2764_valid : lpqSparseCertificateCheck lpqOrder10Cert2764 = true := by
  decide +kernel

def lpqOrder10Cert2765 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7824,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2765_valid : lpqSparseCertificateCheck lpqOrder10Cert2765 = true := by
  decide +kernel

def lpqOrder10Cert2766 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7825,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 4), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2766_valid : lpqSparseCertificateCheck lpqOrder10Cert2766 = true := by
  decide +kernel

def lpqOrder10Cert2767 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7827,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2767_valid : lpqSparseCertificateCheck lpqOrder10Cert2767 = true := by
  decide +kernel

def lpqOrder10Cert2768 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7828,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  demands := [(1, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2768_valid : lpqSparseCertificateCheck lpqOrder10Cert2768 = true := by
  decide +kernel

def lpqOrder10Cert2769 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7829,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2769_valid : lpqSparseCertificateCheck lpqOrder10Cert2769 = true := by
  decide +kernel

def lpqOrder10Cert2770 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7834,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 3), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2770_valid : lpqSparseCertificateCheck lpqOrder10Cert2770 = true := by
  decide +kernel

def lpqOrder10Cert2771 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7835,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 3), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2771_valid : lpqSparseCertificateCheck lpqOrder10Cert2771 = true := by
  decide +kernel

def lpqOrder10Cert2772 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7837,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9), (6, 7), (7, 8), (7, 9)],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2772_valid : lpqSparseCertificateCheck lpqOrder10Cert2772 = true := by
  decide +kernel

def lpqOrder10Cert2773 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7839,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2773_valid : lpqSparseCertificateCheck lpqOrder10Cert2773 = true := by
  decide +kernel

def lpqOrder10Cert2774 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7840,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2774_valid : lpqSparseCertificateCheck lpqOrder10Cert2774 = true := by
  decide +kernel

def lpqOrder10Cert2775 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7842,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2775_valid : lpqSparseCertificateCheck lpqOrder10Cert2775 = true := by
  decide +kernel

def lpqOrder10Cert2776 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7845,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2776_valid : lpqSparseCertificateCheck lpqOrder10Cert2776 = true := by
  decide +kernel

def lpqOrder10Cert2777 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7848,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  demands := [(2, 3), (3, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2777_valid : lpqSparseCertificateCheck lpqOrder10Cert2777 = true := by
  decide +kernel

def lpqOrder10Cert2778 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7849,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (3, 8), (4, 9), (6, 9), (7, 9)],
  demands := [(2, 3), (3, 9), (4, 5), (4, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2778_valid : lpqSparseCertificateCheck lpqOrder10Cert2778 = true := by
  decide +kernel

def lpqOrder10Cert2779 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7850,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 4), (3, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2779_valid : lpqSparseCertificateCheck lpqOrder10Cert2779 = true := by
  decide +kernel

def lpqOrder10Cert2780 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7851,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2780_valid : lpqSparseCertificateCheck lpqOrder10Cert2780 = true := by
  decide +kernel

def lpqOrder10Cert2781 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7852,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2781_valid : lpqSparseCertificateCheck lpqOrder10Cert2781 = true := by
  decide +kernel

def lpqOrder10Cert2782 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7861,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 3), (1, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2782_valid : lpqSparseCertificateCheck lpqOrder10Cert2782 = true := by
  decide +kernel

def lpqOrder10Cert2783 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7862,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (2, 3), (3, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(20, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2783_valid : lpqSparseCertificateCheck lpqOrder10Cert2783 = true := by
  decide +kernel

end Erdos23
