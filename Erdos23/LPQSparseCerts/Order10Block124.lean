module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2976 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8530,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(1, 4), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2976_valid : lpqSparseCertificateCheck lpqOrder10Cert2976 = true := by
  decide +kernel

def lpqOrder10Cert2977 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8531,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2977_valid : lpqSparseCertificateCheck lpqOrder10Cert2977 = true := by
  decide +kernel

def lpqOrder10Cert2978 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8532,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2978_valid : lpqSparseCertificateCheck lpqOrder10Cert2978 = true := by
  decide +kernel

def lpqOrder10Cert2979 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8533,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 5), (2, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2979_valid : lpqSparseCertificateCheck lpqOrder10Cert2979 = true := by
  decide +kernel

def lpqOrder10Cert2980 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8537,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(0, 4), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2980_valid : lpqSparseCertificateCheck lpqOrder10Cert2980 = true := by
  decide +kernel

def lpqOrder10Cert2981 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8541,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2981_valid : lpqSparseCertificateCheck lpqOrder10Cert2981 = true := by
  decide +kernel

def lpqOrder10Cert2982 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8542,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7)],
  demands := [(0, 4), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2982_valid : lpqSparseCertificateCheck lpqOrder10Cert2982 = true := by
  decide +kernel

def lpqOrder10Cert2983 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8543,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2983_valid : lpqSparseCertificateCheck lpqOrder10Cert2983 = true := by
  decide +kernel

def lpqOrder10Cert2984 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8544,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2984_valid : lpqSparseCertificateCheck lpqOrder10Cert2984 = true := by
  decide +kernel

def lpqOrder10Cert2985 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8576,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2985_valid : lpqSparseCertificateCheck lpqOrder10Cert2985 = true := by
  decide +kernel

def lpqOrder10Cert2986 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8582,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2986_valid : lpqSparseCertificateCheck lpqOrder10Cert2986 = true := by
  decide +kernel

def lpqOrder10Cert2987 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8585,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2987_valid : lpqSparseCertificateCheck lpqOrder10Cert2987 = true := by
  decide +kernel

def lpqOrder10Cert2988 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8588,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2988_valid : lpqSparseCertificateCheck lpqOrder10Cert2988 = true := by
  decide +kernel

def lpqOrder10Cert2989 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8598,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 8), (7, 9)],
  demands := [(0, 8), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2989_valid : lpqSparseCertificateCheck lpqOrder10Cert2989 = true := by
  decide +kernel

def lpqOrder10Cert2990 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8599,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2990_valid : lpqSparseCertificateCheck lpqOrder10Cert2990 = true := by
  decide +kernel

def lpqOrder10Cert2991 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8600,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2991_valid : lpqSparseCertificateCheck lpqOrder10Cert2991 = true := by
  decide +kernel

def lpqOrder10Cert2992 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8601,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 8), (6, 9), (7, 9)],
  demands := [(0, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2992_valid : lpqSparseCertificateCheck lpqOrder10Cert2992 = true := by
  decide +kernel

def lpqOrder10Cert2993 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8640,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (6, 9), (7, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2993_valid : lpqSparseCertificateCheck lpqOrder10Cert2993 = true := by
  decide +kernel

def lpqOrder10Cert2994 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8672,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2994_valid : lpqSparseCertificateCheck lpqOrder10Cert2994 = true := by
  decide +kernel

def lpqOrder10Cert2995 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8675,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 4), (5, 6), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2995_valid : lpqSparseCertificateCheck lpqOrder10Cert2995 = true := by
  decide +kernel

def lpqOrder10Cert2996 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8676,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 4), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2996_valid : lpqSparseCertificateCheck lpqOrder10Cert2996 = true := by
  decide +kernel

def lpqOrder10Cert2997 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8677,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7)],
  demands := [(0, 4), (1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(72, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2997_valid : lpqSparseCertificateCheck lpqOrder10Cert2997 = true := by
  decide +kernel

def lpqOrder10Cert2998 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8678,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2998_valid : lpqSparseCertificateCheck lpqOrder10Cert2998 = true := by
  decide +kernel

def lpqOrder10Cert2999 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8684,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2999_valid : lpqSparseCertificateCheck lpqOrder10Cert2999 = true := by
  decide +kernel

end Erdos23
