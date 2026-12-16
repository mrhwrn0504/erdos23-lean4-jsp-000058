module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2928 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8244,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 2), (5, 6), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(431, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2928_valid : lpqSparseCertificateCheck lpqOrder10Cert2928 = true := by
  decide +kernel

def lpqOrder10Cert2929 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8245,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2929_valid : lpqSparseCertificateCheck lpqOrder10Cert2929 = true := by
  decide +kernel

def lpqOrder10Cert2930 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8255,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2930_valid : lpqSparseCertificateCheck lpqOrder10Cert2930 = true := by
  decide +kernel

def lpqOrder10Cert2931 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8256,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(18, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2931_valid : lpqSparseCertificateCheck lpqOrder10Cert2931 = true := by
  decide +kernel

def lpqOrder10Cert2932 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8257,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 1), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2932_valid : lpqSparseCertificateCheck lpqOrder10Cert2932 = true := by
  decide +kernel

def lpqOrder10Cert2933 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8259,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2933_valid : lpqSparseCertificateCheck lpqOrder10Cert2933 = true := by
  decide +kernel

def lpqOrder10Cert2934 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8262,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2934_valid : lpqSparseCertificateCheck lpqOrder10Cert2934 = true := by
  decide +kernel

def lpqOrder10Cert2935 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8263,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2935_valid : lpqSparseCertificateCheck lpqOrder10Cert2935 = true := by
  decide +kernel

def lpqOrder10Cert2936 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8267,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8)],
  demands := [(0, 3), (0, 4), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2936_valid : lpqSparseCertificateCheck lpqOrder10Cert2936 = true := by
  decide +kernel

def lpqOrder10Cert2937 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8269,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2937_valid : lpqSparseCertificateCheck lpqOrder10Cert2937 = true := by
  decide +kernel

def lpqOrder10Cert2938 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8271,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 2), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2938_valid : lpqSparseCertificateCheck lpqOrder10Cert2938 = true := by
  decide +kernel

def lpqOrder10Cert2939 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8273,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2939_valid : lpqSparseCertificateCheck lpqOrder10Cert2939 = true := by
  decide +kernel

def lpqOrder10Cert2940 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8275,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2940_valid : lpqSparseCertificateCheck lpqOrder10Cert2940 = true := by
  decide +kernel

def lpqOrder10Cert2941 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8276,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2941_valid : lpqSparseCertificateCheck lpqOrder10Cert2941 = true := by
  decide +kernel

def lpqOrder10Cert2942 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8277,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2942_valid : lpqSparseCertificateCheck lpqOrder10Cert2942 = true := by
  decide +kernel

def lpqOrder10Cert2943 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8278,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 1), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2943_valid : lpqSparseCertificateCheck lpqOrder10Cert2943 = true := by
  decide +kernel

def lpqOrder10Cert2944 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8279,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 1), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2944_valid : lpqSparseCertificateCheck lpqOrder10Cert2944 = true := by
  decide +kernel

def lpqOrder10Cert2945 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8280,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2945_valid : lpqSparseCertificateCheck lpqOrder10Cert2945 = true := by
  decide +kernel

def lpqOrder10Cert2946 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8287,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2946_valid : lpqSparseCertificateCheck lpqOrder10Cert2946 = true := by
  decide +kernel

def lpqOrder10Cert2947 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8289,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2947_valid : lpqSparseCertificateCheck lpqOrder10Cert2947 = true := by
  decide +kernel

def lpqOrder10Cert2948 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8293,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2948_valid : lpqSparseCertificateCheck lpqOrder10Cert2948 = true := by
  decide +kernel

def lpqOrder10Cert2949 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8295,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2949_valid : lpqSparseCertificateCheck lpqOrder10Cert2949 = true := by
  decide +kernel

def lpqOrder10Cert2950 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8298,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2950_valid : lpqSparseCertificateCheck lpqOrder10Cert2950 = true := by
  decide +kernel

def lpqOrder10Cert2951 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8301,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2951_valid : lpqSparseCertificateCheck lpqOrder10Cert2951 = true := by
  decide +kernel

end Erdos23
