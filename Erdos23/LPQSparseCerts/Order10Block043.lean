module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1032 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2970,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(445, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1032_valid : lpqSparseCertificateCheck lpqOrder10Cert1032 = true := by
  decide +kernel

def lpqOrder10Cert1033 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2971,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1033_valid : lpqSparseCertificateCheck lpqOrder10Cert1033 = true := by
  decide +kernel

def lpqOrder10Cert1034 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2977,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1034_valid : lpqSparseCertificateCheck lpqOrder10Cert1034 = true := by
  decide +kernel

def lpqOrder10Cert1035 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2978,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1035_valid : lpqSparseCertificateCheck lpqOrder10Cert1035 = true := by
  decide +kernel

def lpqOrder10Cert1036 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2979,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1036_valid : lpqSparseCertificateCheck lpqOrder10Cert1036 = true := by
  decide +kernel

def lpqOrder10Cert1037 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2980,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1037_valid : lpqSparseCertificateCheck lpqOrder10Cert1037 = true := by
  decide +kernel

def lpqOrder10Cert1038 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2981,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1038_valid : lpqSparseCertificateCheck lpqOrder10Cert1038 = true := by
  decide +kernel

def lpqOrder10Cert1039 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2984,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5)],
  weights := [25, 25, 25],
  dualCuts := [(511, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1039_valid : lpqSparseCertificateCheck lpqOrder10Cert1039 = true := by
  decide +kernel

def lpqOrder10Cert1040 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2985,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1040_valid : lpqSparseCertificateCheck lpqOrder10Cert1040 = true := by
  decide +kernel

def lpqOrder10Cert1041 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2986,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1041_valid : lpqSparseCertificateCheck lpqOrder10Cert1041 = true := by
  decide +kernel

def lpqOrder10Cert1042 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3035,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 9)],
  demands := [(1, 2), (1, 9), (2, 8)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1042_valid : lpqSparseCertificateCheck lpqOrder10Cert1042 = true := by
  decide +kernel

def lpqOrder10Cert1043 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3037,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 9)],
  demands := [(1, 2), (2, 8)],
  weights := [25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1043_valid : lpqSparseCertificateCheck lpqOrder10Cert1043 = true := by
  decide +kernel

def lpqOrder10Cert1044 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3047,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(3, 9), (4, 8), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1044_valid : lpqSparseCertificateCheck lpqOrder10Cert1044 = true := by
  decide +kernel

def lpqOrder10Cert1045 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3056,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)],
  demands := [(1, 2), (4, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1045_valid : lpqSparseCertificateCheck lpqOrder10Cert1045 = true := by
  decide +kernel

def lpqOrder10Cert1046 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3057,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1046_valid : lpqSparseCertificateCheck lpqOrder10Cert1046 = true := by
  decide +kernel

def lpqOrder10Cert1047 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3058,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1047_valid : lpqSparseCertificateCheck lpqOrder10Cert1047 = true := by
  decide +kernel

def lpqOrder10Cert1048 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3064,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1048_valid : lpqSparseCertificateCheck lpqOrder10Cert1048 = true := by
  decide +kernel

def lpqOrder10Cert1049 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3069,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1049_valid : lpqSparseCertificateCheck lpqOrder10Cert1049 = true := by
  decide +kernel

def lpqOrder10Cert1050 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3070,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1050_valid : lpqSparseCertificateCheck lpqOrder10Cert1050 = true := by
  decide +kernel

def lpqOrder10Cert1051 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3071,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1051_valid : lpqSparseCertificateCheck lpqOrder10Cert1051 = true := by
  decide +kernel

def lpqOrder10Cert1052 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3072,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1052_valid : lpqSparseCertificateCheck lpqOrder10Cert1052 = true := by
  decide +kernel

def lpqOrder10Cert1053 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3073,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1053_valid : lpqSparseCertificateCheck lpqOrder10Cert1053 = true := by
  decide +kernel

def lpqOrder10Cert1054 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3080,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (4, ((25 : ℚ) / (2 : ℚ))), (6, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1054_valid : lpqSparseCertificateCheck lpqOrder10Cert1054 = true := by
  decide +kernel

def lpqOrder10Cert1055 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3081,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1055_valid : lpqSparseCertificateCheck lpqOrder10Cert1055 = true := by
  decide +kernel

end Erdos23
