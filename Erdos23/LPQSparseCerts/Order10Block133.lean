module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3192 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9443,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3192_valid : lpqSparseCertificateCheck lpqOrder10Cert3192 = true := by
  decide +kernel

def lpqOrder10Cert3193 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9444,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3193_valid : lpqSparseCertificateCheck lpqOrder10Cert3193 = true := by
  decide +kernel

def lpqOrder10Cert3194 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9445,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3194_valid : lpqSparseCertificateCheck lpqOrder10Cert3194 = true := by
  decide +kernel

def lpqOrder10Cert3195 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9446,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3195_valid : lpqSparseCertificateCheck lpqOrder10Cert3195 = true := by
  decide +kernel

def lpqOrder10Cert3196 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9450,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3196_valid : lpqSparseCertificateCheck lpqOrder10Cert3196 = true := by
  decide +kernel

def lpqOrder10Cert3197 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9452,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3197_valid : lpqSparseCertificateCheck lpqOrder10Cert3197 = true := by
  decide +kernel

def lpqOrder10Cert3198 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9454,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3198_valid : lpqSparseCertificateCheck lpqOrder10Cert3198 = true := by
  decide +kernel

def lpqOrder10Cert3199 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9467,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3199_valid : lpqSparseCertificateCheck lpqOrder10Cert3199 = true := by
  decide +kernel

def lpqOrder10Cert3200 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9468,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 8), (7, 8), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3200_valid : lpqSparseCertificateCheck lpqOrder10Cert3200 = true := by
  decide +kernel

def lpqOrder10Cert3201 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9470,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  demands := [(0, 4), (5, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3201_valid : lpqSparseCertificateCheck lpqOrder10Cert3201 = true := by
  decide +kernel

def lpqOrder10Cert3202 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9472,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3202_valid : lpqSparseCertificateCheck lpqOrder10Cert3202 = true := by
  decide +kernel

def lpqOrder10Cert3203 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9474,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3203_valid : lpqSparseCertificateCheck lpqOrder10Cert3203 = true := by
  decide +kernel

def lpqOrder10Cert3204 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9475,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (2, 4), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3204_valid : lpqSparseCertificateCheck lpqOrder10Cert3204 = true := by
  decide +kernel

def lpqOrder10Cert3205 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9476,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 3), (2, 4), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3205_valid : lpqSparseCertificateCheck lpqOrder10Cert3205 = true := by
  decide +kernel

def lpqOrder10Cert3206 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9477,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3206_valid : lpqSparseCertificateCheck lpqOrder10Cert3206 = true := by
  decide +kernel

def lpqOrder10Cert3207 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9480,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3207_valid : lpqSparseCertificateCheck lpqOrder10Cert3207 = true := by
  decide +kernel

def lpqOrder10Cert3208 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9481,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 9), (4, 9), (8, 9)],
  demands := [(3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3208_valid : lpqSparseCertificateCheck lpqOrder10Cert3208 = true := by
  decide +kernel

def lpqOrder10Cert3209 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9483,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3209_valid : lpqSparseCertificateCheck lpqOrder10Cert3209 = true := by
  decide +kernel

def lpqOrder10Cert3210 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9488,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3210_valid : lpqSparseCertificateCheck lpqOrder10Cert3210 = true := by
  decide +kernel

def lpqOrder10Cert3211 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9493,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3211_valid : lpqSparseCertificateCheck lpqOrder10Cert3211 = true := by
  decide +kernel

def lpqOrder10Cert3212 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9494,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3212_valid : lpqSparseCertificateCheck lpqOrder10Cert3212 = true := by
  decide +kernel

def lpqOrder10Cert3213 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9502,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (1, 4), (2, 3), (5, 6), (5, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3213_valid : lpqSparseCertificateCheck lpqOrder10Cert3213 = true := by
  decide +kernel

def lpqOrder10Cert3214 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9503,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  demands := [(1, 4), (2, 3), (5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (35, ((25 : ℚ) / (2 : ℚ))), (76, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3214_valid : lpqSparseCertificateCheck lpqOrder10Cert3214 = true := by
  decide +kernel

def lpqOrder10Cert3215 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9504,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 3), (3, 4), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(196, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3215_valid : lpqSparseCertificateCheck lpqOrder10Cert3215 = true := by
  decide +kernel

end Erdos23
