module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3240 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9554,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (1, 2), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(461, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3240_valid : lpqSparseCertificateCheck lpqOrder10Cert3240 = true := by
  decide +kernel

def lpqOrder10Cert3241 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9555,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 3), (1, 2), (1, 4), (5, 8), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(85, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3241_valid : lpqSparseCertificateCheck lpqOrder10Cert3241 = true := by
  decide +kernel

def lpqOrder10Cert3242 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9556,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (5, 9), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3242_valid : lpqSparseCertificateCheck lpqOrder10Cert3242 = true := by
  decide +kernel

def lpqOrder10Cert3243 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9557,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 2), (1, 4), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(81, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3243_valid : lpqSparseCertificateCheck lpqOrder10Cert3243 = true := by
  decide +kernel

def lpqOrder10Cert3244 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9558,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 8), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3244_valid : lpqSparseCertificateCheck lpqOrder10Cert3244 = true := by
  decide +kernel

def lpqOrder10Cert3245 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9568,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8)],
  demands := [(0, 5), (1, 4), (2, 3), (2, 5), (4, 5), (8, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(149, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3245_valid : lpqSparseCertificateCheck lpqOrder10Cert3245 = true := by
  decide +kernel

def lpqOrder10Cert3246 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9570,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3246_valid : lpqSparseCertificateCheck lpqOrder10Cert3246 = true := by
  decide +kernel

def lpqOrder10Cert3247 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9571,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3247_valid : lpqSparseCertificateCheck lpqOrder10Cert3247 = true := by
  decide +kernel

def lpqOrder10Cert3248 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9572,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3248_valid : lpqSparseCertificateCheck lpqOrder10Cert3248 = true := by
  decide +kernel

def lpqOrder10Cert3249 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9606,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3249_valid : lpqSparseCertificateCheck lpqOrder10Cert3249 = true := by
  decide +kernel

def lpqOrder10Cert3250 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9611,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3250_valid : lpqSparseCertificateCheck lpqOrder10Cert3250 = true := by
  decide +kernel

def lpqOrder10Cert3251 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9612,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3251_valid : lpqSparseCertificateCheck lpqOrder10Cert3251 = true := by
  decide +kernel

def lpqOrder10Cert3252 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9614,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3252_valid : lpqSparseCertificateCheck lpqOrder10Cert3252 = true := by
  decide +kernel

def lpqOrder10Cert3253 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9615,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3253_valid : lpqSparseCertificateCheck lpqOrder10Cert3253 = true := by
  decide +kernel

def lpqOrder10Cert3254 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9616,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3254_valid : lpqSparseCertificateCheck lpqOrder10Cert3254 = true := by
  decide +kernel

def lpqOrder10Cert3255 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9617,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3255_valid : lpqSparseCertificateCheck lpqOrder10Cert3255 = true := by
  decide +kernel

def lpqOrder10Cert3256 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9618,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3256_valid : lpqSparseCertificateCheck lpqOrder10Cert3256 = true := by
  decide +kernel

def lpqOrder10Cert3257 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9619,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3257_valid : lpqSparseCertificateCheck lpqOrder10Cert3257 = true := by
  decide +kernel

def lpqOrder10Cert3258 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9620,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3258_valid : lpqSparseCertificateCheck lpqOrder10Cert3258 = true := by
  decide +kernel

def lpqOrder10Cert3259 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9621,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3259_valid : lpqSparseCertificateCheck lpqOrder10Cert3259 = true := by
  decide +kernel

def lpqOrder10Cert3260 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9624,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3260_valid : lpqSparseCertificateCheck lpqOrder10Cert3260 = true := by
  decide +kernel

def lpqOrder10Cert3261 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9626,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3261_valid : lpqSparseCertificateCheck lpqOrder10Cert3261 = true := by
  decide +kernel

def lpqOrder10Cert3262 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9633,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3262_valid : lpqSparseCertificateCheck lpqOrder10Cert3262 = true := by
  decide +kernel

def lpqOrder10Cert3263 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9634,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3263_valid : lpqSparseCertificateCheck lpqOrder10Cert3263 = true := by
  decide +kernel

end Erdos23
