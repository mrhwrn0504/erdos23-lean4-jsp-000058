module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0240 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 763,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(1, 5), (2, 5), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0240_valid : lpqSparseCertificateCheck lpqOrder10Cert0240 = true := by
  decide +kernel

def lpqOrder10Cert0241 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 764,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0241_valid : lpqSparseCertificateCheck lpqOrder10Cert0241 = true := by
  decide +kernel

def lpqOrder10Cert0242 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 765,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(0, 6), (2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(444, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0242_valid : lpqSparseCertificateCheck lpqOrder10Cert0242 = true := by
  decide +kernel

def lpqOrder10Cert0243 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 766,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0243_valid : lpqSparseCertificateCheck lpqOrder10Cert0243 = true := by
  decide +kernel

def lpqOrder10Cert0244 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 767,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(0, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0244_valid : lpqSparseCertificateCheck lpqOrder10Cert0244 = true := by
  decide +kernel

def lpqOrder10Cert0245 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 768,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0245_valid : lpqSparseCertificateCheck lpqOrder10Cert0245 = true := by
  decide +kernel

def lpqOrder10Cert0246 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 774,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(2, 5), (2, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0246_valid : lpqSparseCertificateCheck lpqOrder10Cert0246 = true := by
  decide +kernel

def lpqOrder10Cert0247 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 775,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0247_valid : lpqSparseCertificateCheck lpqOrder10Cert0247 = true := by
  decide +kernel

def lpqOrder10Cert0248 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 776,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(1, 6), (2, 5), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0248_valid : lpqSparseCertificateCheck lpqOrder10Cert0248 = true := by
  decide +kernel

def lpqOrder10Cert0249 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 777,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(2, 5), (5, 6)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0249_valid : lpqSparseCertificateCheck lpqOrder10Cert0249 = true := by
  decide +kernel

def lpqOrder10Cert0250 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 778,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0250_valid : lpqSparseCertificateCheck lpqOrder10Cert0250 = true := by
  decide +kernel

def lpqOrder10Cert0251 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 779,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(1, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0251_valid : lpqSparseCertificateCheck lpqOrder10Cert0251 = true := by
  decide +kernel

def lpqOrder10Cert0252 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 780,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0252_valid : lpqSparseCertificateCheck lpqOrder10Cert0252 = true := by
  decide +kernel

def lpqOrder10Cert0253 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 782,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0253_valid : lpqSparseCertificateCheck lpqOrder10Cert0253 = true := by
  decide +kernel

def lpqOrder10Cert0254 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 783,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0254_valid : lpqSparseCertificateCheck lpqOrder10Cert0254 = true := by
  decide +kernel

def lpqOrder10Cert0255 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 784,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0255_valid : lpqSparseCertificateCheck lpqOrder10Cert0255 = true := by
  decide +kernel

def lpqOrder10Cert0256 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 785,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 49, 49, 25],
  dualCuts := [(2, ((24 : ℚ) / (1 : ℚ))), (316, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0256_valid : lpqSparseCertificateCheck lpqOrder10Cert0256 = true := by
  decide +kernel

def lpqOrder10Cert0257 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 786,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6), (2, 5), (2, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(304, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0257_valid : lpqSparseCertificateCheck lpqOrder10Cert0257 = true := by
  decide +kernel

def lpqOrder10Cert0258 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 787,
  edges := [(0, 7), (0, 8), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25, 49, 25],
  dualCuts := [(444, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0258_valid : lpqSparseCertificateCheck lpqOrder10Cert0258 = true := by
  decide +kernel

def lpqOrder10Cert0259 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 788,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(0, 6), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(444, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0259_valid : lpqSparseCertificateCheck lpqOrder10Cert0259 = true := by
  decide +kernel

def lpqOrder10Cert0260 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 789,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(0, 6), (1, 6), (2, 6), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0260_valid : lpqSparseCertificateCheck lpqOrder10Cert0260 = true := by
  decide +kernel

def lpqOrder10Cert0261 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 791,
  edges := [(0, 7), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0261_valid : lpqSparseCertificateCheck lpqOrder10Cert0261 = true := by
  decide +kernel

def lpqOrder10Cert0262 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 792,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0262_valid : lpqSparseCertificateCheck lpqOrder10Cert0262 = true := by
  decide +kernel

def lpqOrder10Cert0263 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 793,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0263_valid : lpqSparseCertificateCheck lpqOrder10Cert0263 = true := by
  decide +kernel

end Erdos23
