module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3216 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9505,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 8), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3216_valid : lpqSparseCertificateCheck lpqOrder10Cert3216 = true := by
  decide +kernel

def lpqOrder10Cert3217 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9510,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3217_valid : lpqSparseCertificateCheck lpqOrder10Cert3217 = true := by
  decide +kernel

def lpqOrder10Cert3218 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9511,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3218_valid : lpqSparseCertificateCheck lpqOrder10Cert3218 = true := by
  decide +kernel

def lpqOrder10Cert3219 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9516,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3219_valid : lpqSparseCertificateCheck lpqOrder10Cert3219 = true := by
  decide +kernel

def lpqOrder10Cert3220 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9517,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 4), (1, 3), (5, 6), (5, 8), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(33, ((49 : ℚ) / (2 : ℚ))), (462, ((1 : ℚ) / (2 : ℚ))), (495, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3220_valid : lpqSparseCertificateCheck lpqOrder10Cert3220 = true := by
  decide +kernel

def lpqOrder10Cert3221 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9518,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (1, 3), (5, 7), (5, 8), (5, 9), (6, 7), (6, 9)],
  weights := [25, 49, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(462, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3221_valid : lpqSparseCertificateCheck lpqOrder10Cert3221 = true := by
  decide +kernel

def lpqOrder10Cert3222 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9519,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 3), (1, 4), (5, 6), (5, 7), (5, 9), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(359, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3222_valid : lpqSparseCertificateCheck lpqOrder10Cert3222 = true := by
  decide +kernel

def lpqOrder10Cert3223 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9520,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  demands := [(0, 2), (0, 4), (2, 3), (5, 6), (5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(76, ((25 : ℚ) / (2 : ℚ))), (291, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3223_valid : lpqSparseCertificateCheck lpqOrder10Cert3223 = true := by
  decide +kernel

def lpqOrder10Cert3224 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9521,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 4), (1, 4), (3, 4), (5, 9), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(298, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3224_valid : lpqSparseCertificateCheck lpqOrder10Cert3224 = true := by
  decide +kernel

def lpqOrder10Cert3225 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9522,
  edges := [(0, 4), (0, 6), (1, 5), (1, 8), (2, 6), (2, 7), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 1), (0, 3), (1, 2), (2, 9), (3, 9), (4, 7), (4, 8), (5, 6), (5, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(102, ((25 : ℚ) / (4 : ℚ))), (197, ((25 : ℚ) / (4 : ℚ))), (231, ((25 : ℚ) / (4 : ℚ))), (401, ((25 : ℚ) / (4 : ℚ))), (469, ((25 : ℚ) / (4 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3225_valid : lpqSparseCertificateCheck lpqOrder10Cert3225 = true := by
  decide +kernel

def lpqOrder10Cert3226 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9523,
  edges := [(0, 5), (0, 6), (1, 5), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7), (4, 9)],
  demands := [(0, 3), (0, 4), (2, 4), (5, 7), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3226_valid : lpqSparseCertificateCheck lpqOrder10Cert3226 = true := by
  decide +kernel

def lpqOrder10Cert3227 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9524,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (1, 2), (1, 4), (5, 8), (5, 9), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(430, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3227_valid : lpqSparseCertificateCheck lpqOrder10Cert3227 = true := by
  decide +kernel

def lpqOrder10Cert3228 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9525,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (2, 3), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(324, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3228_valid : lpqSparseCertificateCheck lpqOrder10Cert3228 = true := by
  decide +kernel

def lpqOrder10Cert3229 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9526,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 2), (1, 4), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(325, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3229_valid : lpqSparseCertificateCheck lpqOrder10Cert3229 = true := by
  decide +kernel

def lpqOrder10Cert3230 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9527,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 9), (6, 7), (7, 9)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3230_valid : lpqSparseCertificateCheck lpqOrder10Cert3230 = true := by
  decide +kernel

def lpqOrder10Cert3231 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9542,
  edges := [(0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(478, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3231_valid : lpqSparseCertificateCheck lpqOrder10Cert3231 = true := by
  decide +kernel

def lpqOrder10Cert3232 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9545,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 3), (1, 5), (3, 4), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (276, ((25 : ℚ) / (2 : ℚ))), (478, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3232_valid : lpqSparseCertificateCheck lpqOrder10Cert3232 = true := by
  decide +kernel

def lpqOrder10Cert3233 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9546,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (2, 6), (2, 9), (3, 7), (4, 9), (5, 8), (6, 8), (7, 8), (8, 9)],
  demands := [(0, 3), (0, 4), (1, 2), (1, 4), (2, 3), (3, 4)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(69, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3233_valid : lpqSparseCertificateCheck lpqOrder10Cert3233 = true := by
  decide +kernel

def lpqOrder10Cert3234 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9547,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3234_valid : lpqSparseCertificateCheck lpqOrder10Cert3234 = true := by
  decide +kernel

def lpqOrder10Cert3235 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9548,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 3), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3235_valid : lpqSparseCertificateCheck lpqOrder10Cert3235 = true := by
  decide +kernel

def lpqOrder10Cert3236 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9549,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3236_valid : lpqSparseCertificateCheck lpqOrder10Cert3236 = true := by
  decide +kernel

def lpqOrder10Cert3237 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9551,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  demands := [(0, 3), (1, 4), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3237_valid : lpqSparseCertificateCheck lpqOrder10Cert3237 = true := by
  decide +kernel

def lpqOrder10Cert3238 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9552,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 1), (2, 4), (5, 6), (5, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(35, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3238_valid : lpqSparseCertificateCheck lpqOrder10Cert3238 = true := by
  decide +kernel

def lpqOrder10Cert3239 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9553,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ))), (3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3239_valid : lpqSparseCertificateCheck lpqOrder10Cert3239 = true := by
  decide +kernel

end Erdos23
