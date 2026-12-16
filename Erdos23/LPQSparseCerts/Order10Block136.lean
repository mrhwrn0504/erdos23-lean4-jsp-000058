module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3264 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9635,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3264_valid : lpqSparseCertificateCheck lpqOrder10Cert3264 = true := by
  decide +kernel

def lpqOrder10Cert3265 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9636,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3265_valid : lpqSparseCertificateCheck lpqOrder10Cert3265 = true := by
  decide +kernel

def lpqOrder10Cert3266 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9637,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3266_valid : lpqSparseCertificateCheck lpqOrder10Cert3266 = true := by
  decide +kernel

def lpqOrder10Cert3267 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9638,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(49, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3267_valid : lpqSparseCertificateCheck lpqOrder10Cert3267 = true := by
  decide +kernel

def lpqOrder10Cert3268 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9639,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3268_valid : lpqSparseCertificateCheck lpqOrder10Cert3268 = true := by
  decide +kernel

def lpqOrder10Cert3269 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9640,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3269_valid : lpqSparseCertificateCheck lpqOrder10Cert3269 = true := by
  decide +kernel

def lpqOrder10Cert3270 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9643,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3270_valid : lpqSparseCertificateCheck lpqOrder10Cert3270 = true := by
  decide +kernel

def lpqOrder10Cert3271 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9645,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3271_valid : lpqSparseCertificateCheck lpqOrder10Cert3271 = true := by
  decide +kernel

def lpqOrder10Cert3272 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9646,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 1), (0, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3272_valid : lpqSparseCertificateCheck lpqOrder10Cert3272 = true := by
  decide +kernel

def lpqOrder10Cert3273 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9647,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 2), (5, 6), (5, 7), (5, 9), (6, 8)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ))), (5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3273_valid : lpqSparseCertificateCheck lpqOrder10Cert3273 = true := by
  decide +kernel

def lpqOrder10Cert3274 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9648,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (2, 4), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3274_valid : lpqSparseCertificateCheck lpqOrder10Cert3274 = true := by
  decide +kernel

def lpqOrder10Cert3275 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9649,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3275_valid : lpqSparseCertificateCheck lpqOrder10Cert3275 = true := by
  decide +kernel

def lpqOrder10Cert3276 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9650,
  edges := [(0, 5), (0, 6), (1, 5), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  demands := [(0, 3), (0, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(76, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3276_valid : lpqSparseCertificateCheck lpqOrder10Cert3276 = true := by
  decide +kernel

def lpqOrder10Cert3277 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9651,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3277_valid : lpqSparseCertificateCheck lpqOrder10Cert3277 = true := by
  decide +kernel

def lpqOrder10Cert3278 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9652,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(1, 4), (2, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3278_valid : lpqSparseCertificateCheck lpqOrder10Cert3278 = true := by
  decide +kernel

def lpqOrder10Cert3279 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9653,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 4), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3279_valid : lpqSparseCertificateCheck lpqOrder10Cert3279 = true := by
  decide +kernel

def lpqOrder10Cert3280 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9654,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3280_valid : lpqSparseCertificateCheck lpqOrder10Cert3280 = true := by
  decide +kernel

def lpqOrder10Cert3281 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9655,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 9), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3281_valid : lpqSparseCertificateCheck lpqOrder10Cert3281 = true := by
  decide +kernel

def lpqOrder10Cert3282 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9666,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  demands := [(0, 5), (2, 4), (2, 5), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3282_valid : lpqSparseCertificateCheck lpqOrder10Cert3282 = true := by
  decide +kernel

def lpqOrder10Cert3283 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9668,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 5), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3283_valid : lpqSparseCertificateCheck lpqOrder10Cert3283 = true := by
  decide +kernel

def lpqOrder10Cert3284 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9669,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 9), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3284_valid : lpqSparseCertificateCheck lpqOrder10Cert3284 = true := by
  decide +kernel

def lpqOrder10Cert3285 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9672,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 3), (1, 2), (1, 3), (1, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 49, 25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3285_valid : lpqSparseCertificateCheck lpqOrder10Cert3285 = true := by
  decide +kernel

def lpqOrder10Cert3286 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9673,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 1), (0, 2), (2, 4), (5, 6), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(423, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3286_valid : lpqSparseCertificateCheck lpqOrder10Cert3286 = true := by
  decide +kernel

def lpqOrder10Cert3287 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9674,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(0, 4), (1, 2), (2, 4), (5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(205, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3287_valid : lpqSparseCertificateCheck lpqOrder10Cert3287 = true := by
  decide +kernel

end Erdos23
