module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2256 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5436,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2256_valid : lpqSparseCertificateCheck lpqOrder10Cert2256 = true := by
  decide +kernel

def lpqOrder10Cert2257 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5445,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(66, ((24 : ℚ) / (1 : ℚ))), (156, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2257_valid : lpqSparseCertificateCheck lpqOrder10Cert2257 = true := by
  decide +kernel

def lpqOrder10Cert2258 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5450,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(1, 2), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (156, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2258_valid : lpqSparseCertificateCheck lpqOrder10Cert2258 = true := by
  decide +kernel

def lpqOrder10Cert2259 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5451,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (5, 6), (5, 9), (6, 7), (6, 8)],
  weights := [25, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2259_valid : lpqSparseCertificateCheck lpqOrder10Cert2259 = true := by
  decide +kernel

def lpqOrder10Cert2260 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5452,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (6, 7), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2260_valid : lpqSparseCertificateCheck lpqOrder10Cert2260 = true := by
  decide +kernel

def lpqOrder10Cert2261 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5461,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(431, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2261_valid : lpqSparseCertificateCheck lpqOrder10Cert2261 = true := by
  decide +kernel

def lpqOrder10Cert2262 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5462,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 3), (0, 4), (5, 6), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(431, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2262_valid : lpqSparseCertificateCheck lpqOrder10Cert2262 = true := by
  decide +kernel

def lpqOrder10Cert2263 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5463,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(431, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2263_valid : lpqSparseCertificateCheck lpqOrder10Cert2263 = true := by
  decide +kernel

def lpqOrder10Cert2264 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5477,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2264_valid : lpqSparseCertificateCheck lpqOrder10Cert2264 = true := by
  decide +kernel

def lpqOrder10Cert2265 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5542,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9)],
  demands := [(3, 4), (5, 6), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2265_valid : lpqSparseCertificateCheck lpqOrder10Cert2265 = true := by
  decide +kernel

def lpqOrder10Cert2266 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5543,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 4), (5, 6), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2266_valid : lpqSparseCertificateCheck lpqOrder10Cert2266 = true := by
  decide +kernel

def lpqOrder10Cert2267 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5544,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2267_valid : lpqSparseCertificateCheck lpqOrder10Cert2267 = true := by
  decide +kernel

def lpqOrder10Cert2268 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5551,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9)],
  demands := [(3, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2268_valid : lpqSparseCertificateCheck lpqOrder10Cert2268 = true := by
  decide +kernel

def lpqOrder10Cert2269 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5552,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2269_valid : lpqSparseCertificateCheck lpqOrder10Cert2269 = true := by
  decide +kernel

def lpqOrder10Cert2270 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5561,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2270_valid : lpqSparseCertificateCheck lpqOrder10Cert2270 = true := by
  decide +kernel

def lpqOrder10Cert2271 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5562,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(2, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2271_valid : lpqSparseCertificateCheck lpqOrder10Cert2271 = true := by
  decide +kernel

def lpqOrder10Cert2272 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5563,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2272_valid : lpqSparseCertificateCheck lpqOrder10Cert2272 = true := by
  decide +kernel

def lpqOrder10Cert2273 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5571,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2273_valid : lpqSparseCertificateCheck lpqOrder10Cert2273 = true := by
  decide +kernel

def lpqOrder10Cert2274 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5572,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (6, 8)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2274_valid : lpqSparseCertificateCheck lpqOrder10Cert2274 = true := by
  decide +kernel

def lpqOrder10Cert2275 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5584,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2275_valid : lpqSparseCertificateCheck lpqOrder10Cert2275 = true := by
  decide +kernel

def lpqOrder10Cert2276 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5665,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (264, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2276_valid : lpqSparseCertificateCheck lpqOrder10Cert2276 = true := by
  decide +kernel

def lpqOrder10Cert2277 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5666,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 9), (3, 9), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2277_valid : lpqSparseCertificateCheck lpqOrder10Cert2277 = true := by
  decide +kernel

def lpqOrder10Cert2278 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5673,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(4, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2278_valid : lpqSparseCertificateCheck lpqOrder10Cert2278 = true := by
  decide +kernel

def lpqOrder10Cert2279 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5684,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(2, 8), (2, 9), (3, 7), (4, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(444, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2279_valid : lpqSparseCertificateCheck lpqOrder10Cert2279 = true := by
  decide +kernel

end Erdos23
