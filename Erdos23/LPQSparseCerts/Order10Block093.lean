module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2232 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5369,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 2), (2, 3), (2, 4), (5, 6), (5, 9), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(429, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2232_valid : lpqSparseCertificateCheck lpqOrder10Cert2232 = true := by
  decide +kernel

def lpqOrder10Cert2233 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5372,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 3), (0, 4), (5, 6), (5, 8), (5, 9), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 49, 25, 49, 25, 25, 25],
  dualCuts := [(429, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2233_valid : lpqSparseCertificateCheck lpqOrder10Cert2233 = true := by
  decide +kernel

def lpqOrder10Cert2234 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5373,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (2 : ℚ))), (256, ((25 : ℚ) / (2 : ℚ))), (429, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2234_valid : lpqSparseCertificateCheck lpqOrder10Cert2234 = true := by
  decide +kernel

def lpqOrder10Cert2235 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5380,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 4), (0, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (2 : ℚ))), (280, ((25 : ℚ) / (2 : ℚ))), (347, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2235_valid : lpqSparseCertificateCheck lpqOrder10Cert2235 = true := by
  decide +kernel

def lpqOrder10Cert2236 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5382,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (3, 5), (4, 5), (7, 8), (7, 9)],
  weights := [25, 25, 25, 25, 49, 49, 49, 25, 25, 25, 25],
  dualCuts := [(140, ((25 : ℚ) / (2 : ℚ))), (272, ((25 : ℚ) / (2 : ℚ))), (413, ((73 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((123 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2236_valid : lpqSparseCertificateCheck lpqOrder10Cert2236 = true := by
  decide +kernel

def lpqOrder10Cert2237 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5383,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (8, 9)],
  demands := [(3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ))), (268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2237_valid : lpqSparseCertificateCheck lpqOrder10Cert2237 = true := by
  decide +kernel

def lpqOrder10Cert2238 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5386,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (3, 7), (4, 8), (5, 9), (7, 9)],
  demands := [(1, 5), (1, 7), (2, 6), (2, 8), (3, 6), (3, 8), (4, 5), (4, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(342, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2238_valid : lpqSparseCertificateCheck lpqOrder10Cert2238 = true := by
  decide +kernel

def lpqOrder10Cert2239 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5387,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 2), (2, 3), (2, 4), (5, 6), (5, 9), (6, 7), (7, 9)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(429, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2239_valid : lpqSparseCertificateCheck lpqOrder10Cert2239 = true := by
  decide +kernel

def lpqOrder10Cert2240 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5388,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 1), (0, 4), (1, 2), (2, 4), (5, 6), (5, 9), (6, 7), (6, 8), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(297, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2240_valid : lpqSparseCertificateCheck lpqOrder10Cert2240 = true := by
  decide +kernel

def lpqOrder10Cert2241 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5389,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (2, 4), (5, 6), (5, 9), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(297, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2241_valid : lpqSparseCertificateCheck lpqOrder10Cert2241 = true := by
  decide +kernel

def lpqOrder10Cert2242 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5390,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 2), (2, 3), (2, 4), (5, 6), (5, 8), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(429, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2242_valid : lpqSparseCertificateCheck lpqOrder10Cert2242 = true := by
  decide +kernel

def lpqOrder10Cert2243 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5391,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (1, 2), (5, 6), (5, 8), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(32, ((24 : ℚ) / (1 : ℚ))), (161, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2243_valid : lpqSparseCertificateCheck lpqOrder10Cert2243 = true := by
  decide +kernel

def lpqOrder10Cert2244 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5392,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 3), (0, 4), (5, 6), (5, 8), (5, 9), (6, 7), (7, 8)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(429, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2244_valid : lpqSparseCertificateCheck lpqOrder10Cert2244 = true := by
  decide +kernel

def lpqOrder10Cert2245 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5393,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 8), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(429, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2245_valid : lpqSparseCertificateCheck lpqOrder10Cert2245 = true := by
  decide +kernel

def lpqOrder10Cert2246 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5398,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (1, 2), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5), (7, 8), (8, 9)],
  weights := [25, 25, 25, 25, 49, 49, 49, 49, 25, 25],
  dualCuts := [(141, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2246_valid : lpqSparseCertificateCheck lpqOrder10Cert2246 = true := by
  decide +kernel

def lpqOrder10Cert2247 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5409,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(1, 2), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(141, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2247_valid : lpqSparseCertificateCheck lpqOrder10Cert2247 = true := by
  decide +kernel

def lpqOrder10Cert2248 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5411,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(429, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2248_valid : lpqSparseCertificateCheck lpqOrder10Cert2248 = true := by
  decide +kernel

def lpqOrder10Cert2249 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5412,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2249_valid : lpqSparseCertificateCheck lpqOrder10Cert2249 = true := by
  decide +kernel

def lpqOrder10Cert2250 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5428,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 7), (3, 8), (4, 8), (5, 9), (6, 8)],
  demands := [(1, 5), (2, 5), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(140, ((25 : ℚ) / (2 : ℚ))), (156, ((25 : ℚ) / (2 : ℚ))), (272, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2250_valid : lpqSparseCertificateCheck lpqOrder10Cert2250 = true := by
  decide +kernel

def lpqOrder10Cert2251 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5429,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 2), (1, 4), (5, 6), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (4 : ℚ))), (33, ((25 : ℚ) / (4 : ℚ))), (40, ((25 : ℚ) / (4 : ℚ))), (330, ((25 : ℚ) / (2 : ℚ))), (429, ((25 : ℚ) / (4 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2251_valid : lpqSparseCertificateCheck lpqOrder10Cert2251 = true := by
  decide +kernel

def lpqOrder10Cert2252 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5431,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (5, 6), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (264, ((25 : ℚ) / (2 : ℚ))), (431, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2252_valid : lpqSparseCertificateCheck lpqOrder10Cert2252 = true := by
  decide +kernel

def lpqOrder10Cert2253 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5432,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 3), (0, 4), (1, 2), (5, 6), (5, 8), (5, 9), (6, 7), (6, 9), (7, 8)],
  weights := [49, 25, 25, 25, 81, 49, 25, 49, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ))), (429, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((7 : ℚ) / (1 : ℚ)))],
  recordedValue := ((81 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2253_valid : lpqSparseCertificateCheck lpqOrder10Cert2253 = true := by
  decide +kernel

def lpqOrder10Cert2254 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5433,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 2), (5, 6), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2254_valid : lpqSparseCertificateCheck lpqOrder10Cert2254 = true := by
  decide +kernel

def lpqOrder10Cert2255 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5435,
  edges := [(0, 5), (0, 7), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 3), (0, 4), (5, 6), (5, 8), (5, 9), (6, 7), (6, 8)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(32, ((24 : ℚ) / (1 : ℚ))), (431, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2255_valid : lpqSparseCertificateCheck lpqOrder10Cert2255 = true := by
  decide +kernel

end Erdos23
