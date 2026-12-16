module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2184 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5180,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 2), (5, 6), (5, 7), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 49, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ))), (66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2184_valid : lpqSparseCertificateCheck lpqOrder10Cert2184 = true := by
  decide +kernel

def lpqOrder10Cert2185 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5181,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(64, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2185_valid : lpqSparseCertificateCheck lpqOrder10Cert2185 = true := by
  decide +kernel

def lpqOrder10Cert2186 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5189,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (64, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2186_valid : lpqSparseCertificateCheck lpqOrder10Cert2186 = true := by
  decide +kernel

def lpqOrder10Cert2187 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5193,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9), (6, 8), (7, 8)],
  demands := [(1, 2), (2, 5), (3, 9), (4, 9), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(206, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2187_valid : lpqSparseCertificateCheck lpqOrder10Cert2187 = true := by
  decide +kernel

def lpqOrder10Cert2188 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5194,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9), (6, 8), (7, 8), (8, 9)],
  demands := [(1, 2), (2, 5)],
  weights := [25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2188_valid : lpqSparseCertificateCheck lpqOrder10Cert2188 = true := by
  decide +kernel

def lpqOrder10Cert2189 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5204,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(0, 4), (0, 5), (1, 2), (2, 4), (2, 5), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(153, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2189_valid : lpqSparseCertificateCheck lpqOrder10Cert2189 = true := by
  decide +kernel

def lpqOrder10Cert2190 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5209,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(0, 4), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (7, 8)],
  weights := [25, 25, 25, 25, 49, 49, 25],
  dualCuts := [(2, ((24 : ℚ) / (1 : ℚ))), (413, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2190_valid : lpqSparseCertificateCheck lpqOrder10Cert2190 = true := by
  decide +kernel

def lpqOrder10Cert2191 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5211,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (2, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(142, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2191_valid : lpqSparseCertificateCheck lpqOrder10Cert2191 = true := by
  decide +kernel

def lpqOrder10Cert2192 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5213,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(0, 4), (0, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2192_valid : lpqSparseCertificateCheck lpqOrder10Cert2192 = true := by
  decide +kernel

def lpqOrder10Cert2193 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5214,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(1, 2), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2193_valid : lpqSparseCertificateCheck lpqOrder10Cert2193 = true := by
  decide +kernel

def lpqOrder10Cert2194 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5215,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2194_valid : lpqSparseCertificateCheck lpqOrder10Cert2194 = true := by
  decide +kernel

def lpqOrder10Cert2195 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5216,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 8), (5, 9)],
  demands := [(2, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2195_valid : lpqSparseCertificateCheck lpqOrder10Cert2195 = true := by
  decide +kernel

def lpqOrder10Cert2196 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5219,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2196_valid : lpqSparseCertificateCheck lpqOrder10Cert2196 = true := by
  decide +kernel

def lpqOrder10Cert2197 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5223,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (4, 9)],
  demands := [(1, 2), (1, 4), (2, 3), (3, 4), (5, 6), (5, 7), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(16, ((1 : ℚ) / (2 : ℚ))), (64, ((24 : ℚ) / (1 : ℚ))), (165, ((49 : ℚ) / (2 : ℚ))), (330, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2197_valid : lpqSparseCertificateCheck lpqOrder10Cert2197 = true := by
  decide +kernel

def lpqOrder10Cert2198 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5225,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 9)],
  demands := [(0, 3), (2, 3), (3, 4), (5, 6), (5, 8), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(165, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2198_valid : lpqSparseCertificateCheck lpqOrder10Cert2198 = true := by
  decide +kernel

def lpqOrder10Cert2199 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5226,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 1), (0, 3), (0, 4), (1, 2), (1, 4), (5, 6), (5, 8), (5, 9), (6, 7), (6, 9), (7, 8)],
  weights := [49, 25, 25, 25, 25, 81, 49, 25, 49, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ))), (429, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((7 : ℚ) / (1 : ℚ)))],
  recordedValue := ((81 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2199_valid : lpqSparseCertificateCheck lpqOrder10Cert2199 = true := by
  decide +kernel

def lpqOrder10Cert2200 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5227,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 1), (1, 2), (1, 4), (5, 6), (5, 8), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(161, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2200_valid : lpqSparseCertificateCheck lpqOrder10Cert2200 = true := by
  decide +kernel

def lpqOrder10Cert2201 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5228,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6), (5, 8), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(161, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2201_valid : lpqSparseCertificateCheck lpqOrder10Cert2201 = true := by
  decide +kernel

def lpqOrder10Cert2202 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5240,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 9)],
  demands := [(2, 3), (3, 4), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(36, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2202_valid : lpqSparseCertificateCheck lpqOrder10Cert2202 = true := by
  decide +kernel

def lpqOrder10Cert2203 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5241,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 2), (1, 4), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2203_valid : lpqSparseCertificateCheck lpqOrder10Cert2203 = true := by
  decide +kernel

def lpqOrder10Cert2204 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5242,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(429, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2204_valid : lpqSparseCertificateCheck lpqOrder10Cert2204 = true := by
  decide +kernel

def lpqOrder10Cert2205 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5243,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2205_valid : lpqSparseCertificateCheck lpqOrder10Cert2205 = true := by
  decide +kernel

def lpqOrder10Cert2206 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5266,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 9)],
  demands := [(0, 1), (0, 3), (0, 4), (2, 3), (3, 4), (5, 6), (5, 8), (5, 9), (6, 7), (7, 8)],
  weights := [25, 49, 25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(165, ((24 : ℚ) / (1 : ℚ))), (429, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2206_valid : lpqSparseCertificateCheck lpqOrder10Cert2206 = true := by
  decide +kernel

def lpqOrder10Cert2207 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5268,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 2), (1, 4), (2, 3), (2, 4), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ))), (66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2207_valid : lpqSparseCertificateCheck lpqOrder10Cert2207 = true := by
  decide +kernel

end Erdos23
