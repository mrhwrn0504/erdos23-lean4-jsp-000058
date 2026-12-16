module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2208 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5270,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 1), (0, 3), (1, 9), (2, 9), (3, 9), (4, 6), (4, 7), (4, 8), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 49, 25, 49, 81, 25, 49, 49, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (167, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((7 : ℚ) / (1 : ℚ)))],
  recordedValue := ((81 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2208_valid : lpqSparseCertificateCheck lpqOrder10Cert2208 = true := by
  decide +kernel

def lpqOrder10Cert2209 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5271,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (8, 9)],
  demands := [(0, 1), (0, 3), (4, 6), (4, 7), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (2 : ℚ))), (231, ((25 : ℚ) / (2 : ℚ))), (429, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2209_valid : lpqSparseCertificateCheck lpqOrder10Cert2209 = true := by
  decide +kernel

def lpqOrder10Cert2210 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5273,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 9), (2, 9), (3, 9), (4, 6), (4, 7), (4, 8), (5, 6), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(32, ((24 : ℚ) / (1 : ℚ))), (280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2210_valid : lpqSparseCertificateCheck lpqOrder10Cert2210 = true := by
  decide +kernel

def lpqOrder10Cert2211 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5274,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (8, 9)],
  demands := [(4, 6), (4, 7), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2211_valid : lpqSparseCertificateCheck lpqOrder10Cert2211 = true := by
  decide +kernel

def lpqOrder10Cert2212 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5289,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 2), (2, 3), (2, 4), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2212_valid : lpqSparseCertificateCheck lpqOrder10Cert2212 = true := by
  decide +kernel

def lpqOrder10Cert2213 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5290,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 2), (2, 4), (5, 6), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(41, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2213_valid : lpqSparseCertificateCheck lpqOrder10Cert2213 = true := by
  decide +kernel

def lpqOrder10Cert2214 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5292,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 1), (0, 4), (5, 6), (5, 9), (6, 7), (6, 8)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(297, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2214_valid : lpqSparseCertificateCheck lpqOrder10Cert2214 = true := by
  decide +kernel

def lpqOrder10Cert2215 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5293,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6), (6, 7), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2215_valid : lpqSparseCertificateCheck lpqOrder10Cert2215 = true := by
  decide +kernel

def lpqOrder10Cert2216 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5302,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 9)],
  demands := [(0, 4), (2, 3), (3, 4), (5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(299, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2216_valid : lpqSparseCertificateCheck lpqOrder10Cert2216 = true := by
  decide +kernel

def lpqOrder10Cert2217 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5303,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9)],
  demands := [(0, 3), (3, 4), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(165, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2217_valid : lpqSparseCertificateCheck lpqOrder10Cert2217 = true := by
  decide +kernel

def lpqOrder10Cert2218 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5304,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(2, 4), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(429, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2218_valid : lpqSparseCertificateCheck lpqOrder10Cert2218 = true := by
  decide +kernel

def lpqOrder10Cert2219 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5305,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 1), (1, 4), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((24 : ℚ) / (1 : ℚ))), (161, ((1 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2219_valid : lpqSparseCertificateCheck lpqOrder10Cert2219 = true := by
  decide +kernel

def lpqOrder10Cert2220 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5306,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 1), (0, 3), (0, 4), (5, 6), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(431, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2220_valid : lpqSparseCertificateCheck lpqOrder10Cert2220 = true := by
  decide +kernel

def lpqOrder10Cert2221 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5307,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(431, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2221_valid : lpqSparseCertificateCheck lpqOrder10Cert2221 = true := by
  decide +kernel

def lpqOrder10Cert2222 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5323,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 1), (0, 3), (2, 9), (3, 9), (4, 7), (4, 8), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2222_valid : lpqSparseCertificateCheck lpqOrder10Cert2222 = true := by
  decide +kernel

def lpqOrder10Cert2223 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5339,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(0, 1), (0, 3), (3, 9), (4, 8), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(133, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2223_valid : lpqSparseCertificateCheck lpqOrder10Cert2223 = true := by
  decide +kernel

def lpqOrder10Cert2224 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5341,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(0, 1), (0, 3), (4, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(447, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2224_valid : lpqSparseCertificateCheck lpqOrder10Cert2224 = true := by
  decide +kernel

def lpqOrder10Cert2225 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5343,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [(0, 1), (0, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2225_valid : lpqSparseCertificateCheck lpqOrder10Cert2225 = true := by
  decide +kernel

def lpqOrder10Cert2226 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5344,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2226_valid : lpqSparseCertificateCheck lpqOrder10Cert2226 = true := by
  decide +kernel

def lpqOrder10Cert2227 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5356,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(3, 9), (4, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2227_valid : lpqSparseCertificateCheck lpqOrder10Cert2227 = true := by
  decide +kernel

def lpqOrder10Cert2228 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5358,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2228_valid : lpqSparseCertificateCheck lpqOrder10Cert2228 = true := by
  decide +kernel

def lpqOrder10Cert2229 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5362,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 2), (1, 4), (2, 3), (2, 4), (5, 6), (5, 9), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((1 : ℚ) / (2 : ℚ))), (264, ((24 : ℚ) / (1 : ℚ))), (268, ((1 : ℚ) / (2 : ℚ))), (429, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2229_valid : lpqSparseCertificateCheck lpqOrder10Cert2229 = true := by
  decide +kernel

def lpqOrder10Cert2230 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5364,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 1), (0, 3), (0, 4), (1, 4), (2, 4), (5, 6), (5, 8), (5, 9), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 49, 25, 25, 49, 25, 49, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (264, ((25 : ℚ) / (2 : ℚ))), (429, ((73 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((123 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2230_valid : lpqSparseCertificateCheck lpqOrder10Cert2230 = true := by
  decide +kernel

def lpqOrder10Cert2231 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5365,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (2, 4), (5, 6), (5, 9), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (2 : ℚ))), (264, ((25 : ℚ) / (2 : ℚ))), (296, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2231_valid : lpqSparseCertificateCheck lpqOrder10Cert2231 = true := by
  decide +kernel

end Erdos23
