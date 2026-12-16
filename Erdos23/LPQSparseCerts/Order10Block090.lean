module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2160 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5104,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 9), (3, 8), (4, 9)],
  demands := [(1, 3), (2, 3), (3, 4), (5, 6), (5, 7), (6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(363, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2160_valid : lpqSparseCertificateCheck lpqOrder10Cert2160 = true := by
  decide +kernel

def lpqOrder10Cert2161 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5108,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 1), (0, 2), (0, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (2 : ℚ))), (64, ((25 : ℚ) / (2 : ℚ))), (363, ((73 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((123 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2161_valid : lpqSparseCertificateCheck lpqOrder10Cert2161 = true := by
  decide +kernel

def lpqOrder10Cert2162 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5109,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6), (5, 7), (6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ))), (64, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2162_valid : lpqSparseCertificateCheck lpqOrder10Cert2162 = true := by
  decide +kernel

def lpqOrder10Cert2163 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5119,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 9)],
  demands := [(2, 3), (3, 4), (5, 6), (5, 7), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (2 : ℚ))), (68, ((25 : ℚ) / (2 : ℚ))), (363, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2163_valid : lpqSparseCertificateCheck lpqOrder10Cert2163 = true := by
  decide +kernel

def lpqOrder10Cert2164 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5121,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 2), (1, 4), (5, 6), (5, 7), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(33, ((49 : ℚ) / (2 : ℚ))), (66, ((49 : ℚ) / (2 : ℚ))), (97, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2164_valid : lpqSparseCertificateCheck lpqOrder10Cert2164 = true := by
  decide +kernel

def lpqOrder10Cert2165 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5122,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6), (5, 7), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(64, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2165_valid : lpqSparseCertificateCheck lpqOrder10Cert2165 = true := by
  decide +kernel

def lpqOrder10Cert2166 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5125,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 7), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 6), (4, 8), (5, 6)],
  weights := [25, 49, 25, 49, 25, 49, 25, 49, 25, 25],
  dualCuts := [(346, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2166_valid : lpqSparseCertificateCheck lpqOrder10Cert2166 = true := by
  decide +kernel

def lpqOrder10Cert2167 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5134,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 7), (1, 7), (2, 8), (3, 7), (3, 9), (4, 8)],
  weights := [25, 25, 25, 49, 25, 25],
  dualCuts := [(330, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2167_valid : lpqSparseCertificateCheck lpqOrder10Cert2167 = true := by
  decide +kernel

def lpqOrder10Cert2168 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5137,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9), (8, 9)],
  demands := [(0, 7), (1, 7), (2, 6), (3, 7), (4, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(96, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2168_valid : lpqSparseCertificateCheck lpqOrder10Cert2168 = true := by
  decide +kernel

def lpqOrder10Cert2169 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5140,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(0, 7), (1, 7), (3, 7)],
  weights := [25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2169_valid : lpqSparseCertificateCheck lpqOrder10Cert2169 = true := by
  decide +kernel

def lpqOrder10Cert2170 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5142,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9)],
  demands := [(3, 4), (5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (36, ((25 : ℚ) / (2 : ℚ))), (68, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2170_valid : lpqSparseCertificateCheck lpqOrder10Cert2170 = true := by
  decide +kernel

def lpqOrder10Cert2171 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5143,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (64, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2171_valid : lpqSparseCertificateCheck lpqOrder10Cert2171 = true := by
  decide +kernel

def lpqOrder10Cert2172 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5151,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(3, 9), (4, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2172_valid : lpqSparseCertificateCheck lpqOrder10Cert2172 = true := by
  decide +kernel

def lpqOrder10Cert2173 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5153,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2173_valid : lpqSparseCertificateCheck lpqOrder10Cert2173 = true := by
  decide +kernel

def lpqOrder10Cert2174 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5158,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (2, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (66, ((25 : ℚ) / (2 : ℚ))), (264, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2174_valid : lpqSparseCertificateCheck lpqOrder10Cert2174 = true := by
  decide +kernel

def lpqOrder10Cert2175 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5162,
  edges := [(0, 5), (0, 9), (1, 6), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (64, ((25 : ℚ) / (2 : ℚ))), (128, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2175_valid : lpqSparseCertificateCheck lpqOrder10Cert2175 = true := by
  decide +kernel

def lpqOrder10Cert2176 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5164,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (8, 9)],
  demands := [(3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (64, ((25 : ℚ) / (2 : ℚ))), (268, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2176_valid : lpqSparseCertificateCheck lpqOrder10Cert2176 = true := by
  decide +kernel

def lpqOrder10Cert2177 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5165,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 2), (0, 4), (1, 2), (1, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (2 : ℚ))), (330, ((73 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((123 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2177_valid : lpqSparseCertificateCheck lpqOrder10Cert2177 = true := by
  decide +kernel

def lpqOrder10Cert2178 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5166,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 4), (2, 4), (5, 6), (5, 7), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (66, ((25 : ℚ) / (2 : ℚ))), (99, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2178_valid : lpqSparseCertificateCheck lpqOrder10Cert2178 = true := by
  decide +kernel

def lpqOrder10Cert2179 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5169,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 2), (5, 6), (5, 7), (5, 9), (6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 49, 49, 25, 25, 25, 25],
  dualCuts := [(16, ((23 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (66, ((25 : ℚ) / (2 : ℚ))), (355, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2179_valid : lpqSparseCertificateCheck lpqOrder10Cert2179 = true := by
  decide +kernel

def lpqOrder10Cert2180 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5170,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ))), (64, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2180_valid : lpqSparseCertificateCheck lpqOrder10Cert2180 = true := by
  decide +kernel

def lpqOrder10Cert2181 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5171,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (1, 2), (1, 5), (2, 3), (2, 4), (2, 5), (3, 5), (4, 5), (7, 8), (8, 9)],
  weights := [25, 25, 25, 25, 49, 49, 25, 49, 49, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (141, ((73 : ℚ) / (2 : ℚ))), (272, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((123 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2181_valid : lpqSparseCertificateCheck lpqOrder10Cert2181 = true := by
  decide +kernel

def lpqOrder10Cert2182 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5177,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (3, 8), (4, 8), (5, 9)],
  demands := [(1, 2), (1, 5), (2, 3), (2, 4), (2, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (18, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2182_valid : lpqSparseCertificateCheck lpqOrder10Cert2182 = true := by
  decide +kernel

def lpqOrder10Cert2183 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5178,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(2, 4), (5, 6), (5, 7), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2183_valid : lpqSparseCertificateCheck lpqOrder10Cert2183 = true := by
  decide +kernel

end Erdos23
