module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0144 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 544,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(1, 5), (1, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0144_valid : lpqSparseCertificateCheck lpqOrder10Cert0144 = true := by
  decide +kernel

def lpqOrder10Cert0145 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 545,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0145_valid : lpqSparseCertificateCheck lpqOrder10Cert0145 = true := by
  decide +kernel

def lpqOrder10Cert0146 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 546,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(0, 6), (1, 5), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0146_valid : lpqSparseCertificateCheck lpqOrder10Cert0146 = true := by
  decide +kernel

def lpqOrder10Cert0147 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 547,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(1, 5), (5, 6)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0147_valid : lpqSparseCertificateCheck lpqOrder10Cert0147 = true := by
  decide +kernel

def lpqOrder10Cert0148 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 548,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0148_valid : lpqSparseCertificateCheck lpqOrder10Cert0148 = true := by
  decide +kernel

def lpqOrder10Cert0149 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 549,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(0, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0149_valid : lpqSparseCertificateCheck lpqOrder10Cert0149 = true := by
  decide +kernel

def lpqOrder10Cert0150 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 550,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0150_valid : lpqSparseCertificateCheck lpqOrder10Cert0150 = true := by
  decide +kernel

def lpqOrder10Cert0151 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 553,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0151_valid : lpqSparseCertificateCheck lpqOrder10Cert0151 = true := by
  decide +kernel

def lpqOrder10Cert0152 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 554,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0152_valid : lpqSparseCertificateCheck lpqOrder10Cert0152 = true := by
  decide +kernel

def lpqOrder10Cert0153 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 555,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0153_valid : lpqSparseCertificateCheck lpqOrder10Cert0153 = true := by
  decide +kernel

def lpqOrder10Cert0154 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 556,
  edges := [(0, 7), (0, 8), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0154_valid : lpqSparseCertificateCheck lpqOrder10Cert0154 = true := by
  decide +kernel

def lpqOrder10Cert0155 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 557,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(0, 6), (1, 6), (7, 9)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0155_valid : lpqSparseCertificateCheck lpqOrder10Cert0155 = true := by
  decide +kernel

def lpqOrder10Cert0156 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 559,
  edges := [(0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0156_valid : lpqSparseCertificateCheck lpqOrder10Cert0156 = true := by
  decide +kernel

def lpqOrder10Cert0157 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 560,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0157_valid : lpqSparseCertificateCheck lpqOrder10Cert0157 = true := by
  decide +kernel

def lpqOrder10Cert0158 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 561,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 9)],
  demands := [(0, 8), (1, 8)],
  weights := [25, 25],
  dualCuts := [(446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0158_valid : lpqSparseCertificateCheck lpqOrder10Cert0158 = true := by
  decide +kernel

def lpqOrder10Cert0159 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 562,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(1, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0159_valid : lpqSparseCertificateCheck lpqOrder10Cert0159 = true := by
  decide +kernel

def lpqOrder10Cert0160 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 563,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0160_valid : lpqSparseCertificateCheck lpqOrder10Cert0160 = true := by
  decide +kernel

def lpqOrder10Cert0161 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 564,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0161_valid : lpqSparseCertificateCheck lpqOrder10Cert0161 = true := by
  decide +kernel

def lpqOrder10Cert0162 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 565,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0162_valid : lpqSparseCertificateCheck lpqOrder10Cert0162 = true := by
  decide +kernel

def lpqOrder10Cert0163 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 566,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0163_valid : lpqSparseCertificateCheck lpqOrder10Cert0163 = true := by
  decide +kernel

def lpqOrder10Cert0164 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 574,
  edges := [(0, 7), (0, 8), (1, 7), (2, 8), (3, 8), (4, 8), (5, 9), (6, 9), (7, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (2, 9), (3, 9), (4, 9), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(142, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0164_valid : lpqSparseCertificateCheck lpqOrder10Cert0164 = true := by
  decide +kernel

def lpqOrder10Cert0165 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 575,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 8), (4, 8), (5, 9), (6, 9), (7, 9)],
  demands := [(2, 9), (3, 9), (4, 9), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(304, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0165_valid : lpqSparseCertificateCheck lpqOrder10Cert0165 = true := by
  decide +kernel

def lpqOrder10Cert0166 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 582,
  edges := [(0, 7), (1, 7), (2, 8), (3, 8), (4, 8), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(142, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0166_valid : lpqSparseCertificateCheck lpqOrder10Cert0166 = true := by
  decide +kernel

def lpqOrder10Cert0167 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 583,
  edges := [(0, 7), (0, 8), (1, 7), (2, 8), (3, 8), (4, 8), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [(1, 2), (1, 3), (1, 4)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0167_valid : lpqSparseCertificateCheck lpqOrder10Cert0167 = true := by
  decide +kernel

end Erdos23
