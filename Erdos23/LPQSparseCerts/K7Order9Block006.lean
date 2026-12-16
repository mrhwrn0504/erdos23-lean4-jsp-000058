module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0144 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 409,
  edges := [(0, 6), (1, 5), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (1, 4)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0144_valid : lpqSparseCertificateCheck lpqK7Order9Cert0144 = true := by
  decide +kernel

def lpqK7Order9Cert0145 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 410,
  edges := [(0, 4), (1, 3), (2, 5), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 1), (1, 5), (1, 6)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0145_valid : lpqSparseCertificateCheck lpqK7Order9Cert0145 = true := by
  decide +kernel

def lpqK7Order9Cert0146 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 411,
  edges := [(0, 6), (1, 5), (1, 6), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (4, 7), (4, 8), (6, 7), (6, 8)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0146_valid : lpqSparseCertificateCheck lpqK7Order9Cert0146 = true := by
  decide +kernel

def lpqK7Order9Cert0147 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 412,
  edges := [(0, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0147_valid : lpqSparseCertificateCheck lpqK7Order9Cert0147 = true := by
  decide +kernel

def lpqK7Order9Cert0148 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 415,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (2, 4), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0148_valid : lpqSparseCertificateCheck lpqK7Order9Cert0148 = true := by
  decide +kernel

def lpqK7Order9Cert0149 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 416,
  edges := [(0, 6), (0, 7), (0, 8), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0149_valid : lpqSparseCertificateCheck lpqK7Order9Cert0149 = true := by
  decide +kernel

def lpqK7Order9Cert0150 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 418,
  edges := [(0, 4), (1, 3), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (4, 7), (4, 8)],
  demands := [(0, 3), (0, 5), (0, 6), (2, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 49, 49, 25, 25, 25, 25, 25],
  dualCuts := [(54, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0150_valid : lpqSparseCertificateCheck lpqK7Order9Cert0150 = true := by
  decide +kernel

def lpqK7Order9Cert0151 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 419,
  edges := [(0, 6), (0, 7), (0, 8), (1, 3), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5)],
  demands := [(0, 2), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(26, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0151_valid : lpqSparseCertificateCheck lpqK7Order9Cert0151 = true := by
  decide +kernel

def lpqK7Order9Cert0152 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 420,
  edges := [(0, 4), (1, 3), (2, 5), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 5), (4, 6)],
  demands := [(0, 1), (0, 7), (0, 8), (1, 5), (1, 6), (3, 4)],
  weights := [49, 25, 25, 25, 25, 25],
  dualCuts := [(197, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0152_valid : lpqSparseCertificateCheck lpqK7Order9Cert0152 = true := by
  decide +kernel

def lpqK7Order9Cert0153 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 421,
  edges := [(0, 6), (0, 7), (0, 8), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5)],
  demands := [(0, 3), (1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0153_valid : lpqSparseCertificateCheck lpqK7Order9Cert0153 = true := by
  decide +kernel

def lpqK7Order9Cert0154 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 422,
  edges := [(0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0154_valid : lpqSparseCertificateCheck lpqK7Order9Cert0154 = true := by
  decide +kernel

def lpqK7Order9Cert0155 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 423,
  edges := [(0, 6), (0, 7), (0, 8), (1, 2), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5)],
  demands := [(0, 3), (0, 4), (0, 5)],
  weights := [25, 25, 25],
  dualCuts := [(30, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0155_valid : lpqSparseCertificateCheck lpqK7Order9Cert0155 = true := by
  decide +kernel

def lpqK7Order9Cert0156 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 424,
  edges := [(0, 4), (0, 7), (0, 8), (1, 2), (1, 3), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6)],
  demands := [(5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0156_valid : lpqSparseCertificateCheck lpqK7Order9Cert0156 = true := by
  decide +kernel

def lpqK7Order9Cert0157 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 425,
  edges := [(0, 6), (1, 5), (2, 4), (2, 6), (3, 4), (3, 5), (3, 6), (4, 7), (4, 8), (5, 7), (5, 8)],
  demands := [(0, 1), (0, 7), (0, 8), (1, 2)],
  weights := [25, 25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0157_valid : lpqSparseCertificateCheck lpqK7Order9Cert0157 = true := by
  decide +kernel

def lpqK7Order9Cert0158 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 426,
  edges := [(0, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 4), (4, 5), (4, 6)],
  demands := [(0, 7), (0, 8)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0158_valid : lpqSparseCertificateCheck lpqK7Order9Cert0158 = true := by
  decide +kernel

def lpqK7Order9Cert0159 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 427,
  edges := [(0, 4), (1, 3), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (4, 5), (4, 6)],
  demands := [(0, 7), (0, 8)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0159_valid : lpqSparseCertificateCheck lpqK7Order9Cert0159 = true := by
  decide +kernel

def lpqK7Order9Cert0160 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 428,
  edges := [(0, 1), (0, 4), (0, 5), (1, 2), (1, 3), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(7, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0160_valid : lpqSparseCertificateCheck lpqK7Order9Cert0160 = true := by
  decide +kernel

def lpqK7Order9Cert0161 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 429,
  edges := [(0, 5), (1, 4), (1, 6), (1, 7), (1, 8), (2, 3), (2, 6), (2, 7), (2, 8), (3, 5), (4, 5)],
  demands := [(0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0161_valid : lpqSparseCertificateCheck lpqK7Order9Cert0161 = true := by
  decide +kernel

def lpqK7Order9Cert0162 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 430,
  edges := [(0, 5), (1, 4), (1, 6), (1, 7), (1, 8), (2, 3), (2, 5), (3, 4), (3, 6), (3, 7), (3, 8), (4, 5)],
  demands := [(0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0162_valid : lpqSparseCertificateCheck lpqK7Order9Cert0162 = true := by
  decide +kernel

def lpqK7Order9Cert0163 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 431,
  edges := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0163_valid : lpqSparseCertificateCheck lpqK7Order9Cert0163 = true := by
  decide +kernel

def lpqK7Order9Cert0164 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 432,
  edges := [(0, 3), (0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0164_valid : lpqSparseCertificateCheck lpqK7Order9Cert0164 = true := by
  decide +kernel

def lpqK7Order9Cert0165 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 433,
  edges := [(0, 4), (1, 2), (1, 7), (1, 8), (2, 3), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0165_valid : lpqSparseCertificateCheck lpqK7Order9Cert0165 = true := by
  decide +kernel

def lpqK7Order9Cert0166 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 434,
  edges := [(0, 1), (1, 4), (1, 5), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [(0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0166_valid : lpqSparseCertificateCheck lpqK7Order9Cert0166 = true := by
  decide +kernel

def lpqK7Order9Cert0167 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 435,
  edges := [(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0167_valid : lpqSparseCertificateCheck lpqK7Order9Cert0167 = true := by
  decide +kernel

end Erdos23
