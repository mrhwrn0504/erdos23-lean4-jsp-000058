module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0192 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 469,
  edges := [(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0192_valid : lpqSparseCertificateCheck lpqK7Order9Cert0192 = true := by
  decide +kernel

def lpqK7Order9Cert0193 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 470,
  edges := [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0193_valid : lpqSparseCertificateCheck lpqK7Order9Cert0193 = true := by
  decide +kernel

def lpqK7Order9Cert0194 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 471,
  edges := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0194_valid : lpqSparseCertificateCheck lpqK7Order9Cert0194 = true := by
  decide +kernel

def lpqK7Order9Cert0195 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 472,
  edges := [(0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0195_valid : lpqSparseCertificateCheck lpqK7Order9Cert0195 = true := by
  decide +kernel

def lpqK7Order9Cert0196 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 482,
  edges := [(0, 5), (1, 4), (2, 3), (3, 6), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 2), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (239, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0196_valid : lpqSparseCertificateCheck lpqK7Order9Cert0196 = true := by
  decide +kernel

def lpqK7Order9Cert0197 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 491,
  edges := [(0, 6), (1, 4), (2, 3), (3, 6), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 1), (1, 3), (2, 4), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(217, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0197_valid : lpqSparseCertificateCheck lpqK7Order9Cert0197 = true := by
  decide +kernel

def lpqK7Order9Cert0198 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 494,
  edges := [(0, 5), (1, 4), (2, 3), (2, 6), (3, 5), (4, 6), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 6), (1, 3), (4, 5), (5, 7), (5, 8)],
  weights := [49, 25, 25, 25, 25, 25],
  dualCuts := [(233, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0198_valid : lpqSparseCertificateCheck lpqK7Order9Cert0198 = true := by
  decide +kernel

def lpqK7Order9Cert0199 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 495,
  edges := [(0, 5), (1, 4), (2, 3), (2, 6), (3, 5), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 1), (1, 3)],
  weights := [25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0199_valid : lpqSparseCertificateCheck lpqK7Order9Cert0199 = true := by
  decide +kernel

def lpqK7Order9Cert0200 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 504,
  edges := [(0, 6), (1, 5), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6)],
  demands := [(0, 1), (2, 7), (2, 8)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0200_valid : lpqSparseCertificateCheck lpqK7Order9Cert0200 = true := by
  decide +kernel

def lpqK7Order9Cert0201 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 505,
  edges := [(0, 6), (1, 3), (2, 4), (2, 5), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6)],
  demands := [(0, 1), (1, 4), (3, 7), (3, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0201_valid : lpqSparseCertificateCheck lpqK7Order9Cert0201 = true := by
  decide +kernel

def lpqK7Order9Cert0202 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 506,
  edges := [(0, 5), (1, 4), (2, 3), (2, 6), (3, 4), (3, 5), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0202_valid : lpqSparseCertificateCheck lpqK7Order9Cert0202 = true := by
  decide +kernel

def lpqK7Order9Cert0203 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 514,
  edges := [(0, 6), (1, 4), (1, 6), (2, 3), (2, 6), (3, 5), (4, 5), (5, 7), (5, 8)],
  demands := [(0, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(223, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0203_valid : lpqSparseCertificateCheck lpqK7Order9Cert0203 = true := by
  decide +kernel

def lpqK7Order9Cert0204 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 517,
  edges := [(0, 6), (1, 4), (1, 6), (2, 3), (2, 6), (3, 5), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0204_valid : lpqSparseCertificateCheck lpqK7Order9Cert0204 = true := by
  decide +kernel

def lpqK7Order9Cert0205 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 527,
  edges := [(0, 8), (1, 7), (2, 6), (3, 5), (4, 7), (4, 8), (5, 8), (6, 8)],
  demands := [(0, 1), (1, 5), (1, 6), (2, 3), (2, 7), (3, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0205_valid : lpqSparseCertificateCheck lpqK7Order9Cert0205 = true := by
  decide +kernel

def lpqK7Order9Cert0206 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 530,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 2), (0, 3), (2, 3)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0206_valid : lpqSparseCertificateCheck lpqK7Order9Cert0206 = true := by
  decide +kernel

def lpqK7Order9Cert0207 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 533,
  edges := [(0, 6), (1, 5), (2, 4), (3, 6), (3, 7), (3, 8), (4, 6), (5, 6)],
  demands := [(1, 2), (1, 7), (1, 8), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (196, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0207_valid : lpqSparseCertificateCheck lpqK7Order9Cert0207 = true := by
  decide +kernel

def lpqK7Order9Cert0208 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 536,
  edges := [(0, 8), (1, 7), (2, 6), (3, 5), (4, 7), (4, 8), (5, 8), (6, 7)],
  demands := [(0, 1), (0, 6), (1, 5), (2, 3), (2, 8), (3, 7), (5, 6)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0208_valid : lpqSparseCertificateCheck lpqK7Order9Cert0208 = true := by
  decide +kernel

def lpqK7Order9Cert0209 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 537,
  edges := [(0, 8), (1, 7), (2, 6), (3, 5), (4, 7), (4, 8), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (1, 5), (2, 3), (3, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0209_valid : lpqSparseCertificateCheck lpqK7Order9Cert0209 = true := by
  decide +kernel

def lpqK7Order9Cert0210 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 539,
  edges := [(0, 6), (1, 5), (2, 4), (3, 5), (3, 7), (3, 8), (4, 6), (6, 7), (6, 8)],
  demands := [(0, 5), (1, 2), (1, 6), (2, 3), (4, 5)],
  weights := [25, 49, 25, 25, 25],
  dualCuts := [(2, ((24 : ℚ) / (1 : ℚ))), (17, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0210_valid : lpqSparseCertificateCheck lpqK7Order9Cert0210 = true := by
  decide +kernel

def lpqK7Order9Cert0211 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 540,
  edges := [(0, 6), (1, 5), (2, 4), (3, 5), (3, 7), (3, 8), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [(1, 2), (2, 3)],
  weights := [25, 25],
  dualCuts := [(10, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0211_valid : lpqSparseCertificateCheck lpqK7Order9Cert0211 = true := by
  decide +kernel

def lpqK7Order9Cert0212 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 544,
  edges := [(0, 6), (1, 5), (2, 4), (2, 7), (2, 8), (3, 4), (3, 6), (5, 6)],
  demands := [(0, 2), (1, 4), (1, 7), (1, 8), (2, 5), (6, 7), (6, 8)],
  weights := [25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(202, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0212_valid : lpqSparseCertificateCheck lpqK7Order9Cert0212 = true := by
  decide +kernel

def lpqK7Order9Cert0213 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 549,
  edges := [(0, 6), (1, 4), (2, 3), (2, 6), (3, 5), (4, 6), (5, 6), (5, 7), (5, 8)],
  demands := [(1, 3), (1, 7), (1, 8)],
  weights := [25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0213_valid : lpqSparseCertificateCheck lpqK7Order9Cert0213 = true := by
  decide +kernel

def lpqK7Order9Cert0214 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 551,
  edges := [(0, 8), (1, 7), (2, 6), (3, 5), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (2, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0214_valid : lpqSparseCertificateCheck lpqK7Order9Cert0214 = true := by
  decide +kernel

def lpqK7Order9Cert0215 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 552,
  edges := [(0, 6), (1, 5), (2, 4), (3, 4), (3, 5), (3, 7), (3, 8), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0215_valid : lpqSparseCertificateCheck lpqK7Order9Cert0215 = true := by
  decide +kernel

end Erdos23
